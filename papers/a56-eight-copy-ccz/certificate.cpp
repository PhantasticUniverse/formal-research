#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
namespace {

using namespace std;

using P = uint32_t;
constexpr P NEG = 65536;
constexpr P MASK = 65535;
// Hermitian representative i^|x&z| X^x Z^z. Bit 16 is its extra minus sign.
constexpr P X(P p) {return p&255;}
constexpr P Z(P p) {return (p>>8)&255;}
constexpr unsigned wt(unsigned a) {return popcount(a);}
constexpr unsigned parity(unsigned a) {return wt(a)&1;}
constexpr unsigned phase(P p) {return wt(X(p)&Z(p))&3;}
inline unsigned symp(P p,P q) {return parity((X(p)&Z(q))^(Z(p)&X(q)));}
inline P mul(P p,P q) {
    unsigned d=phase(p)+phase(q)-phase(p^q)+2*parity(Z(p)&X(q));
    return p^q^((d&2)<<15);
}
void _require(bool x,const char* s) {if(!x){cerr<<s<<endl;exit(1);}}
using Mat=array<int,9>;
Mat gram[65536];
int row[3][256];
P basis_insert(array<P,16> &e,P p) {
    p &= MASK;
    while(p) {
        unsigned i=bit_width(p)-1;
        if(!e[i]) return e[i]=p;
        p^=e[i];
    }
    return 0;
}
vector<P> signed_subgroup(const vector<P>& g) {
    vector<P> a={0};
    for(P p:g) {
        size_t n=a.size();
        for(size_t j=0;j<n;j++) a.push_back(mul(a[j],p));
    }
    return a;
}
// B has three mutually orthogonal columns of square norm 896. A Mat stores its
// Pauli Gram matrix as the three diagonals followed by the upper triangle,
// with real and imaginary parts adjacent in order (01), (02), (12).
void gram_init(){
    for(unsigned a=0;a<256;a++){
        int k=wt(a);
        row[0][a]=k==2?4:k==6?-4:0;
        row[1][a]=k==1||k==7?7:k==3||k==5?-1:0;
        row[2][a]=k==1?7:k==3?1:k==5?-1:k==7?-7:0;
    }
    for(P p=0;p<65536;p++){
        unsigned i=phase(p);
        int ph=(i&2)?-1:1;
        for(unsigned a=0;a<256;a++){
            int s=parity(a&Z(p))?-ph:ph;
            unsigned b=a^X(p);
            if(!(i&1)) for(int j=0;j<3;j++) gram[p][j]+=s*row[j][b]*row[j][a];
            int l=3;
            for(int j=0;j<3;j++) for(int k=j+1;k<3;k++,l+=2)
                gram[p][l+(i&1)]+=s*row[j][b]*row[k][a];
        }
    }
}
vector<P> quotient_basis(const vector<P>& g){
    vector<P> q;
    array<P,16> e{};
    for(P p:g) _require(basis_insert(e,p),"dependent generators");
    for(P p=1;p<=MASK;p++){
        bool ok=true;
        for(P h:g) if(symp(p,h)){ok=false;break;}
        if(ok && basis_insert(e,p)) q.push_back(p);
        if(q.size()+2*g.size()==16) break;
    }
    _require(q.size()+2*g.size()==16,"quotient incomplete");
    return q;
}
Mat sum_gram(const vector<P>& seed,P p){
    Mat m{};
    for(P g:seed){
        P h=mul(g,p);
        int s=(h&NEG)?-1:1;
        for(int j=0;j<9;j++) m[j]+=s*gram[h&MASK][j];
    }
    return m;
}
int rank_one(const Mat& m) {
    int max=m[0], index=0;
    for(int k=1;k<3;k++) if(m[k]>max) {max=m[k];index=k;}
    if(!max) return -1;
    int l=3;
    for(int j=0;j<3;j++) for(int k=j+1;k<3;k++,l+=2)
        if(int64_t(m[j])*m[k]!=int64_t(m[l])*m[l]+int64_t(m[l+1])*m[l+1]) return -1;
    return index;
}

unsigned profile(P p){
    unsigned x=X(p),z=Z(p);
    return (p&NEG?729:0)+81*wt(x&(~z))+9*wt(z&(~x))+wt(x&z);
}
using Profile=vector<unsigned>;
Profile group_profile(const vector<P>& g){
    Profile result;
    for(P p:g) result.push_back(profile(p));
    sort(result.begin(),result.end());
    return result;
}
struct VecHash {
    size_t operator()(const vector<unsigned>& a) const{
        size_t h=17;
        for(auto c:a) h=(h^c)*0x100000001b3ULL;
        return h;
    }
};
array<unsigned,8> columns(const vector<P> & g){
    array<unsigned,8> r{};
    for(int j=0;j<8;j++)
        for(unsigned k=0;k<g.size();k++)
            r[j]|=((X(g[k])>>j)&1)<<(2*k),
            r[j]|=((Z(g[k])>>j)&1)<<(2*k+1);
    sort(r.begin(),r.end());
    return r;
}
// Use composition profiles only as a hash/filter. Equivalence itself requires
// a group basis whose images have identical signed profiles and the same
// multiset of (X-column, Z-column) labels, which witnesses a permutation.
struct OrbitRep {
    vector<P> all;
    vector<P> basis;
    array<unsigned,8> cols;
    vector<unsigned> ordered;
    explicit OrbitRep(vector<P> full) : all(std::move(full)){
        map_basis();
    }
    void map_basis(){
        array<unsigned,1458> counts{};
        for(P h:all) if(h) counts[profile(h)]++;
        vector<P> by_rare(all.begin()+1,all.end());
        sort(by_rare.begin(),by_rare.end(),[&](P a,P b){return pair(counts[profile(a)],profile(a))<pair(counts[profile(b)],profile(b));});
        array<P,16> e{};
        for(P h:by_rare) if(basis_insert(e,h)) basis.push_back(h);
        cols=columns(basis);
        for(P h:signed_subgroup(basis)) ordered.push_back(profile(h));
    }
    bool equivalent(const vector<P>& elems,const vector<unsigned>& other_prof) const {
        if(elems==all) return true;
        vector<P> b;
        array<P,32> sums{};
        auto visit=[&](auto&& self,unsigned k)->bool{
            if (k == basis.size()) return columns(b) == cols;
            // A rank-five orbit uses at most 32 binary combinations.
            _require(k < 5, "orbit search exceeds rank five");
            const unsigned n = 1U << k;
            for(unsigned i=1;i<elems.size();i++) if(other_prof[i]==ordered[n]){
                P p=elems[i];
                bool valid=true;
                for(unsigned j=0;j<n;j++){
                    if(p==sums[j]) {valid=false;break;}
                    sums[n+j]=mul(sums[j],p);
                    if(profile(sums[n+j])!=ordered[n+j]) {valid=false;break;}
                }
                if(!valid) continue;
                b.push_back(p);
                if(self(self,k+1)) return true;
                b.pop_back();
            }
            return false;
        };
        return visit(visit,0);
    }
};

struct Orbits {
    vector<OrbitRep> reps;
    unordered_map<Profile,vector<unsigned>,VecHash> buckets;
    unsigned intern(const vector<P>& full){
        vector<unsigned> profiles;
        for(P p:full) profiles.push_back(profile(p));
        auto key=profiles;
        sort(key.begin(),key.end());
        auto& bucket=buckets[key];
        for(unsigned i:bucket) if(reps[i].equivalent(full,profiles)) return i;
        unsigned i=unsigned(reps.size());
        reps.emplace_back(full);
        bucket.push_back(i);
        return i;
    }
};
P move_axis(P p, const array<unsigned, 3>& axes) {
    const array<unsigned, 3> masks = {X(p) & ~Z(p), X(p) & Z(p), Z(p) & ~X(p)};
    array<unsigned, 3> moved{};
    for (int i = 0; i < 3; ++i) moved[axes[i]] = masks[i];
    // Flip the image of X if the permutation of (X,Y,Z) reverses orientation.
    const unsigned inversions = (axes[0] > axes[1]) + (axes[0] > axes[2]) + (axes[1] > axes[2]);
    const bool odd = inversions % 2 != 0;
    const unsigned sign = (p & NEG) ^ ((odd && parity(masks[0])) ? NEG : 0);
    return (moved[0] | moved[1]) | ((moved[1] | moved[2]) << 8) | sign;
}

void check_axis_rotations() {
    constexpr array<P, 3> one_qubit = {1, 257, 256};
    array<unsigned, 3> axes = {0, 1, 2};
    unsigned checked = 0;
    do {
        // Recover the signed matrix from the actual images of X, Y and Z.
        // The determinant formula below is independent of the inversion count.
        array<array<int, 3>, 3> rotation{};
        for (unsigned input = 0; input < one_qubit.size(); ++input) {
            const P image = move_axis(one_qubit[input], axes);
            _require((image & MASK) == one_qubit[axes[input]], "Clifford lift moved the wrong axis");
            rotation[axes[input]][input] = (image & NEG) ? -1 : 1;
        }
        const auto& [a, b, c] = rotation;
        const int determinant = a[0] * (b[1] * c[2] - b[2] * c[1])
                              - a[1] * (b[0] * c[2] - b[2] * c[0])
                              + a[2] * (b[0] * c[1] - b[1] * c[0]);
        _require(determinant == 1, "Clifford lift reverses orientation");
        ++checked;
    } while (next_permutation(axes.begin(), axes.end()));
    _require(checked == 6, "incomplete axis lift regression");
    cout << "Clifford restoration: six proper axis lifts verified.\n";
}
// The columns of three homogeneous negative witnesses are 3-bit labels.
// Sort them by input permutation, then quotient by permutations of the axes.
vector<vector<P>> seed_reps(){
    vector<vector<P>> seeds;
    array<unsigned,8> cols{};
    auto visit=[&](auto&& self,unsigned k,unsigned min)->void {
        if(k<8){
            for(unsigned j=min;j<8;j++){cols[k]=j;self(self,k+1,j);}
            return;
        }
        P a=0,b=0,c=0;
        for(unsigned j=0;j<8;j++){
            a|=((cols[j]>>0)&1)<<j;
            b|=((cols[j]>>1)&1)<<j;
            c|=((cols[j]>>2)&1)<<j;
        }
        if(!a||!b||!c||parity(a)||parity(b)||parity(c)||parity(a&b)||parity(b&c)||parity(c&a)) return;
        if(a==b&&b==c) return;
        if((a==b&&wt(a)==6)||(a==c&&wt(a)==6)||(b==c&&wt(b)==6)) return;
        array<unsigned,3> perm={0,1,2};
        while(next_permutation(perm.begin(),perm.end())){
            array<unsigned,8> moved{};
            for(unsigned j=0;j<8;j++)
                for(unsigned i=0;i<3;i++) moved[j]|=((cols[j]>>i)&1)<<perm[i];
            sort(moved.begin(),moved.end());
            if(moved<cols) return;
        }
        seeds.push_back({a|NEG,b|(b<<8)|NEG,(c<<8)|NEG});
    };
    visit(visit,0,0);
    seeds.push_back({63|NEG,(63<<8)|NEG});
    return seeds;
}

uint64_t tests, rank1, spectrum;
Orbits leaves;
// Enumerate every isotropic extension of the seed and every choice of signs.
void seed_expand(const vector<P>& g) {
    const auto q=quotient_basis(g);
    const auto seed=signed_subgroup(g);
    const unsigned size=1<<q.size();
    vector<P> qs(size);
    vector<Mat> grams(size);
    for(unsigned a=0;a<size;a++){
        if(a) qs[a]=qs[a&(a-1)]^q[countr_zero(a)];
        grams[a]=sum_gram(seed,qs[a]);
    }
    vector<unsigned> sym(size);
    for(unsigned a=0;a<size;a++) for(unsigned i=0;i<q.size();i++)
        if(symp(qs[a],q[i])) sym[a]|=(1<<i);
    // The retained state has rank one on the symmetric input space. Use a
    // nonzero projected basis vector to test its logical Pauli spectrum.
    auto terminal=[&](const vector<unsigned>& sub){
        unsigned d=1<<sub.size();
        array<unsigned,8> idx{};
        array<bool,8> flip{};
        array<P,8> qsign{};
        for(unsigned i=1;i<d;i++){
            unsigned prev=i&(i-1);
            idx[i]=idx[prev]^sub[countr_zero(i)];
            qsign[i]=mul(qsign[prev],qs[sub[countr_zero(i)]]);
            flip[i]=qsign[i]&NEG;
        }
        for(unsigned s=0;s<d;s++){
            ++tests;
            Mat m=grams[0];
            for(unsigned l=1;l<d;l++){
                const Mat& r=grams[idx[l]];
                int sign=flip[l]^parity(l&s)?-1:1;
                for(int k=0;k<9;k++) m[k]+=sign*r[k];
            }
            int j=rank_one(m);
            if(j<0) continue;
            ++rank1;
            unsigned half=0, zero=0, identities=0;
            bool ok=true;
            // Each logical Pauli occurs d times in this centralizer scan.
            for(unsigned a=0;a<size;a++){
                bool in_cent=true;
                for(unsigned b:sub) if(parity(sym[a]&b)){in_cent=false;break;}
                if(!in_cent) continue;
                int v=0;
                for(unsigned l=0;l<d;l++){
                    P p=mul(qsign[l],qs[a]);
                    int sign=bool(p&NEG)^parity(l&s)?-1:1;
                    v+=sign*grams[a^idx[l]][j];
                }
                unsigned ab=abs(v);
                bool in_group=find(idx.begin(),idx.begin()+d,a)!=idx.begin()+d;
                if(in_group && ab==unsigned(m[j])) {++identities;continue;}
                if(!in_group && ab*2==unsigned(m[j])){++half;continue;}
                if(!in_group && ab==0){++zero;continue;}
                ok=false;
                break;
            }
            if(!ok) continue;
            _require(identities==d&&half==28*d&&zero==35*d,"spectrum counts");
            ++spectrum;
            vector<P> pp=g;
            for(unsigned i=0;i<sub.size();i++) pp.push_back(qs[sub[i]]|(((s>>i)&1)?NEG:0));
            array<unsigned,3> a={0,1,2};
            do {
                vector<P> full=signed_subgroup(pp);
                for(P& p:full) p=move_axis(p,a);
                // Independent 180-degree rotations preserve the seed and act on possible signs.
                for(unsigned r=0;r<4;r++){
                    vector<P> copy=full;
                    for(P& p:copy) if(((r&1)&&parity(X(p)))^((r&2)&&parity(Z(p)))) p^=NEG;
                    leaves.intern(copy);
                }
            } while(next_permutation(a.begin(),a.end()));
        }
    };
    vector<unsigned> sub;
    auto visit=[&](auto&& self,unsigned start,unsigned piv)->void{
        if(sub.size()+g.size()==5) {terminal(sub);return;}
        for(unsigned a=start;a<size;a++){
            if(a&piv) continue;
            bool ok=true;
            for(unsigned b:sub) if(parity(sym[a]&b)){ok=false;break;}
            if(ok){
                sub.push_back(a);
                self(self,1<<bit_width(a),piv|(1<<(bit_width(a)-1)));
                sub.pop_back();
            }
        }
    };
    visit(visit,1,0);
}

array<Orbits,6> levels;
array<vector<vector<pair<unsigned,unsigned>>>,5> edges;
vector<Mat> leaf_effects;
constexpr auto DEAD = static_cast<unsigned>(-1);

unsigned existing(const Orbits& o,const vector<P>& full){
    auto key=group_profile(full);
    auto found=o.buckets.find(key);
    if(found==o.buckets.end()) return DEAD;
    vector<unsigned> profiles;
    for(P p:full) profiles.push_back(profile(p));
    for(unsigned i:found->second) if(o.reps[i].equivalent(full,profiles)) return i;
    return DEAD;
}
// Every live child determines every possible parent via its index-two
// subgroups. The other outcome flips exactly the signs outside the parent.
void build_dag(){
    for(int rank=5;rank>=1;rank--){
        auto& here=levels[rank];
        auto& above=levels[rank-1];
        auto& branch=edges[rank-1];
        for(unsigned id=0;id<here.reps.size();id++){
            const auto& elem=here.reps[id].all;
            for(unsigned f=1;f<elem.size();f++){
                vector<P> parent, other;
                for(unsigned j=0;j<elem.size();j++){
                    bool flip=parity(f&j);
                    if(!flip) parent.push_back(elem[j]);
                    other.push_back(elem[j]^(flip?NEG:0));
                }
                unsigned at=above.intern(parent);
                if(at==branch.size()) branch.emplace_back();
                unsigned rhs=existing(here,other);
                branch[at].emplace_back(min(id,rhs),max(id,rhs));
            }
        }
        unsigned count=0;
        for(auto& b:branch){
            sort(b.begin(),b.end());
            b.erase(unique(b.begin(),b.end()),b.end());
            count+=b.size();
        }
        cout<<"rank "<<rank-1<<": "<<above.reps.size()<<" nodes, "<<count<<" actions\n";
    }
}
// Principal minors of the 3x3 Hermitian difference. Each effect has entries
// of magnitude <= 32 * 896, so even cubic expressions fit in int64_t.
bool dominates(const Mat& first,const Mat& second) {
    long long a=first[0]-second[0], b=first[1]-second[1], c=first[2]-second[2];
    if(a<0||b<0||c<0) return false;
    long long xr=first[3]-second[3], xi=first[4]-second[4];
    long long yr=first[5]-second[5], yi=first[6]-second[6];
    long long zr=first[7]-second[7], zi=first[8]-second[8];
    long long xx=xr*xr+xi*xi, yy=yr*yr+yi*yi, zz=zr*zr+zi*zi;
    if(a*b<xx||a*c<yy||b*c<zz) return false;
    return a*b*c-a*zz-b*yy-c*xx+2*((xr*zr-xi*zi)*yr+(xr*zi+xi*zr)*yi)>=0;
}
Mat add(const Mat&a,const Mat&b){
    Mat c;
    for(int k=0;k<9;k++) c[k]=a[k]+b[k];
    return c;
}
int trace(const Mat&a){return a[0]+a[1]+a[2];}

constexpr Mat BOUND = {24576, 24576, 24576, 0, 0, 0, 0, 0, 0};

Mat subtract(const Mat& first, const Mat& second) {
    Mat result{};
    for (int j = 0; j < 9; ++j) result[j] = first[j] - second[j];
    return result;
}

set<Mat> verify_matrices() {
    vector<vector<Mat>> current;
    for (const auto& m : leaf_effects) {
        _require(dominates(m, Mat{}), "a terminal effect is not positive");
        current.push_back({m});
    }
    const vector<Mat> dead = {Mat{}};
    set<Mat> deficits;
    for (int rank = 4; rank >= 0; --rank) {
        vector<vector<Mat>> next;
        size_t total = 0;
        size_t largest = 0;
        size_t comparisons = 0;
        for (const auto& actions : edges[rank]) {
            vector<Mat> candidates;
            for (auto [left, right] : actions) {
                const auto& outcomes_left = current[left];
                const auto& outcomes_right = right == DEAD ? dead : current[right];
                for (const auto& l : outcomes_left) {
                    for (const auto& r : outcomes_right) {
                        Mat effect = add(l, r);
                        for (int n : effect) {
                            _require(abs(n) <= 28672, "invalid effect magnitude");
                        }
                        if (rank == 0) {
                            _require(dominates(BOUND, effect), "root violates the upper bound");
                            deficits.insert(subtract(BOUND, effect));
                            ++comparisons;
                        } else {
                            candidates.push_back(effect);
                        }
                    }
                }
            }
            if (rank == 0) continue;
            sort(candidates.begin(), candidates.end(), [](const Mat& a, const Mat& b) {
                if (trace(a) == trace(b)) return a < b;
                return trace(a) > trace(b);
            });
            candidates.erase(unique(candidates.begin(), candidates.end()), candidates.end());
            vector<Mat> maximal;
            for (const auto& effect : candidates) {
                bool dominated = false;
                for (const auto& upper : maximal) {
                    // Distinct equal-trace Hermitian matrices cannot dominate one another.
                    if (trace(upper) == trace(effect)) break;
                    if (dominates(upper, effect)) {
                        dominated = true;
                        break;
                    }
                }
                if (!dominated) maximal.push_back(effect);
            }
            _require(!maximal.empty(), "empty live-node cover");
            total += maximal.size();
            largest = max(largest, maximal.size());
            next.push_back(std::move(maximal));
        }
        if (rank == 0) {
            _require(comparisons == 1292, "root comparison count changed");
            cout << "root: " << comparisons << " comparisons, "
                 << deficits.size() << " distinct deficits\n";
        } else {
            cout << "rank " << rank << ": " << total
                 << " retained effects, maximum " << largest << " per node\n";
        }
        current.swap(next);
    }
    _require(deficits.contains(Mat{}), "no saturating root effect");
    return deficits;
}

}  // namespace

int main() {
    using namespace std;
    check_axis_rotations();
    gram_init();
    _require(gram[0] == Mat{896, 896, 896, 0, 0, 0, 0, 0, 0}, "invalid M8 basis");
    const auto seeds = seed_reps();
    _require(seeds.size() == 57, "seed orbit count changed");
    for (const auto& seed : seeds) seed_expand(seed);
    _require(tests == 426427320 && rank1 == 4827684 && spectrum == 521052,
             "terminal enumeration totals changed");
    _require(leaves.reps.size() == 3120, "terminal orbit count changed");
    cout << "terminals: " << tests << " signed tests, " << leaves.reps.size()
         << " permutation classes\n";
    levels[5] = std::move(leaves);
    for (const auto& rep : levels[5].reps) leaf_effects.push_back(sum_gram(rep.all, 0));
    build_dag();
    const P all = 255;
    const P e1 = 15 << 8;
    const P e2 = 57 << 8;
    for (const auto& g : vector<vector<P>>{
             {all | NEG, all << 8, e1 | NEG, 3 << 8},
             {all | NEG, all << 8, e1 | NEG, (3 << 8) | NEG},
             {all | NEG, all << 8, e1, e2 | NEG}}) {
        _require(existing(levels[4], signed_subgroup(g)) != DEAD, "missing attaining prefix");
    }
    const auto deficits = verify_matrices();
    cout << "LEAN_ROOT_DEFICITS_BEGIN\n";
    for (const auto& d : deficits) {
        for (size_t j = 0; j < d.size(); ++j) {
            if (j > 0) cout << " ";
            cout << d[j];
        }
        cout << "\n";
    }
    cout << "LEAN_ROOT_DEFICITS_END\n";
}

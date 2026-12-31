// Recover a homogeneous implicit polynomial from the cubic-line parametrization.
// Only the degree and one normalization are supplied. No coefficient table is read.
'use strict'
const fs = require('node:fs')
const path = require('node:path')
const assert = require('node:assert/strict')
const crypto = require('node:crypto')
const suite = process.argv[2]
if (!suite) throw Error('pass the root directory of the Lean to WASM suite')
function load(name) {
  const b = fs.readFileSync(path.join(suite, 'wasm_artifacts', name+'.wasm'))
  console.error(name, crypto.createHash('sha256').update(b).digest('hex'))
  const m = new WebAssembly.Module(b)
  assert.equal(WebAssembly.Module.imports(m).length,0)
  return new WebAssembly.Instance(m).exports
}
const first=load('layer1_quotient_triage_v3')
const second=load('layer2_hypergraph_algebra_vm_v3')
const L=11
let mons=[]
for (let i=0;i<=L;i++) for (let j=0;j<=L-i;j++) for (let k=0;k<=L-i-j;k++)
  mons.push([i,j,k,L-i-j-k])
const fixed=mons.findIndex(x=>x.join()==='0,2,0,9')
assert(fixed>=0)
const free=mons.filter((_,i)=>i!==fixed)
const n=free.length
assert.equal(n,363)
function run(p,seed) {
  for(let i=2;i*i<=p;i++) assert(p%i)
  function mod(a) {return (a%p+p)%p}
  function next() {
    seed=(Math.imul(seed,1664525)+1013904223)>>>0
    return seed%p
  }
  function row() {
    const v=next(), s=next(), a=s+v, b=s+3*v+1
    const terms=[mod(mod(v**3+9*v*v+6*v+1)*a),mod(-v*mod(a**3)),
        mod(mod(v*b)*mod(s*s)),mod(-v*b*b)]
    const power=terms.map(x=>{
      let z=[1]
      for (let i=1;i<=L;i++) z.push(mod(z[i-1]*x))
      return z
    })
    function evalMon([i,j,k,l]){
      return mod(mod(power[0][i]*power[1][j])*mod(power[2][k]*power[3][l]))
    }
    return [...free.map(evalMon),mod(-evalMon(mons[fixed]))]
  }
  const raw=Array.from({length:n},row)
  const M=raw.map(r=>r.slice())
  // The suite's input and working arrays start 0x20000 bytes apart.
  // Reduce to a 140 x 140 square block. The Layer 1 mask is never a rank test.
  const k=140, r=n-k
  for (let j=0;j<r;j++) {
    let h=j
    while(h<n && !M[h][j]) h++
    assert(h<n)
    const old=M[h]
    M[h]=M[j]
    M[j]=old
    let inv=1
    while(mod(old[j]*inv)!==1) inv++
    for (let i=j;i<=n;i++) old[i]=mod(old[i]*inv)
    for (let b=j+1;b<n;b++) {
      const a=M[b][j]
      for (let i=j;i<=n;i++) M[b][i]=mod(M[b][i]-old[i]*a)
    }
  }
  const mem=new DataView(second.memory.buffer)
  for (let i=0;i<k;i++) {
    for(let j=0;j<k;j++) mem.setUint32(0x10000+4*(i*k+j),M[i+r][j+r],true)
    mem.setUint32(0x51000+4*i,M[i+r][n],true)
  }
  mem.setUint32(0x220,1,true)
  first.init_quotient_router(8,32768,24576,10000)
  first.emit_l2_program(1,k,k,p)
  new Uint8Array(second.memory.buffer,0,512).set(new Uint8Array(first.memory.buffer,0x4000,512))
  assert(second.run_vm(512)>=0)
  const rank=mem.getUint32(0x208,true)
  assert.equal(rank,k)
  let x=Array(n).fill(0)
  for(let j=0;j<k;j++) x[j+r]=mem.getUint32(0x50000+4*j,true)
  for(let i=r-1;i>=0;i--) {
    let y=M[i][n]
    for(let j=i+1;j<n;j++) y-=x[j]*M[i][j]
    x[i]=mod(y)
  }
  for(const v of raw) assert.equal(mod(x.reduce((a,w,i)=>a+v[i]*w,0)-v[n]),0)
  console.error('prime',p,'pivots',r,'WASM rank',rank,'full residuals',n)
  x.splice(fixed,0,1)
  return x.map(v=>v>p/2?v-p:v)
}
const a=run(10009,317)
assert.deepEqual(a,run(10037,114))
console.log('U,V,W,I,coefficient')
mons.forEach((m,i)=>{if (a[i]) console.log([...m,a[i]].join())})

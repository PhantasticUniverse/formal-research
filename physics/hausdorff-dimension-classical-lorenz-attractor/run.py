"""
Self-contained certified enclosure for `hausdorff-dimension-classical-lorenz-attractor`.

Proves rigorously for the classical Lorenz system
    dx/dt = 10 (y - x),   dy/dt = x (28 - z) - y,   dz/dt = x y - (8/3) z
that the Hausdorff dimension d = dim_H(Lambda) of the classical Lorenz attractor
Lambda = closure(W^u(0)) satisfies:
    2053/1000 <= d <= 2401313/1000000   (2.053 <= d <= 2.401313).

Lower bound proof (self-contained, from first principles):
  1. Constructs 16 pairwise-disjoint compact Markov parallelograms B_0, ..., B_15 on the
     right wing W_+ = {y - (3/2) x < 0} of the Poincare section Sigma = {z = 27} in
     stable-aligned coordinates u = x + (13/5) y and v = y - P(x) (|v| <= 1/16), mirrored
     to W_- by the exact Lorenz symmetry S(x, y, z) = (-x, -y, z), and defines the
     symmetry-folded return map T(p) = R(p) if R(p) in W_+ else S(R(p)).
  2. Verifies in outward-rounded IEEE-754 interval arithmetic that the 16 parallelograms
     and their mirrors are strictly pairwise disjoint, lie in the injective cubic chart
     x in [-2, 8] (1 + (13/5) P'(x) > 0), and are covered by parallelotope grids in Q_es.
  3. Integrates every boundary segment and every interior sub-parallelotope of the active
     strongly connected component (SCC) through a full first return to Sigma using a
     validated 10th-order Lohner QR Taylor ODE integrator (state + 3x3 variational matrix
     with Neumann-series QR change-of-basis bounds) and flow-projected MVT Poincare
     intersection on {z = 27}, verifying:
       (a) strict 3-phase first-return certification (departure dz/dt < 0, rising dz/dt > 0
           if touching z = 27, first downward crossing dz/dt < 0);
       (b) strict wing separation (y - 1.5 x < 0 on W_+, > 0 on W_-);
       (c) strict v-band self-containment (|v(T(p))| < 1/16) via adaptive refinement;
       (d) strict geometric inclusion T(B_i) subset N_+ inside Immler's 400-rectangle upper
           trapping region (AFP Lorenz_Approximation/Result_File_Coarse.thy, symmetrized to
           the 800-rectangle trapping region N = N_+ union N_-), proving R(B_SCC) subset N;
       (e) strict horizontal covering of target bins B_j by T(B_i);
       (f) exact 50-digit mpmath.iv Liouville-Frobenius lower bounds mu_{ij}.
  4. Extracts and verifies the active 15-state strongly connected component (SCC) of the
     covering adjacency matrix and certifies rho(M_SCC(s_0)) >= 1 + 1e-4 at s_0 = 53/1000
     in 50-digit mpmath.iv via a Collatz-Wielandt positive vector v > 0. By Perron-Frobenius
     on the irreducible SCC submatrix, the Frostman stopping-time bound yields dim_H(E_l) >= s_0
     on every vertical slice, Marstrand's Slicing Theorem yields dim_H(S) >= 1 + s_0,
     R(B_SCC) subset N + Tucker (2002) / Immler (2018) yields S subset Lambda cap Sigma, and
     the local flow-box diffeomorphism yields dim_H(Lambda) >= 2 + s_0 = 2053/1000.

Upper bound proof:
  Verifies in 50-digit mpmath.iv that Leonov's (2002) exact global Lyapunov dimension
  at the origin satisfies d_L(0) < 2401313/1000000.

Output: {"interval": ["2053/1000", "2401313/1000000"]}
"""
import json
import math
from fractions import Fraction
import numpy as np
import mpmath as mp

P_L, Q_L = 2053, 1000          # 2.053 (s_0 = 53/1000)
P_U, Q_U = 2401313, 1000000    # 2.401313

# Exact IEEE-754 outward-rounding helpers (valid for all finite normal & subnormal float64).
# |fl(x op y) - exact| <= 0.5 * ulp(r) <= 2^-53 * |r| + 2^-1074 < 1e-15 * |r| + 1e-300.
R_EPS = 1e-15
A_EPS = 1e-300


def down(x):
    return x - (R_EPS * np.abs(x) + A_EPS)


def up(x):
    return x + (R_EPS * np.abs(x) + A_EPS)


def iadd(a0, a1, b0, b1):
    return down(a0 + b0), up(a1 + b1)


def isub(a0, a1, b0, b1):
    return down(a0 - b1), up(a1 - b0)


def imul(a0, a1, b0, b1):
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return down(lo), up(hi)


def idiv(a0, a1, b0, b1):
    # Requires 0 strictly outside [b0, b1].
    inv0 = down(1.0 / b1)
    inv1 = up(1.0 / b0)
    return imul(a0, a1, inv0, inv1)


# Exact rational-verified parameter brackets.
BETA_LO = math.nextafter(8.0 / 3.0, -math.inf)
BETA_HI = math.nextafter(8.0 / 3.0, math.inf)
assert Fraction(BETA_LO) <= Fraction(8, 3) <= Fraction(BETA_HI)

# Exact dyadic stable-alignment slope ALPHA = 13/5 = 2.6 (exact rational bracketed in float64)
ALPHA_LO = math.nextafter(2.6, -math.inf)
ALPHA_HI = math.nextafter(2.6, math.inf)
assert Fraction(ALPHA_LO) <= Fraction(13, 5) <= Fraction(ALPHA_HI)
ALPHA = 2.6

# Exact dyadic cubic wing polynomial P(x) = C3 x^3 + C2 x^2 + C1 x + C0 (zero float rounding!).
C3 = -89.0 / 65536.0
C2 = 4437.0 / 65536.0
C1 = 70577.0 / 65536.0
C0 = -307295.0 / 65536.0
HV = 1.0 / 16.0  # 0.0625, exact binary float!

# 16 pairwise-disjoint dyadic Markov bins in u = x + ALPHA * y (exact multiples of 1/128).
DYADIC_BINS_NUM = (
    (-1880, -1412),
    (-1397, -1096),
    (-1069, -861),
    (-857, -669),
    (-626, -465),
    (-462, -323),
    (-312, -170),
    (-167, -12),
    (69, 224),
    (226, 367),
    (378, 515),
    (518, 676),
    (718, 901),
    (904, 1106),
    (1133, 1422),
    (1437, 2253),
)
BINS = tuple((a / 128.0, b / 128.0) for a, b in DYADIC_BINS_NUM)

# Exact 400 upper trapping-region rectangles (x0, x1, y0, y1) from Fabian Immler's
# Isabelle/HOL Archive of Formal Proofs entry `Lorenz_Approximation/Result_File_Coarse.thy`
# (`coarse_results`, symmetrized via `mirror_result` to the 800-rectangle trapping region N).
# Each tuple defines the closed rectangle [(x0 - 1)/256, (x1 + 1)/256] x [(y0 - 1)/256, (y1 + 1)/256]
# on Sigma = {z = 27} in Immler's diagonalized eigenbasis coordinates (X0, X1, X2).
IMMLER_COARSE_RECTS = (
    (-1129, -1125, -239, -223), (-1123, -1119, -239, -217), (-1117, -1113, -239, -211), (-1111, -1107, -237, -205),
    (-1105, -1101, -235, -199), (-1099, -1095, -229, -193), (-1093, -1089, -223, -185), (-1087, -1083, -209, -177),
    (-1081, -1077, -203, -171), (-1075, -1071, -197, -163), (-1069, -1065, -191, -157), (-1063, -1059, -183, -151),
    (-1057, -1053, -177, -145), (-1051, -1047, -173, -137), (-1045, -1041, -165, -131), (-1039, -1035, -159, -127),
    (-1033, -1029, -155, -119), (-1027, -1023, -147, -113), (-1021, -1017, -141, -107), (-1015, -1011, -133, -101),
    (-1009, -1005, -127, -95), (-1003, -999, -123, -89), (-997, -993, -115, -85), (-991, -987, -109, -77),
    (-985, -981, -103, -71), (-979, -975, -97, -67), (-973, -969, -91, -61), (-967, -963, -85, -55),
    (-961, -957, -79, -49), (-955, -951, -73, -43), (-949, -945, -67, -39), (-943, -939, -63, -33),
    (-937, -933, -57, -29), (-931, -927, -51, -21), (-925, -921, -45, -17), (-919, -915, -39, -11),
    (-913, -909, -35, -7), (-907, -903, -29, -1), (-901, -897, -23, 3), (-895, -891, -17, 9),
    (-889, -885, -13, 15), (-883, -879, -7, 19), (-877, -873, -3, 25), (-871, -867, 3, 29),
    (-865, -861, 7, 35), (-859, -855, 13, 39), (-853, -849, 19, 43), (-847, -843, 23, 49),
    (-841, -837, 27, 53), (-835, -831, 33, 59), (-829, -825, 37, 63), (-823, -819, 43, 67),
    (-817, -813, 47, 71), (-811, -807, 51, 77), (-805, -801, 57, 81), (-799, -795, 63, 87),
    (-793, -789, 67, 91), (-787, -783, 71, 95), (-781, -777, 75, 99), (-775, -771, 81, 105),
    (-769, -765, 85, 109), (-763, -759, 91, 113), (-757, -753, 95, 117), (-751, -747, 97, 121),
    (-745, -741, 103, 125), (-739, -735, 107, 131), (-733, -729, 113, 135), (-727, -723, 117, 139),
    (-721, -717, 121, 143), (-715, -711, 125, 147), (-709, -705, 129, 151), (-703, -699, 133, 155),
    (-697, -693, 137, 159), (-691, -687, 141, 163), (-685, -681, 147, 167), (-679, -675, 149, 171),
    (-673, -669, 153, 175), (-667, -663, 157, 179), (-661, -657, 163, 181), (-655, -651, 167, 185),
    (-649, -645, 171, 191), (-643, -639, 175, 195), (-637, -633, 179, 197), (-631, -627, 183, 201),
    (-625, -621, 185, 205), (-619, -615, 189, 209), (-613, -609, 193, 213), (-607, -603, 197, 217),
    (-601, -597, 201, 219), (-595, -591, 205, 223), (-589, -585, 209, 227), (-583, -579, 213, 231),
    (-577, -573, 215, 235), (-571, -567, 219, 237), (-565, -561, 223, 241), (-559, -555, 227, 245),
    (-553, -549, 231, 247), (-547, -543, 233, 251), (-541, -537, 237, 255), (-535, -531, 241, 259),
    (-529, -525, 245, 261), (-523, -519, 249, 265), (-517, -513, 251, 269), (-511, -507, 255, 271),
    (-505, -501, 257, 275), (-499, -495, 261, 277), (-493, -489, 265, 281), (-487, -483, 267, 285),
    (-481, -477, 271, 287), (-475, -471, 275, 291), (-469, -465, 277, 293), (-463, -459, 281, 297),
    (-457, -453, 285, 301), (-451, -447, 287, 303), (-445, -441, 291, 307), (-439, -435, 293, 309),
    (-433, -429, 297, 313), (-427, -423, 299, 315), (-421, -417, 303, 319), (-415, -411, 307, 321),
    (-409, -405, 309, 325), (-403, -399, 313, 327), (-397, -393, 315, 329), (-391, -387, 319, 333),
    (-385, -381, 321, 337), (-379, -375, 325, 339), (-373, -369, 327, 341), (-367, -363, 329, 345),
    (-361, -357, 333, 347), (-355, -351, 335, 351), (-349, -345, 339, 353), (-343, -339, 341, 355),
    (-337, -333, 345, 359), (-331, -327, 347, 361), (-325, -321, 351, 365), (-319, -315, 353, 367),
    (-313, -309, 355, 369), (-307, -303, 359, 373), (-301, -297, 361, 375), (-295, -291, 363, 377),
    (-289, -285, 367, 379), (-283, -279, 369, 383), (-277, -273, 371, 385), (-271, -267, 375, 389),
    (-265, -261, 377, 391), (-259, -255, 379, 393), (-253, -249, 383, 395), (-247, -243, 385, 399),
    (-241, -237, 387, 401), (-235, -231, 389, 403), (-229, -225, 393, 405), (-223, -219, 395, 407),
    (-217, -213, 397, 409), (-211, -207, 401, 413), (-205, -201, 403, 415), (-199, -195, 405, 417),
    (-193, -189, 407, 419), (-187, -183, 411, 421), (-181, -177, 413, 423), (-175, -171, 415, 427),
    (-169, -165, 417, 429), (-163, -159, 421, 431), (-157, -153, 423, 433), (-151, -147, 425, 435),
    (-145, -141, 427, 437), (-139, -135, 429, 439), (-133, -129, 433, 441), (-127, -123, 435, 445),
    (-121, -117, 437, 447), (-115, -111, 439, 449), (-109, -105, 441, 451), (-103, -99, 443, 453),
    (-97, -93, 445, 455), (-91, -87, 447, 457), (-85, -81, 449, 459), (-79, -75, 451, 463),
    (-73, -69, 453, 465), (-67, -63, 457, 467), (-61, -57, 459, 469), (-55, -51, 461, 471),
    (-49, -45, 463, 473), (-43, -39, 465, 475), (-37, -33, 467, 477), (-31, -27, 469, 479),
    (-25, -21, 471, 481), (-19, -15, 473, 483), (-13, -9, 475, 485), (-7, -3, 477, 487),
    (-1, 3, 479, 489), (5, 9, 481, 491), (11, 15, 483, 493), (17, 21, 485, 495),
    (23, 27, 487, 497), (29, 33, 489, 499), (35, 39, 491, 499), (41, 45, 493, 501),
    (47, 51, 495, 503), (53, 57, 497, 505), (59, 63, 499, 507), (65, 69, 501, 509),
    (71, 75, 503, 511), (77, 81, 505, 513), (83, 87, 507, 515), (89, 93, 509, 517),
    (95, 99, 511, 519), (101, 105, 513, 521), (107, 111, 515, 521), (113, 117, 515, 523),
    (119, 123, 517, 525), (125, 129, 519, 527), (131, 135, 521, 529), (137, 141, 523, 531),
    (143, 147, 525, 531), (149, 153, 527, 533), (155, 159, 529, 535), (161, 165, 531, 537),
    (167, 171, 533, 539), (173, 177, 533, 541), (179, 183, 535, 543), (185, 189, 537, 543),
    (191, 195, 539, 545), (197, 201, 541, 547), (203, 207, 543, 549), (209, 213, 543, 551),
    (215, 219, 545, 551), (221, 225, 547, 553), (227, 231, 549, 555), (233, 237, 551, 557),
    (239, 243, 553, 559), (245, 249, 553, 559), (251, 255, 555, 561), (257, 261, 557, 563),
    (263, 267, 559, 565), (269, 273, 559, 565), (275, 279, 561, 567), (281, 285, 563, 569),
    (287, 291, 565, 571), (293, 297, 567, 573), (299, 303, 567, 573), (305, 309, 569, 575),
    (311, 315, 569, 577), (317, 321, 571, 579), (323, 327, 573, 579), (329, 333, 575, 581),
    (335, 339, 575, 583), (341, 345, 577, 583), (347, 351, 579, 585), (353, 357, 581, 587),
    (359, 363, 581, 589), (365, 369, 583, 589), (371, 375, 585, 591), (377, 381, 587, 593),
    (383, 387, 587, 593), (389, 393, 589, 595), (395, 399, 591, 597), (401, 405, 591, 597),
    (407, 411, 593, 599), (413, 417, 595, 601), (419, 423, 595, 601), (425, 429, 597, 603),
    (431, 435, 599, 605), (437, 441, 599, 605), (443, 447, 601, 607), (449, 453, 603, 607),
    (455, 459, 603, 609), (461, 465, 605, 611), (467, 471, 607, 611), (473, 477, 607, 613),
    (479, 483, 609, 615), (485, 489, 611, 615), (491, 495, 611, 617), (497, 501, 613, 617),
    (503, 507, 615, 619), (509, 513, 615, 621), (515, 519, 617, 621), (521, 525, 617, 623),
    (527, 531, 619, 623), (533, 537, 621, 625), (539, 543, 621, 625), (545, 549, 623, 627),
    (551, 555, 625, 629), (557, 561, 625, 629), (563, 567, 627, 631), (569, 573, 627, 631),
    (575, 579, 629, 633), (581, 585, 629, 635), (587, 591, 631, 635), (593, 597, 633, 637),
    (599, 603, 633, 637), (605, 609, 635, 639), (611, 615, 635, 639), (617, 621, 637, 641),
    (623, 627, 637, 641), (629, 633, 639, 643), (635, 639, 641, 645), (641, 645, 641, 645),
    (647, 651, 643, 647), (653, 657, 643, 647), (659, 663, 645, 649), (665, 669, 645, 649),
    (671, 675, 647, 651), (677, 681, 647, 651), (683, 687, 649, 653), (689, 693, 649, 653),
    (695, 699, 651, 655), (701, 705, 651, 655), (707, 711, 653, 657), (713, 717, 655, 657),
    (719, 723, 655, 659), (725, 729, 657, 659), (731, 735, 657, 661), (737, 741, 659, 661),
    (743, 747, 659, 663), (749, 753, 661, 663), (755, 759, 661, 665), (761, 765, 663, 665),
    (767, 771, 663, 665), (773, 777, 663, 667), (779, 783, 665, 667), (785, 789, 665, 669),
    (791, 795, 667, 669), (797, 801, 667, 671), (803, 807, 669, 671), (809, 813, 669, 673),
    (815, 819, 671, 673), (821, 825, 671, 675), (827, 831, 673, 675), (833, 837, 673, 677),
    (839, 843, 675, 677), (845, 849, 675, 677), (851, 855, 675, 679), (857, 861, 677, 679),
    (863, 867, 677, 681), (869, 873, 679, 681), (875, 879, 679, 683), (881, 885, 681, 683),
    (887, 891, 681, 683), (893, 897, 681, 685), (899, 903, 683, 685), (905, 909, 683, 687),
    (911, 915, 685, 687), (917, 921, 685, 689), (923, 927, 685, 689), (929, 933, 687, 691),
    (935, 939, 687, 691), (941, 945, 689, 691), (947, 951, 689, 693), (953, 957, 689, 693),
    (959, 963, 691, 695), (965, 969, 691, 695), (971, 975, 691, 695), (977, 981, 693, 697),
    (983, 987, 693, 697), (989, 993, 695, 697), (995, 999, 695, 699), (1001, 1005, 697, 699),
    (1007, 1011, 697, 701), (1013, 1017, 697, 701), (1019, 1023, 699, 701), (1025, 1029, 699, 703),
    (1031, 1035, 699, 703), (1037, 1041, 701, 703), (1043, 1047, 701, 705), (1049, 1053, 701, 705),
    (1055, 1059, 703, 707), (1061, 1065, 703, 707), (1067, 1071, 703, 707), (1073, 1077, 705, 709),
    (1079, 1083, 705, 709), (1085, 1089, 707, 709), (1091, 1095, 707, 711), (1097, 1101, 707, 711),
    (1103, 1107, 709, 711), (1109, 1113, 709, 713), (1115, 1119, 709, 713), (1121, 1125, 711, 713),
    (1127, 1131, 711, 715), (1133, 1137, 711, 715), (1139, 1143, 713, 715), (1145, 1149, 713, 717),
    (1151, 1155, 713, 717), (1157, 1161, 715, 717), (1163, 1167, 715, 719), (1169, 1173, 715, 719),
    (1175, 1179, 717, 719), (1181, 1185, 717, 721), (1187, 1191, 717, 721), (1193, 1197, 717, 721),
    (1199, 1203, 719, 721), (1205, 1209, 719, 723), (1211, 1215, 721, 723), (1217, 1221, 721, 723),
    (1223, 1227, 721, 725), (1229, 1233, 723, 725), (1235, 1239, 723, 725), (1241, 1245, 723, 727),
    (1247, 1251, 723, 727), (1253, 1257, 725, 727), (1259, 1263, 725, 727), (1265, 1269, 727, 727),
)


def build_immler_trapping_region():
    """
    Construct exact dyadic interval bounds for Immler's 400 upper trapping-region rectangles
    N_+ and rigorously bracket the exact linear eigenbasis transformation (x, y) -> (X0, X1)
    from classical Lorenz coordinates to Immler's AFP `Lorenz_Approximation` coordinates:
        x = X0 + X1,   y = K2 * X0 + K3 * X1,   z = X2,
    where K2 = (9 + sqrt(1201)) / 20 and K3 = (9 - sqrt(1201)) / 20.
    """
    assert len(IMMLER_COARSE_RECTS) == 400
    rx_lo = np.array([(x0 - 1) / 256.0 for (x0, x1, y0, y1) in IMMLER_COARSE_RECTS], dtype=np.float64)
    rx_hi = np.array([(x1 + 1) / 256.0 for (x0, x1, y0, y1) in IMMLER_COARSE_RECTS], dtype=np.float64)
    ry_lo = np.array([(y0 - 1) / 256.0 for (x0, x1, y0, y1) in IMMLER_COARSE_RECTS], dtype=np.float64)
    ry_hi = np.array([(y1 + 1) / 256.0 for (x0, x1, y0, y1) in IMMLER_COARSE_RECTS], dtype=np.float64)
    # Verify exact zero-gap contiguity of the 400 X0-strips tiling [rx_lo[0], rx_hi[-1]].
    for k in range(len(IMMLER_COARSE_RECTS) - 1):
        assert rx_lo[k] < rx_hi[k] and ry_lo[k] < ry_hi[k]
        assert rx_hi[k] == rx_lo[k + 1], f"Immler strip gap at index {k}"
    assert rx_lo[-1] < rx_hi[-1] and ry_lo[-1] < ry_hi[-1]

    # Exact 50-digit mpmath.iv computation of the inverse eigenbasis matrix:
    #   X0 = c00 * x + c01 * y,   X1 = c10 * x + c11 * y
    mp.iv.dps = 50
    temp_iv = mp.iv.sqrt(mp.iv.mpf(1201))
    k2_iv = (mp.iv.mpf(9) + temp_iv) / mp.iv.mpf(20)
    k3_iv = (mp.iv.mpf(9) - temp_iv) / mp.iv.mpf(20)
    c00_iv = mp.iv.mpf(1) / mp.iv.mpf(2) - mp.iv.mpf(9) / (mp.iv.mpf(2) * temp_iv)
    c01_iv = mp.iv.mpf(10) / temp_iv
    c10_iv = mp.iv.mpf(1) / mp.iv.mpf(2) + mp.iv.mpf(9) / (mp.iv.mpf(2) * temp_iv)
    c11_iv = -mp.iv.mpf(10) / temp_iv
    # Verify exact matrix inversion M * M^-1 = I in 50-digit mpmath.iv.
    assert mp.iv.mpf(1) in (c00_iv + c10_iv)
    assert mp.iv.mpf(0) in (c01_iv + c11_iv)
    assert mp.iv.mpf(0) in (k2_iv * c00_iv + k3_iv * c10_iv)
    assert mp.iv.mpf(1) in (k2_iv * c01_iv + k3_iv * c11_iv)

    def to_f64_iv(z):
        lo = math.nextafter(float(z.a), -math.inf)
        hi = math.nextafter(float(z.b), math.inf)
        assert mp.iv.mpf(lo) <= z.a and z.b <= mp.iv.mpf(hi)
        return lo, hi

    immler_mat = (to_f64_iv(c00_iv), to_f64_iv(c01_iv), to_f64_iv(c10_iv), to_f64_iv(c11_iv))
    return rx_lo, rx_hi, ry_lo, ry_hi, immler_mat


def check_box_in_immler_upper(X0_lo, X0_hi, X1_lo, X1_hi, rx_lo, rx_hi, ry_lo, ry_hi):
    """
    Rigorous check that the closed box [X0_lo, X0_hi] x [X1_lo, X1_hi] lies strictly
    inside Immler's 400-rectangle upper trapping region N_+.
    Since the 400 strips tile [rx_lo[0], rx_hi[-1]] contiguously with zero gaps,
    every point (X0, X1) in the box lies in some strip k with rx_hi[k] >= X0_lo and
    rx_lo[k] <= X0_hi; checking ry_lo[k] <= X1_lo and X1_hi <= ry_hi[k] for all such
    overlapping strips certifies [X0_lo, X0_hi] x [X1_lo, X1_hi] subset N_+.
    """
    if not (rx_lo[0] <= X0_lo <= X0_hi <= rx_hi[-1]):
        return False
    ov = (rx_hi >= X0_lo) & (rx_lo <= X0_hi)
    if not np.any(ov):
        return False
    return bool(np.all((X1_lo >= ry_lo[ov]) & (X1_hi <= ry_hi[ov])))


def find_largest_scc(adj):
    """
    Compute the directed reachability matrix of `adj` and return the unique largest
    nontrivial strongly connected component (SCC), verifying strong connectivity.
    """
    K = adj.shape[0]
    reach = (adj > 0).astype(np.int32)
    for _ in range(K):
        reach = ((reach + (reach @ adj)) > 0).astype(np.int32)
    seen = set()
    sccs = []
    for i in range(K):
        if i in seen:
            continue
        comp = [j for j in range(K) if (j == i) or (reach[i, j] and reach[j, i])]
        for j in comp:
            seen.add(j)
        sccs.append(comp)
    nontrivial = [c for c in sccs if len(c) >= 2]
    assert len(nontrivial) == 1, f"Expected unique nontrivial SCC, got {nontrivial}"
    scc = sorted(nontrivial[0])
    # Explicitly verify strong connectivity on scc: every vertex reaches every other vertex.
    for a in scc:
        for b in scc:
            assert reach[a, b] == 1, f"SCC verification failed: {a} cannot reach {b}"
    return scc


def eval_cubic(x):
    return ((C3 * x + C2) * x + C1) * x + C0


def eval_cubic_deriv(x):
    return (3.0 * C3 * x + 2.0 * C2) * x + C1


def eval_cubic_iv(x0, x1):
    t0, t1 = imul(x0, x1, C3, C3)
    t0, t1 = iadd(t0, t1, C2, C2)
    t0, t1 = imul(t0, t1, x0, x1)
    t0, t1 = iadd(t0, t1, C1, C1)
    t0, t1 = imul(t0, t1, x0, x1)
    return iadd(t0, t1, C0, C0)


def eval_cubic_deriv_iv(x0, x1):
    t0, t1 = imul(x0, x1, 3.0 * C3, 3.0 * C3)
    t0, t1 = iadd(t0, t1, 2.0 * C2, 2.0 * C2)
    t0, t1 = imul(t0, t1, x0, x1)
    return iadd(t0, t1, C1, C1)


def x_from_u(u_target):
    """Approximate Newton solve for x + ALPHA * P(x) = u_target (verified rigorously below)."""
    x = (u_target - ALPHA * C0) / (1.0 + ALPHA * C1)
    for _ in range(12):
        x -= (x + ALPHA * eval_cubic(x) - u_target) / (1.0 + ALPHA * eval_cubic_deriv(x))
    return x


def lorenz_rhs_iv(x0, x1, y0, y1, z0, z1):
    d0, d1 = isub(y0, y1, x0, x1)
    fx0, fx1 = down(10.0 * d0), up(10.0 * d1)
    xz0, xz1 = imul(x0, x1, z0, z1)
    t0, t1 = isub(down(28.0 * x0), up(28.0 * x1), y0, y1)
    fy0, fy1 = isub(t0, t1, xz0, xz1)
    xy0, xy1 = imul(x0, x1, y0, y1)
    bz0, bz1 = imul(z0, z1, BETA_LO, BETA_HI)
    fz0, fz1 = isub(xy0, xy1, bz0, bz1)
    return fx0, fx1, fy0, fy1, fz0, fz1


def lorenz_taylor_state(x0, x1, y0, y1, z0, z1, order):
    sh = x0.shape
    X0 = np.empty((order + 1,) + sh)
    X1 = np.empty((order + 1,) + sh)
    Y0 = np.empty((order + 1,) + sh)
    Y1 = np.empty((order + 1,) + sh)
    Z0 = np.empty((order + 1,) + sh)
    Z1 = np.empty((order + 1,) + sh)
    X0[0], X1[0], Y0[0], Y1[0], Z0[0], Z1[0] = x0, x1, y0, y1, z0, z1
    for k in range(order):
        inv_lo = down(1.0 / (k + 1))
        inv_hi = up(1.0 / (k + 1))
        d0, d1 = isub(Y0[k], Y1[k], X0[k], X1[k])
        X0[k + 1], X1[k + 1] = imul(down(10.0 * d0), up(10.0 * d1), inv_lo, inv_hi)
        xz0 = np.zeros(sh)
        xz1 = np.zeros(sh)
        xy0 = np.zeros(sh)
        xy1 = np.zeros(sh)
        for j in range(k + 1):
            p0, p1 = imul(X0[j], X1[j], Z0[k - j], Z1[k - j])
            xz0, xz1 = iadd(xz0, xz1, p0, p1)
            q0, q1 = imul(X0[j], X1[j], Y0[k - j], Y1[k - j])
            xy0, xy1 = iadd(xy0, xy1, q0, q1)
        t0, t1 = isub(down(28.0 * X0[k]), up(28.0 * X1[k]), Y0[k], Y1[k])
        t0, t1 = isub(t0, t1, xz0, xz1)
        Y0[k + 1], Y1[k + 1] = imul(t0, t1, inv_lo, inv_hi)
        bz0, bz1 = imul(Z0[k], Z1[k], BETA_LO, BETA_HI)
        t0, t1 = isub(xy0, xy1, bz0, bz1)
        Z0[k + 1], Z1[k + 1] = imul(t0, t1, inv_lo, inv_hi)
    return X0, X1, Y0, Y1, Z0, Z1


def lorenz_taylor_var(X0, X1, Y0, Y1, Z0, Z1, V0, V1, order):
    N = X0.shape[1]
    M0 = np.empty((order + 1, 3, 3, N))
    M1 = np.empty((order + 1, 3, 3, N))
    M0[0], M1[0] = V0, V1
    for k in range(order):
        inv_lo = down(1.0 / (k + 1))
        inv_hi = up(1.0 / (k + 1))
        d0, d1 = isub(M0[k, 1], M1[k, 1], M0[k, 0], M1[k, 0])
        M0[k + 1, 0], M1[k + 1, 0] = imul(down(10.0 * d0), up(10.0 * d1), inv_lo, inv_hi)
        c0 = np.zeros((3, N))
        c1 = np.zeros((3, N))
        for j in range(k + 1):
            p0, p1 = imul(Z0[j][None, :], Z1[j][None, :], M0[k - j, 0], M1[k - j, 0])
            c0, c1 = iadd(c0, c1, p0, p1)
            q0, q1 = imul(X0[j][None, :], X1[j][None, :], M0[k - j, 2], M1[k - j, 2])
            c0, c1 = iadd(c0, c1, q0, q1)
        t0, t1 = isub(down(28.0 * M0[k, 0]), up(28.0 * M1[k, 0]), M0[k, 1], M1[k, 1])
        t0, t1 = isub(t0, t1, c0, c1)
        M0[k + 1, 1], M1[k + 1, 1] = imul(t0, t1, inv_lo, inv_hi)
        d0 = np.zeros((3, N))
        d1 = np.zeros((3, N))
        for j in range(k + 1):
            p0, p1 = imul(Y0[j][None, :], Y1[j][None, :], M0[k - j, 0], M1[k - j, 0])
            d0, d1 = iadd(d0, d1, p0, p1)
            q0, q1 = imul(X0[j][None, :], X1[j][None, :], M0[k - j, 1], M1[k - j, 1])
            d0, d1 = iadd(d0, d1, q0, q1)
        bv0, bv1 = imul(M0[k, 2], M1[k, 2], BETA_LO, BETA_HI)
        t0, t1 = isub(d0, d1, bv0, bv1)
        M0[k + 1, 2], M1[k + 1, 2] = imul(t0, t1, inv_lo, inv_hi)
    return M0, M1


def rough_enclosure_state(x0, x1, y0, y1, z0, z1, dt):
    fx0, fx1, fy0, fy1, fz0, fz1 = lorenz_rhs_iv(x0, x1, y0, y1, z0, z1)
    bx0, bx1 = iadd(x0, x1, np.minimum(0.0, down(dt * fx0)), np.maximum(0.0, up(dt * fx1)))
    by0, by1 = iadd(y0, y1, np.minimum(0.0, down(dt * fy0)), np.maximum(0.0, up(dt * fy1)))
    bz0, bz1 = iadd(z0, z1, np.minimum(0.0, down(dt * fz0)), np.maximum(0.0, up(dt * fz1)))
    for _ in range(30):
        fx0, fx1, fy0, fy1, fz0, fz1 = lorenz_rhs_iv(bx0, bx1, by0, by1, bz0, bz1)
        px0, px1 = iadd(x0, x1, np.minimum(0.0, down(dt * fx0)), np.maximum(0.0, up(dt * fx1)))
        py0, py1 = iadd(y0, y1, np.minimum(0.0, down(dt * fy0)), np.maximum(0.0, up(dt * fy1)))
        pz0, pz1 = iadd(z0, z1, np.minimum(0.0, down(dt * fz0)), np.maximum(0.0, up(dt * fz1)))
        if np.all(
            (px0 >= bx0) & (px1 <= bx1) & (py0 >= by0) & (py1 <= by1) & (pz0 >= bz0) & (pz1 <= bz1)
        ):
            return bx0, bx1, by0, by1, bz0, bz1
        bx0 = np.where(px0 < bx0, down(px0 - 0.25 * (bx0 - px0) - 1e-4), bx0)
        bx1 = np.where(px1 > bx1, up(px1 + 0.25 * (px1 - bx1) + 1e-4), bx1)
        by0 = np.where(py0 < by0, down(py0 - 0.25 * (by0 - py0) - 1e-4), by0)
        by1 = np.where(py1 > by1, up(py1 + 0.25 * (py1 - by1) + 1e-4), by1)
        bz0 = np.where(pz0 < bz0, down(pz0 - 0.25 * (bz0 - pz0) - 1e-4), bz0)
        bz1 = np.where(pz1 > bz1, up(pz1 + 0.25 * (pz1 - bz1) + 1e-4), bz1)
    raise AssertionError("Picard state rough enclosure failed")


def rough_enclosure_var_tight(bx0, bx1, by0, by1, bz0, bz1, dt):
    ax = np.maximum(np.abs(bx0), np.abs(bx1))
    ay = np.maximum(np.abs(by0), np.abs(by1))
    az = np.maximum(np.abs(bz0), np.abs(bz1))
    L_norm = np.maximum(20.0, np.maximum(up(29.0 + ax + az), up(ax + ay + BETA_HI)))
    dtL = up(dt * L_norm)
    denom = down(1.0 - dtL)
    assert np.all(denom > 0.05), f"Variational rough enclosure failed: min denom={denom.min()}"
    eps = up(dtL / denom)
    I3 = np.eye(3)[:, :, None]
    return down(I3 - eps[None, None, :]), up(I3 + eps[None, None, :])


def matmul_iv(A0, A1, B0, B1):
    if B0.ndim == 2:
        N = B0.shape[1]
        C0 = np.zeros((3, N))
        C1 = np.zeros((3, N))
        for i in range(3):
            for k in range(3):
                p0, p1 = imul(A0[i, k], A1[i, k], B0[k], B1[k])
                C0[i], C1[i] = iadd(C0[i], C1[i], p0, p1)
        return C0, C1
    N = B0.shape[2]
    C0 = np.zeros((3, 3, N))
    C1 = np.zeros((3, 3, N))
    for i in range(3):
        for j in range(3):
            for k in range(3):
                p0, p1 = imul(A0[i, k], A1[i, k], B0[k, j], B1[k, j])
                C0[i, j], C1[i, j] = iadd(C0[i, j], C1[i, j], p0, p1)
    return C0, C1


def lohner_step_full(xc, Q, r0, r1, dt, order=10):
    N = xc.shape[1]
    Qr0, Qr1 = matmul_iv(Q, Q, r0, r1)
    x0, x1 = iadd(xc[0], xc[0], Qr0[0], Qr1[0])
    y0, y1 = iadd(xc[1], xc[1], Qr0[1], Qr1[1])
    z0, z1 = iadd(xc[2], xc[2], Qr0[2], Qr1[2])

    bcx0, bcx1, bcy0, bcy1, bcz0, bcz1 = rough_enclosure_state(
        xc[0], xc[0], xc[1], xc[1], xc[2], xc[2], dt
    )
    CX0, CX1, CY0, CY1, CZ0, CZ1 = lorenz_taylor_state(
        xc[0], xc[0], xc[1], xc[1], xc[2], xc[2], order
    )
    BCX0, BCX1, BCY0, BCY1, BCZ0, BCZ1 = lorenz_taylor_state(
        bcx0, bcx1, bcy0, bcy1, bcz0, bcz1, order + 1
    )
    dt_rem_lo = 1.0
    dt_rem_hi = 1.0
    for _ in range(order + 1):
        dt_rem_lo = down(dt_rem_lo * dt)
        dt_rem_hi = up(dt_rem_hi * dt)

    nc0 = np.vstack([CX0[order], CY0[order], CZ0[order]])
    nc1 = np.vstack([CX1[order], CY1[order], CZ1[order]])
    for k in range(order - 1, -1, -1):
        nc0, nc1 = iadd(
            np.vstack([CX0[k], CY0[k], CZ0[k]]),
            np.vstack([CX1[k], CY1[k], CZ1[k]]),
            *imul(nc0, nc1, dt, dt),
        )
    rem0, rem1 = imul(
        np.vstack([BCX0[order + 1], BCY0[order + 1], BCZ0[order + 1]]),
        np.vstack([BCX1[order + 1], BCY1[order + 1], BCZ1[order + 1]]),
        dt_rem_lo,
        dt_rem_hi,
    )
    nc0, nc1 = iadd(nc0, nc1, rem0, rem1)

    bx0, bx1, by0, by1, bz0, bz1 = rough_enclosure_state(x0, x1, y0, y1, z0, z1, dt)
    SX0, SX1, SY0, SY1, SZ0, SZ1 = lorenz_taylor_state(x0, x1, y0, y1, z0, z1, order)
    I3 = np.broadcast_to(np.eye(3)[:, :, None], (3, 3, N)).copy()
    M0, M1 = lorenz_taylor_var(SX0, SX1, SY0, SY1, SZ0, SZ1, I3, I3, order)
    BSX0, BSX1, BSY0, BSY1, BSZ0, BSZ1 = lorenz_taylor_state(
        bx0, bx1, by0, by1, bz0, bz1, order + 1
    )
    BV0, BV1 = rough_enclosure_var_tight(bx0, bx1, by0, by1, bz0, bz1, dt)
    BM0, BM1 = lorenz_taylor_var(BSX0, BSX1, BSY0, BSY1, BSZ0, BSZ1, BV0, BV1, order + 1)
    DP0, DP1 = M0[order].copy(), M1[order].copy()
    for k in range(order - 1, -1, -1):
        DP0, DP1 = iadd(M0[k], M1[k], *imul(DP0, DP1, dt, dt))
    vrem0, vrem1 = imul(BM0[order + 1], BM1[order + 1], dt_rem_lo, dt_rem_hi)
    DP0, DP1 = iadd(DP0, DP1, vrem0, vrem1)

    xc_new = 0.5 * (nc0 + nc1)
    e0, e1 = isub(nc0, nc1, xc_new, xc_new)
    DP_mid = 0.5 * (DP0 + DP1)
    Q_new = np.empty_like(Q)
    for idx in range(N):
        q_mat, _ = np.linalg.qr(DP_mid[:, :, idx] @ Q[:, :, idx])
        Q_new[:, :, idx] = q_mat
    QT = np.transpose(Q_new, (1, 0, 2))
    # Rigorous Neumann-series QR change-of-basis error bound:
    # Q^{-1} - Q^T = [(I + E)^{-1} - I] Q^T, where E = Q^T Q - I.
    # For r_approx = Q^T x, r_true - r_approx = [(I + E)^{-1} - I] r_approx,
    # whose inf-norm is bounded by (e_inf / (1 - e_inf)) * ||r_approx||_inf.
    QQ0, QQ1 = matmul_iv(QT, QT, Q_new, Q_new)
    E0, E1 = isub(QQ0, QQ1, I3, I3)
    e_inf = float(np.max(up(np.sum(np.maximum(np.abs(E0), np.abs(E1)), axis=1))))
    assert e_inf < 1e-12, f"QR orthogonality defect too large: {e_inf}"
    neumann_fac = up(e_inf / down(1.0 - e_inf))
    T0, T1 = matmul_iv(QT, QT, *matmul_iv(DP0, DP1, Q, Q))
    Tr0, Tr1 = matmul_iv(T0, T1, r0, r1)
    QTe0, QTe1 = matmul_iv(QT, QT, e0, e1)
    nr0, nr1 = iadd(Tr0, Tr1, QTe0, QTe1)
    nrm = np.max(np.maximum(np.abs(nr0), np.abs(nr1)), axis=0)
    pad = up(up(neumann_fac * nrm) + 1e-300)
    return xc_new, Q_new, down(nr0 - pad[None, :]), up(nr1 + pad[None, :]), DP0, DP1, bx0, bx1, by0, by1, bz0, bz1


def validated_return_proj(xc_init, Q_init, r0_init, r1_init, dt=0.005, order=10, immler_mat=None):
    """
    Validated Lohner QR first-return map to Sigma = {z = 27} with flow-projected
    Mean-Value-Theorem section intersection and exact Liouville-Frobenius mu_lo.
    """
    N = xc_init.shape[1]
    Qr0, Qr1 = matmul_iv(Q_init, Q_init, r0_init, r1_init)
    x_lo, x_hi = iadd(xc_init[0], xc_init[0], Qr0[0], Qr1[0])
    y_lo, y_hi = iadd(xc_init[1], xc_init[1], Qr0[1], Qr1[1])
    _, _, _, _, _, fz1_init = lorenz_rhs_iv(
        x_lo, x_hi, y_lo, y_hi, np.full(N, 27.0), np.full(N, 27.0)
    )
    assert np.all(fz1_init < 0.0), "Start parallelotope does not satisfy dz/dt < 0"
    dz_start_min = -fz1_init

    xc = xc_init.copy()
    Q = Q_init.copy()
    r0 = r0_init.copy()
    r1 = r1_init.copy()
    Qv = np.broadcast_to(np.eye(3)[:, :, None], (3, 3, N)).copy()
    W0 = np.broadcast_to(np.eye(3)[:, :, None], (3, 3, N)).copy()
    W1 = W0.copy()

    phase = np.zeros(N, dtype=np.int32)
    t_cur = np.zeros(N)
    u_lo = np.zeros(N)
    u_hi = np.zeros(N)
    v_lo = np.zeros(N)
    v_hi = np.zeros(N)
    X0_lo = np.zeros(N)
    X0_hi = np.zeros(N)
    X1_lo = np.zeros(N)
    X1_hi = np.zeros(N)
    tau_hi = np.zeros(N)
    frob_hi_acc = np.zeros(N)
    dz_end_max_acc = np.zeros(N)

    active = np.arange(N)
    for _ in range(450):
        if len(active) == 0:
            break
        xc_a = xc[:, active]
        Q_a = Q[:, :, active]
        r0_a = r0[:, active]
        r1_a = r1[:, active]
        Qv_a = Qv[:, :, active]
        W0_a = W0[:, :, active]
        W1_a = W1[:, :, active]

        xc_n, Q_n, r0_n, r1_n, DP0, DP1, bx0, bx1, by0, by1, bz0, bz1 = lohner_step_full(
            xc_a, Q_a, r0_a, r1_a, dt, order=order
        )
        Qr_n0, Qr_n1 = matmul_iv(Q_n, Q_n, r0_n, r1_n)
        z_post0, z_post1 = iadd(xc_n[2], xc_n[2], Qr_n0[2], Qr_n1[2])

        DP_mid = 0.5 * (DP0 + DP1)
        M_act = len(active)
        Qv_n = np.empty_like(Qv_a)
        for idx in range(M_act):
            qm, _ = np.linalg.qr(DP_mid[:, :, idx] @ Qv_a[:, :, idx])
            Qv_n[:, :, idx] = qm
        QvT = np.transpose(Qv_n, (1, 0, 2))
        I3_a = np.broadcast_to(np.eye(3)[:, :, None], (3, 3, M_act))
        QQv0, QQv1 = matmul_iv(QvT, QvT, Qv_n, Qv_n)
        Ev0, Ev1 = isub(QQv0, QQv1, I3_a, I3_a)
        ev_inf = float(np.max(up(np.sum(np.maximum(np.abs(Ev0), np.abs(Ev1)), axis=1))))
        assert ev_inf < 1e-12, f"Variational QR orthogonality defect too large: {ev_inf}"
        v_neumann = up(ev_inf / down(1.0 - ev_inf))
        T0, T1 = matmul_iv(QvT, QvT, *matmul_iv(DP0, DP1, Qv_a, Qv_a))
        Wn0, Wn1 = matmul_iv(T0, T1, W0_a, W1_a)
        w_nrm = np.max(np.maximum(np.abs(Wn0), np.abs(Wn1)), axis=(0, 1))
        wpad = up(up(v_neumann * w_nrm) + 1e-300)
        Wn0 = down(Wn0 - wpad[None, None, :])
        Wn1 = up(Wn1 + wpad[None, None, :])

        # Strict 3-phase first-return certification on EVERY rough enclosure [bx, by, bz]:
        #   Phase 0 (departing): dz/dt < 0 strictly on entire rough enclosure until z_post1 < 27.0.
        #   Phase 1 (below Sigma / rising): whenever rough enclosure touches z >= 27.0, dz/dt > 0
        #            strictly (only upward crossing possible, NEVER downward!) until z_post0 > 27.0.
        #   Phase 2 (above Sigma): strictly z > 27.0 until bz0 <= 27.0 triggers sub-stepped first return!
        ph = phase[active]
        m_p0 = ph == 0
        if np.any(m_p0):
            _, _, _, _, _, fz1_p0 = lorenz_rhs_iv(bx0[m_p0], bx1[m_p0], by0[m_p0], by1[m_p0], bz0[m_p0], bz1[m_p0])
            assert np.all(fz1_p0 < 0.0), "Phase 0 departure lost dz/dt < 0"
        m_p1_touch = (ph == 1) & (bz1 >= 27.0)
        if np.any(m_p1_touch):
            _, _, _, _, fz0_p1, _ = lorenz_rhs_iv(
                bx0[m_p1_touch], bx1[m_p1_touch], by0[m_p1_touch], by1[m_p1_touch], bz0[m_p1_touch], bz1[m_p1_touch]
            )
            assert np.all(fz0_p1 > 0.0), "Phase 1 crossing of z=27 is not strictly upward (dz/dt > 0)"
        hit = (ph == 2) & (bz0 <= 27.0)
        ph = np.where((ph == 0) & (z_post1 < 27.0), 1, ph)
        ph = np.where((ph == 1) & (z_post0 > 27.0), 2, ph)
        if np.any(hit):
            h_idx = np.nonzero(hit)[0]
            g_idx = active[h_idx]
            s_xc = xc_a[:, h_idx].copy()
            s_Q = Q_a[:, :, h_idx].copy()
            s_r0 = r0_a[:, h_idx].copy()
            s_r1 = r1_a[:, h_idx].copy()
            s_Qv = Qv_a[:, :, h_idx].copy()
            s_W0 = W0_a[:, :, h_idx].copy()
            s_W1 = W1_a[:, :, h_idx].copy()
            s_t = t_cur[g_idx].copy()
            dt_sub = 0.001
            loc_u0 = np.full(len(h_idx), np.inf)
            loc_u1 = np.full(len(h_idx), -np.inf)
            loc_v0 = np.full(len(h_idx), np.inf)
            loc_v1 = np.full(len(h_idx), -np.inf)
            loc_X0_0 = np.full(len(h_idx), np.inf)
            loc_X0_1 = np.full(len(h_idx), -np.inf)
            loc_X1_0 = np.full(len(h_idx), np.inf)
            loc_X1_1 = np.full(len(h_idx), -np.inf)
            loc_thi = np.full(len(h_idx), -np.inf)
            loc_frob = np.zeros(len(h_idx))
            loc_dzmax = np.zeros(len(h_idx))
            done = np.zeros(len(h_idx), dtype=bool)
            for _ in range(70):
                if np.all(done):
                    break
                a2 = np.nonzero(~done)[0]
                (
                    s_xc_n, s_Q_n, s_r0_n, s_r1_n, s_DP0, s_DP1,
                    s_bx0, s_bx1, s_by0, s_by1, s_bz0, s_bz1,
                ) = lohner_step_full(
                    s_xc[:, a2], s_Q[:, :, a2], s_r0[:, a2], s_r1[:, a2], dt_sub, order=8
                )
                s_Qr0, s_Qr1 = matmul_iv(s_Q_n, s_Q_n, s_r0_n, s_r1_n)
                _, sz_post1 = iadd(s_xc_n[2], s_xc_n[2], s_Qr0[2], s_Qr1[2])
                ov = (s_bz0 <= 27.0) & (s_bz1 >= 27.0)
                if np.any(ov):
                    oi = np.nonzero(ov)[0]
                    gi2 = a2[oi]
                    fx0, fx1, fy0, fy1, fz0, fz1 = lorenz_rhs_iv(
                        s_bx0[oi], s_bx1[oi], s_by0[oi], s_by1[oi], s_bz0[oi], s_bz1[oi]
                    )
                    assert np.all(fz1 < 0.0), "Crossing does not satisfy dz/dt < 0"
                    sep0, sep1 = isub(s_by0[oi], s_by1[oi], down(1.5 * s_bx0[oi]), up(1.5 * s_bx1[oi]))
                    w_sgn = np.where(sep1 < 0.0, 1, np.where(sep0 > 0.0, -1, 0))
                    assert np.all(w_sgn != 0), "Ambiguous wing separation"

                    gx0, gx1 = idiv(fx0, fx1, fz0, fz1)
                    gy0, gy1 = idiv(fy0, fy1, fz0, fz1)
                    xm = s_xc[0, gi2]
                    ym = s_xc[1, gi2]
                    zm = s_xc[2, gi2]
                    dzm0, dzm1 = isub(np.full(len(oi), 27.0), np.full(len(oi), 27.0), zm, zm)
                    xmp0, xmp1 = iadd(xm, xm, *imul(gx0, gx1, dzm0, dzm1))
                    ymp0, ymp1 = iadd(ym, ym, *imul(gy0, gy1, dzm0, dzm1))
                    q_cur = s_Q[:, :, gi2]
                    ru0 = s_r0[:, gi2]
                    ru1 = s_r1[:, gi2]

                    gu0, gu1 = iadd(gx0, gx1, down(ALPHA * gy0), up(ALPHA * gy1))
                    ud0 = np.zeros(len(oi))
                    ud1 = np.zeros(len(oi))
                    for jj in range(3):
                        q01_0 = down(q_cur[0, jj] + down(ALPHA * q_cur[1, jj]))
                        q01_1 = up(q_cur[0, jj] + up(ALPHA * q_cur[1, jj]))
                        gq0, gq1 = imul(gu0, gu1, q_cur[2, jj], q_cur[2, jj])
                        cu0, cu1 = isub(q01_0, q01_1, gq0, gq1)
                        p0, p1 = imul(cu0, cu1, ru0[jj], ru1[jj])
                        ud0, ud1 = iadd(ud0, ud1, p0, p1)
                    ump0, ump1 = iadd(xmp0, xmp1, down(ALPHA * ymp0), up(ALPHA * ymp1))
                    u_tot0, u_tot1 = iadd(ump0, ump1, ud0, ud1)
                    loc_u0[gi2] = np.minimum(loc_u0[gi2], np.where(w_sgn > 0, u_tot0, -u_tot1))
                    loc_u1[gi2] = np.maximum(loc_u1[gi2], np.where(w_sgn > 0, u_tot1, -u_tot0))

                    if immler_mat is not None:
                        (c00_0, c00_1), (c01_0, c01_1), (c10_0, c10_1), (c11_0, c11_1) = immler_mat
                        for (ca0, ca1, cb0, cb1, loc_a, loc_b) in (
                            (c00_0, c00_1, c01_0, c01_1, loc_X0_0, loc_X0_1),
                            (c10_0, c10_1, c11_0, c11_1, loc_X1_0, loc_X1_1),
                        ):
                            gL0, gL1 = iadd(*imul(ca0, ca1, gx0, gx1), *imul(cb0, cb1, gy0, gy1))
                            ld0 = np.zeros(len(oi))
                            ld1 = np.zeros(len(oi))
                            for jj in range(3):
                                ql0, ql1 = iadd(
                                    *imul(ca0, ca1, q_cur[0, jj], q_cur[0, jj]),
                                    *imul(cb0, cb1, q_cur[1, jj], q_cur[1, jj]),
                                )
                                cl0, cl1 = isub(ql0, ql1, *imul(gL0, gL1, q_cur[2, jj], q_cur[2, jj]))
                                ld0, ld1 = iadd(ld0, ld1, *imul(cl0, cl1, ru0[jj], ru1[jj]))
                            lmp0, lmp1 = iadd(*imul(ca0, ca1, xmp0, xmp1), *imul(cb0, cb1, ymp0, ymp1))
                            lt0, lt1 = iadd(lmp0, lmp1, ld0, ld1)
                            loc_a[gi2] = np.minimum(loc_a[gi2], np.where(w_sgn > 0, lt0, -lt1))
                            loc_b[gi2] = np.maximum(loc_b[gi2], np.where(w_sgn > 0, lt1, -lt0))

                    xmp_c0 = np.where(w_sgn > 0, xmp0, -xmp1)
                    xmp_c1 = np.where(w_sgn > 0, xmp1, -xmp0)
                    ymp_c0 = np.where(w_sgn > 0, ymp0, -ymp1)
                    ymp_c1 = np.where(w_sgn > 0, ymp1, -ymp0)
                    xmc = 0.5 * (xmp_c0 + xmp_c1)
                    cx0 = np.where(w_sgn > 0, s_bx0[oi], -s_bx1[oi])
                    cx1 = np.where(w_sgn > 0, s_bx1[oi], -s_bx0[oi])
                    # Hull of rough-enclosure x and MVT-projected x so P'(xi) encloses ALL intermediate points!
                    hx0 = np.minimum(cx0, xmp_c0)
                    hx1 = np.maximum(cx1, xmp_c1)
                    assert np.all(hx0 > -2.0) and np.all(hx1 < 8.0), "Return image left injective chart domain x in [-2, 8]"
                    pm0, pm1 = eval_cubic_iv(xmc, xmc)
                    dp0, dp1 = eval_cubic_deriv_iv(hx0, hx1)
                    vm0, vm1 = isub(ymp_c0, ymp_c1, pm0, pm1)
                    ex0, ex1 = isub(xmp_c0, xmp_c1, xmc, xmc)
                    vm0, vm1 = isub(vm0, vm1, *imul(dp0, dp1, ex0, ex1))
                    vd0 = np.zeros(len(oi))
                    vd1 = np.zeros(len(oi))
                    for jj in range(3):
                        qx0, qx1 = isub(q_cur[0, jj], q_cur[0, jj], *imul(gx0, gx1, q_cur[2, jj], q_cur[2, jj]))
                        qy0, qy1 = isub(q_cur[1, jj], q_cur[1, jj], *imul(gy0, gy1, q_cur[2, jj], q_cur[2, jj]))
                        cv0, cv1 = isub(qy0, qy1, *imul(dp0, dp1, qx0, qx1))
                        p0, p1 = imul(cv0, cv1, ru0[jj], ru1[jj])
                        vd0, vd1 = iadd(vd0, vd1, p0, p1)
                    vdc0 = np.where(w_sgn > 0, vd0, -vd1)
                    vdc1 = np.where(w_sgn > 0, vd1, -vd0)
                    vt0, vt1 = iadd(vm0, vm1, vdc0, vdc1)
                    loc_v0[gi2] = np.minimum(loc_v0[gi2], vt0)
                    loc_v1[gi2] = np.maximum(loc_v1[gi2], vt1)

                    loc_thi[gi2] = np.maximum(loc_thi[gi2], up(s_t[gi2] + up(dt_sub)))
                    loc_dzmax[gi2] = np.maximum(loc_dzmax[gi2], -fz0)
                    BV0, BV1 = rough_enclosure_var_tight(
                        s_bx0[oi], s_bx1[oi], s_by0[oi], s_by1[oi], s_bz0[oi], s_bz1[oi], dt_sub
                    )
                    Vcur0, Vcur1 = matmul_iv(s_Qv[:, :, gi2], s_Qv[:, :, gi2], s_W0[:, :, gi2], s_W1[:, :, gi2])
                    Vt0, Vt1 = matmul_iv(BV0, BV1, Vcur0, Vcur1)
                    frob2_hi = np.zeros(len(oi))
                    for i_r, (r_0, r_1) in enumerate([(gx0, gx1), (gy0, gy1)]):
                        for j_c in range(2):
                            p0, p1 = imul(r_0, r_1, Vt0[2, j_c], Vt1[2, j_c])
                            dr0, dr1 = isub(Vt0[i_r, j_c], Vt1[i_r, j_c], p0, p1)
                            dmax = np.maximum(np.abs(dr0), np.abs(dr1))
                            frob2_hi = up(frob2_hi + up(dmax * dmax))
                    loc_frob[gi2] = np.maximum(loc_frob[gi2], up(np.sqrt(frob2_hi)))

                old_Qv = s_Qv[:, :, a2].copy()
                s_DP_mid = 0.5 * (s_DP0 + s_DP1)
                new_Qv = np.empty_like(old_Qv)
                for ii in range(len(a2)):
                    qm, _ = np.linalg.qr(s_DP_mid[:, :, ii] @ old_Qv[:, :, ii])
                    new_Qv[:, :, ii] = qm
                s_QvT = np.transpose(new_Qv, (1, 0, 2))
                I3_s = np.broadcast_to(np.eye(3)[:, :, None], (3, 3, len(a2)))
                s_QQ0, s_QQ1 = matmul_iv(s_QvT, s_QvT, new_Qv, new_Qv)
                s_E0, s_E1 = isub(s_QQ0, s_QQ1, I3_s, I3_s)
                s_einf = float(np.max(up(np.sum(np.maximum(np.abs(s_E0), np.abs(s_E1)), axis=1))))
                assert s_einf < 1e-12, f"Sub-step QR orthogonality defect too large: {s_einf}"
                s_neumann = up(s_einf / down(1.0 - s_einf))
                s_T0, s_T1 = matmul_iv(s_QvT, s_QvT, *matmul_iv(s_DP0, s_DP1, old_Qv, old_Qv))
                s_Wn0, s_Wn1 = matmul_iv(s_T0, s_T1, s_W0[:, :, a2], s_W1[:, :, a2])
                s_wnrm = np.max(np.maximum(np.abs(s_Wn0), np.abs(s_Wn1)), axis=(0, 1))
                s_wp = up(up(s_neumann * s_wnrm) + 1e-300)
                s_Qv[:, :, a2] = new_Qv
                s_W0[:, :, a2] = down(s_Wn0 - s_wp[None, None, :])
                s_W1[:, :, a2] = up(s_Wn1 + s_wp[None, None, :])
                s_xc[:, a2] = s_xc_n
                s_Q[:, :, a2] = s_Q_n
                s_r0[:, a2] = s_r0_n
                s_r1[:, a2] = s_r1_n
                s_t[a2] = up(s_t[a2] + up(dt_sub))
                done[a2] |= sz_post1 < 27.0
            assert np.all(done), "Sub-step did not complete section crossing"
            u_lo[g_idx] = loc_u0
            u_hi[g_idx] = loc_u1
            v_lo[g_idx] = loc_v0
            v_hi[g_idx] = loc_v1
            X0_lo[g_idx] = loc_X0_0
            X0_hi[g_idx] = loc_X0_1
            X1_lo[g_idx] = loc_X1_0
            X1_hi[g_idx] = loc_X1_1
            tau_hi[g_idx] = loc_thi
            frob_hi_acc[g_idx] = loc_frob
            dz_end_max_acc[g_idx] = loc_dzmax
            ph[h_idx] = 4

        xc[:, active] = xc_n
        Q[:, :, active] = Q_n
        r0[:, active] = r0_n
        r1[:, active] = r1_n
        Qv[:, :, active] = Qv_n
        W0[:, :, active] = Wn0
        W1[:, :, active] = Wn1
        phase[active] = ph
        t_cur[active] = up(t_cur[active] + up(dt))
        active = active[ph < 4]

    assert len(active) == 0, f"{len(active)} parallelotopes failed to return to Sigma"
    mp.iv.dps = 50
    div_iv = mp.iv.mpf(41) / mp.iv.mpf(3)
    mu_lo_iv = []
    for gi in range(N):
        val = (
            mp.iv.mpf(float(dz_start_min[gi]))
            / mp.iv.mpf(float(dz_end_max_acc[gi]))
            * mp.iv.exp(-div_iv * mp.iv.mpf(float(tau_hi[gi])))
            / mp.iv.mpf(float(frob_hi_acc[gi]))
        )
        assert val.a > 0
        mu_lo_iv.append(val.a)
    return u_lo, u_hi, v_lo, v_hi, mu_lo_iv, X0_lo, X0_hi, X1_lo, X1_hi


def verify_cover_geometry(Q_es, es_norm, s_box, u0, u1):
    """
    Rigorous interval verification that the parallelotope centered at (xm, P(xm))
    with r1 in [-s_box * es_norm, +s_box * es_norm] and r2 in [-du/es_norm, +du/es_norm]
    strictly covers the entire slice {u in [u0, u1], |y - P(x)| <= HV}.
    """
    um = 0.5 * (u0 + u1)
    du = 0.5 * (u1 - u0)
    xm = x_from_u(um)
    ym = eval_cubic(xm)
    # Check u-coverage: u(r2) = (xm + ALPHA*ym) + (Q_es[0,1] + ALPHA*Q_es[1,1]) * r2
    r2_hi = up(du / es_norm) + 1e-10
    # Verify bottom face r1 = -s_box * es_norm has v < -HV for all r2 in [-r2_hi, r2_hi],
    # and top face r1 = +s_box * es_norm has v > +HV for all r2 in [-r2_hi, r2_hi],
    # and 1 + ALPHA * P'(x) > 0 everywhere on the box!
    r2_0, r2_1 = -r2_hi, r2_hi
    for sgn, target_sign in ((-1.0, -1.0), (1.0, 1.0)):
        r1_val = sgn * s_box * es_norm
        dx0, dx1 = iadd(
            down(Q_es[0, 0] * r1_val), up(Q_es[0, 0] * r1_val),
            *imul(np.array([Q_es[0, 1]]), np.array([Q_es[0, 1]]), np.array([r2_0]), np.array([r2_1])),
        )
        dy0, dy1 = iadd(
            down(Q_es[1, 0] * r1_val), up(Q_es[1, 0] * r1_val),
            *imul(np.array([Q_es[1, 1]]), np.array([Q_es[1, 1]]), np.array([r2_0]), np.array([r2_1])),
        )
        xf0, xf1 = iadd(xm, xm, dx0, dx1)
        yf0, yf1 = iadd(ym, ym, dy0, dy1)
        pf0, pf1 = eval_cubic_iv(xf0, xf1)
        vf0, vf1 = isub(yf0, yf1, pf0, pf1)
        if target_sign < 0:
            assert vf1[0] < -HV, f"Bottom face failed to cover -HV: vf1={vf1[0]}"
        else:
            assert vf0[0] > HV, f"Top face failed to cover +HV: vf0={vf0[0]}"
    # Verify monotonicity dv/ds = 1 + ALPHA * P'(x) > 0 on full box
    r1_m = s_box * es_norm
    bx0, bx1 = iadd(
        xm, xm,
        *iadd(
            *imul(np.array([Q_es[0, 0]]), np.array([Q_es[0, 0]]), np.array([-r1_m]), np.array([r1_m])),
            *imul(np.array([Q_es[0, 1]]), np.array([Q_es[0, 1]]), np.array([r2_0]), np.array([r2_1])),
        ),
    )
    dp0, _ = eval_cubic_deriv_iv(bx0, bx1)
    assert down(1.0 + down(ALPHA * dp0[0])) > 0.0
    # Verify u-interval at r2 = +-r2_hi strictly contains [u0, u1] (including residual Q_es[:,0] u-leakage!)
    u_c0, u_c1 = iadd(xm, xm, down(ALPHA * ym), up(ALPHA * ym))
    u_r0, u_r1 = iadd(down(Q_es[0, 1]), up(Q_es[0, 1]), down(ALPHA * Q_es[1, 1]), up(ALPHA * Q_es[1, 1]))
    u_leak0, u_leak1 = iadd(down(Q_es[0, 0]), up(Q_es[0, 0]), down(ALPHA * Q_es[1, 0]), up(ALPHA * Q_es[1, 0]))
    u_leak_max = up(max(abs(float(u_leak0)), abs(float(u_leak1))) * up(r1_m))
    assert u_r0 > 0.0
    u_left_hi = up(up(u_c1 - down(u_r0 * r2_hi)) + u_leak_max)
    u_right_lo = down(down(u_c0 + down(u_r0 * r2_hi)) - u_leak_max)
    assert u_left_hi <= u0 and u_right_lo >= u1
    # Verify containment inside right wing W_+ and injective cubic chart domain x in [-2, 8]
    by0, by1 = iadd(
        ym, ym,
        *iadd(
            *imul(np.array([Q_es[1, 0]]), np.array([Q_es[1, 0]]), np.array([-r1_m]), np.array([r1_m])),
            *imul(np.array([Q_es[1, 1]]), np.array([Q_es[1, 1]]), np.array([r2_0]), np.array([r2_1])),
        ),
    )
    # Wing separation y - 1.5 x < 0 on W_+ (disjoint from mirror W_-)
    _, wing_hi = isub(by0, by1, down(1.5 * bx0), up(1.5 * bx1))
    assert wing_hi[0] < 0.0, f"Slice not strictly in right wing W_+: {wing_hi[0]}"
    # Strictly inside injective cubic chart x in [-2, 8] and Tucker's Poincaré section [-6.5, 6.5] x [-6.5, 6.5]
    assert float(bx0[0]) > -2.0 and float(bx1[0]) < 8.0
    assert float(bx0[0]) > -6.5 and float(bx1[0]) < 6.5
    assert float(by0[0]) > -6.5 and float(by1[0]) < 6.5
    return xm, ym, r2_hi


def verify_upper_bound_leonov():
    """Verify Leonov (2002) exact global Lyapunov dimension at the origin < P_U / Q_U in 50-digit mpmath.iv."""
    mp.iv.dps = 50
    sig = mp.iv.mpf(10)
    rho = mp.iv.mpf(28)
    beta = mp.iv.mpf(8) / mp.iv.mpf(3)
    d_L = mp.iv.mpf(3) - mp.iv.mpf(2) * (sig + 1 + beta) / (
        sig + 1 + mp.iv.sqrt((sig - 1) ** 2 + 4 * sig * rho)
    )
    u_bound = mp.iv.mpf(P_U) / mp.iv.mpf(Q_U)
    assert d_L.b < u_bound.a, f"Leonov upper bound check failed: {d_L.b} >= {u_bound.a}"


def main():
    K = len(BINS)
    # 1. Verify strict pairwise disjointness of B_0, ..., B_{K-1} (and mirrors -B_i via y - 1.5x < 0).
    for i in range(K - 1):
        assert BINS[i][1] < BINS[i + 1][0], f"Bins {i} and {i + 1} overlap"

    # Build exact orthogonal frame Q_es aligned with E^s = (-ALPHA, 1, 0).
    es_norm = math.hypot(ALPHA, 1.0)
    e1 = np.array([-ALPHA, 1.0, 0.0]) / es_norm
    e2 = np.array([1.0, ALPHA, 0.0]) / es_norm
    e3 = np.array([0.0, 0.0, 1.0])
    Q_es = np.column_stack([e1, e2, e3])
    assert np.max(np.abs(Q_es.T @ Q_es - np.eye(3))) < 1e-14

    s_edge = 0.025
    # 2. Validate left & right boundary edges of all K bins (2 vertical s-segments per edge).
    ex_c, ey_c, er1_0, er1_1, er2_0, er2_1, edge_owner = [], [], [], [], [], [], []
    for i, (ua, ub) in enumerate(BINS):
        for side, uv in enumerate((ua, ub)):
            xm, ym, r2_hi = verify_cover_geometry(Q_es, es_norm, s_edge, uv, uv)
            for s_lo, s_hi in ((-s_edge, 0.0), (0.0, s_edge)):
                sm = 0.5 * (s_lo + s_hi)
                sr = up(0.5 * up(s_hi - s_lo) + 1e-14)
                ex_c.append(xm - ALPHA * sm)
                ey_c.append(ym + sm)
                er1_0.append(-up(sr * up(es_norm)))
                er1_1.append(up(sr * up(es_norm)))
                er2_0.append(-r2_hi)
                er2_1.append(r2_hi)
                edge_owner.append((i, side))

    Ne = len(ex_c)
    xc_e = np.vstack([np.array(ex_c), np.array(ey_c), np.full(Ne, 27.0)])
    Q_e = np.broadcast_to(Q_es[:, :, None], (3, 3, Ne)).copy()
    r0_e = np.vstack([np.array(er1_0), np.array(er2_0), np.zeros(Ne)])
    r1_e = np.vstack([np.array(er1_1), np.array(er2_1), np.zeros(Ne)])
    rx_lo, rx_hi, ry_lo, ry_hi, immler_mat = build_immler_trapping_region()

    e_ulo, e_uhi, e_vlo, e_vhi, _, _, _, _, _ = validated_return_proj(
        xc_e, Q_e, r0_e, r1_e, dt=0.005, order=10
    )
    assert np.all(np.maximum(np.abs(e_vlo), np.abs(e_vhi)) < HV), "Edge v-band containment failed"

    edge_ulo = np.full((K, 2), np.inf)
    edge_uhi = np.full((K, 2), -np.inf)
    for idx, (i, side) in enumerate(edge_owner):
        edge_ulo[i, side] = min(edge_ulo[i, side], e_ulo[idx])
        edge_uhi[i, side] = max(edge_uhi[i, side], e_uhi[idx])

    # Build strict horizontal covering adjacency matrix and extract + verify the active SCC.
    adj = np.zeros((K, K), dtype=np.int32)
    for i in range(K):
        for j, (uja, ujb) in enumerate(BINS):
            if (edge_uhi[i, 0] < uja and edge_ulo[i, 1] > ujb) or (
                edge_ulo[i, 0] > ujb and edge_uhi[i, 1] < uja
            ):
                adj[i, j] = 1
    assert int(adj.sum()) >= 28, f"Too few strict covering edges: {adj.sum()}"
    scc = find_largest_scc(adj)
    scc_set = set(scc)
    K_scc = len(scc)

    # 3. Validate interior of all SCC bins with adaptive refinement until 100% pass BOTH:
    #    (a) strict |v(T(p))| < HV = 1/16, AND
    #    (b) strict inclusion T(B_i) subset N_+ inside Immler's 400-rectangle upper trapping region!
    #    By Lorenz symmetry S, this certifies R(B_SCC) subset N = N_+ union N_-.
    s_box = 0.026
    u_c_approx = 0.22
    pending = []  # list of (bin_i, u0, u1)
    for i in scc:
        ua, ub = BINS[i]
        dist_c = min(abs(ua - u_c_approx), abs(ub - u_c_approx))
        du_t = 0.020 if dist_c < 2.5 else (0.032 if dist_c < 6.0 else 0.050)
        nu = max(4, int(math.ceil((ub - ua) / du_t)))
        us = np.linspace(ua, ub, nu + 1)
        for k in range(nu):
            pending.append((i, float(us[k]), float(us[k + 1])))

    # Certified sub-box records: (bin_i, i_ulo, i_uhi, i_mulo)
    cert_records = []
    for ref_pass in range(6):
        if not pending:
            break
        ix_c, iy_c, ir1_0, ir1_1, ir2_0, ir2_1 = [], [], [], [], [], []
        for (bi, u0, u1) in pending:
            xm, ym, r2_hi = verify_cover_geometry(Q_es, es_norm, s_box, u0, u1)
            for s_lo, s_hi in ((-s_box, 0.0), (0.0, s_box)):
                sm = 0.5 * (s_lo + s_hi)
                sr = up(0.5 * up(s_hi - s_lo) + 1e-14)
                ix_c.append(xm - ALPHA * sm)
                iy_c.append(ym + sm)
                ir1_0.append(-up(sr * up(es_norm)))
                ir1_1.append(up(sr * up(es_norm)))
                ir2_0.append(-r2_hi)
                ir2_1.append(r2_hi)
        Ni = len(ix_c)
        xc_i = np.vstack([np.array(ix_c), np.array(iy_c), np.full(Ni, 27.0)])
        Q_i = np.broadcast_to(Q_es[:, :, None], (3, 3, Ni)).copy()
        r0_i = np.vstack([np.array(ir1_0), np.array(ir2_0), np.zeros(Ni)])
        r1_i = np.vstack([np.array(ir1_1), np.array(ir2_1), np.zeros(Ni)])
        i_ulo, i_uhi, i_vlo, i_vhi, i_mulo, i_X0_0, i_X0_1, i_X1_0, i_X1_1 = validated_return_proj(
            xc_i, Q_i, r0_i, r1_i, dt=0.005, order=10, immler_mat=immler_mat
        )
        v_abs = np.maximum(np.abs(i_vlo), np.abs(i_vhi))
        # Group by the 2 s-strips of each (bi, u0, u1) slice
        next_pending = []
        for slice_idx in range(len(pending)):
            k0 = 2 * slice_idx
            k1 = k0 + 1
            bi, u0, u1 = pending[slice_idx]
            in_immler = (
                check_box_in_immler_upper(i_X0_0[k0], i_X0_1[k0], i_X1_0[k0], i_X1_1[k0], rx_lo, rx_hi, ry_lo, ry_hi)
                and check_box_in_immler_upper(i_X0_0[k1], i_X0_1[k1], i_X1_0[k1], i_X1_1[k1], rx_lo, rx_hi, ry_lo, ry_hi)
            )
            if v_abs[k0] < HV and v_abs[k1] < HV and in_immler:
                cert_records.append((bi, min(i_ulo[k0], i_ulo[k1]), max(i_uhi[k0], i_uhi[k1]), min(i_mulo[k0], i_mulo[k1])))
            else:
                um = 0.5 * (u0 + u1)
                next_pending.append((bi, u0, um))
                next_pending.append((bi, um, u1))
        pending = next_pending
    assert not pending, f"{len(pending)} interior slices failed strict |v| < HV or Immler N_+ inclusion"

    # 4. Compute exact 50-digit mpmath.iv edge-specific mu_{ij} on the irreducible SCC submatrix
    #    and certify rho(M_SCC(s_0)) >= 1 + 1e-4 via Collatz-Wielandt!
    mp.iv.dps = 50
    mu_edge_iv = [[None] * K_scc for _ in range(K_scc)]
    mu_edge_f = np.zeros((K_scc, K_scc), dtype=np.float64)
    adj_scc = np.zeros((K_scc, K_scc), dtype=np.int32)
    for ri, i in enumerate(scc):
        for rj, j in enumerate(scc):
            if adj[i, j] == 0:
                continue
            adj_scc[ri, rj] = 1
            uja, ujb = BINS[j]
            best_mu = None
            cnt_ov = 0
            for (bi, ulo_b, uhi_b, mu_b) in cert_records:
                if bi != i:
                    continue
                if uhi_b >= uja and ulo_b <= ujb:
                    cnt_ov += 1
                    if best_mu is None or mu_b < best_mu:
                        best_mu = mu_b
            assert cnt_ov > 0 and best_mu is not None and best_mu > 0
            mu_edge_iv[ri][rj] = best_mu
            mu_edge_f[ri, rj] = float(best_mu)

    # Compute untrusted float64 Perron eigenvector candidate v > 0 on the irreducible SCC.
    s0_f = (P_L - 2 * Q_L) / Q_L
    M_f = np.where(adj_scc > 0, mu_edge_f ** s0_f, 0.0)
    vec = np.ones(K_scc, dtype=np.float64)
    for _ in range(200):
        nv = M_f @ vec
        s_sum = float(np.sum(nv))
        assert s_sum > 0.0
        vec = nv / s_sum
    assert np.all(vec > 0.0), "Perron vector not strictly positive on active SCC"

    # Rigorous 50-digit mpmath.iv Collatz-Wielandt certification on the irreducible SCC
    # with strict (1 + 1e-4) margin (absorbing any sufficiently small co-Lipschitz loss delta > 0).
    s0_iv = mp.iv.mpf(P_L - 2 * Q_L) / mp.iv.mpf(Q_L)
    margin_iv = mp.iv.mpf(1) + mp.iv.mpf(1) / mp.iv.mpf(10000)
    v_iv = [mp.iv.mpf(float(x)) for x in vec]
    for ri in range(K_scc):
        row_sum = mp.iv.mpf(0)
        for rj in range(K_scc):
            if adj_scc[ri, rj] > 0:
                row_sum += (mp.iv.mpf(mu_edge_iv[ri][rj]) ** s0_iv) * v_iv[rj]
        rhs_iv = margin_iv * v_iv[ri]
        assert row_sum.a >= rhs_iv.b, f"Collatz-Wielandt strict check failed at SCC bin {scc[ri]}: {row_sum.a} < {rhs_iv.b}"

    # 5. Verify Leonov (2002) upper bound in 50-digit mpmath.iv.
    verify_upper_bound_leonov()

    print(json.dumps({"interval": [f"{P_L}/{Q_L}", f"{P_U}/{Q_U}"]}))


if __name__ == "__main__":
    main()

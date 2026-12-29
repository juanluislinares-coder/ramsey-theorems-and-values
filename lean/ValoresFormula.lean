import General
open Finset
/-! # Exact values R(K_{2,n}, K_{2,n}) = 4n - 3 for n = 2^i (q + 1), 30 < n <= 400, from `main_exact` -/
namespace K2nRamsey
theorem formula_48 : Ramsey 48 48 189 :=
  main_exact 47 1 0 (by norm_num) (by norm_num) (by norm_num) 48 (by norm_num) 7 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_60 : Ramsey 60 60 237 :=
  main_exact 59 1 0 (by norm_num) (by norm_num) (by norm_num) 60 (by norm_num) 3 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_64 : Ramsey 64 64 253 :=
  main_exact 31 1 1 (by norm_num) (by norm_num) (by norm_num) 64 (by norm_num) 11 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_72 : Ramsey 72 72 285 :=
  main_exact 71 1 0 (by norm_num) (by norm_num) (by norm_num) 72 (by norm_num) 3 95 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_96 : Ramsey 96 96 381 :=
  main_exact 47 1 1 (by norm_num) (by norm_num) (by norm_num) 96 (by norm_num) 3 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_104 : Ramsey 104 104 413 :=
  main_exact 103 1 0 (by norm_num) (by norm_num) (by norm_num) 104 (by norm_num) 7 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_108 : Ramsey 108 108 429 :=
  main_exact 107 1 0 (by norm_num) (by norm_num) (by norm_num) 108 (by norm_num) 3 143 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_132 : Ramsey 132 132 525 :=
  main_exact 131 1 0 (by norm_num) (by norm_num) (by norm_num) 132 (by norm_num) 3 175 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_144 : Ramsey 144 144 573 :=
  main_exact 71 1 1 (by norm_num) (by norm_num) (by norm_num) 144 (by norm_num) 3 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_168 : Ramsey 168 168 669 :=
  main_exact 167 1 0 (by norm_num) (by norm_num) (by norm_num) 168 (by norm_num) 3 223 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_180 : Ramsey 180 180 717 :=
  main_exact 179 1 0 (by norm_num) (by norm_num) (by norm_num) 180 (by norm_num) 3 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_216 : Ramsey 216 216 861 :=
  main_exact 107 1 1 (by norm_num) (by norm_num) (by norm_num) 216 (by norm_num) 3 287 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_224 : Ramsey 224 224 893 :=
  main_exact 223 1 0 (by norm_num) (by norm_num) (by norm_num) 224 (by norm_num) 19 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_240 : Ramsey 240 240 957 :=
  main_exact 239 1 0 (by norm_num) (by norm_num) (by norm_num) 240 (by norm_num) 3 319 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_244 : Ramsey 244 244 973 :=
  main_exact 3 5 0 (by norm_num) (by norm_num) (by norm_num) 244 (by norm_num) 7 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_252 : Ramsey 252 252 1005 :=
  main_exact 251 1 0 (by norm_num) (by norm_num) (by norm_num) 252 (by norm_num) 3 335 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_272 : Ramsey 272 272 1085 :=
  main_exact 271 1 0 (by norm_num) (by norm_num) (by norm_num) 272 (by norm_num) 7 155 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_284 : Ramsey 284 284 1133 :=
  main_exact 283 1 0 (by norm_num) (by norm_num) (by norm_num) 284 (by norm_num) 11 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_288 : Ramsey 288 288 1149 :=
  main_exact 71 1 2 (by norm_num) (by norm_num) (by norm_num) 288 (by norm_num) 3 383 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_312 : Ramsey 312 312 1245 :=
  main_exact 311 1 0 (by norm_num) (by norm_num) (by norm_num) 312 (by norm_num) 3 415 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_328 : Ramsey 328 328 1309 :=
  main_exact 163 1 1 (by norm_num) (by norm_num) (by norm_num) 328 (by norm_num) 7 187 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_348 : Ramsey 348 348 1389 :=
  main_exact 347 1 0 (by norm_num) (by norm_num) (by norm_num) 348 (by norm_num) 3 463 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_360 : Ramsey 360 360 1437 :=
  main_exact 359 1 0 (by norm_num) (by norm_num) (by norm_num) 360 (by norm_num) 3 479 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem formula_384 : Ramsey 384 384 1533 :=
  main_exact 383 1 0 (by norm_num) (by norm_num) (by norm_num) 384 (by norm_num) 3 511 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms formula_48
#print axioms formula_60
#print axioms formula_64
#print axioms formula_72
#print axioms formula_96
#print axioms formula_104
#print axioms formula_108
#print axioms formula_132
#print axioms formula_144
#print axioms formula_168
#print axioms formula_180
#print axioms formula_216
#print axioms formula_224
#print axioms formula_240
#print axioms formula_244
#print axioms formula_252
#print axioms formula_272
#print axioms formula_284
#print axioms formula_288
#print axioms formula_312
#print axioms formula_328
#print axioms formula_348
#print axioms formula_360
#print axioms formula_384
end K2nRamsey

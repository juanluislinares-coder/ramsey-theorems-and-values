import RecetaF
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Finset BigOperators
/-! # Values of recipe F over cyclic groups -/
namespace K2nRamsey
instance {m : ℕ} [NeZero m] (A B P Q : ZMod m → ℤ) : Decidable (Good A B P Q) := by unfold Good; infer_instance
theorem good_5 : Good (G := ZMod 5) (tr 0x12 0xc) (tr 0x0 0x0) (tr 0x1 0x0) (tr 0x1 0x1e) := by decide +kernel
theorem ramsey_K2_6_eq_21 : Ramsey 6 6 21 :=
  good_5.exact 5 3 7 (ZMod.card _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_6_eq_21
theorem good_7 : Good (G := ZMod 7) (tr 0x42 0x24) (tr 0x1 0x4) (tr 0x19 0x0) (tr 0x4a 0x30) := by decide +kernel
theorem ramsey_K2_8_ge_29 : ¬ Forces 8 8 (Fin 28) := good_7.lower 7 (ZMod.card _)
#print axioms ramsey_K2_8_ge_29
theorem good_9 : Good (G := ZMod 9) (tr 0x102 0x84) (tr 0x3 0x24) (tr 0x31 0x48) (tr 0x8 0x1d0) := by decide +kernel
theorem ramsey_K2_10_ge_37 : ¬ Forces 10 10 (Fin 36) := good_9.lower 9 (ZMod.card _)
#print axioms ramsey_K2_10_ge_37
theorem good_11 : Good (G := ZMod 11) (tr 0x402 0x204) (tr 0x7 0x98) (tr 0xf1 0x108) (tr 0x260 0x500) := by decide +kernel
theorem ramsey_K2_12_ge_45 : ¬ Forces 12 12 (Fin 44) := good_11.lower 11 (ZMod.card _)
#print axioms ramsey_K2_12_ge_45
theorem good_13 : Good (G := ZMod 13) (tr 0x161a 0x9e4) (tr 0x0 0x0) (tr 0x1 0x0) (tr 0x20b 0x1df4) := by decide +kernel
theorem ramsey_K2_14_ge_53 : ¬ Forces 14 14 (Fin 52) := good_13.lower 13 (ZMod.card _)
#print axioms ramsey_K2_14_ge_53
theorem good_15 : Good (G := ZMod 15) (tr 0x240 0x420) (tr 0x3101 0xa24) (tr 0x581b 0x2184) (tr 0x45a 0x4080) := by decide +kernel
theorem ramsey_K2_16_ge_61 : ¬ Forces 16 16 (Fin 60) := good_15.lower 15 (ZMod.card _)
#print axioms ramsey_K2_16_ge_61
theorem good_17 : Good (G := ZMod 17) (tr 0x4848 0x8304) (tr 0x434 0x11840) (tr 0x481 0x13032) (tr 0x2181 0xc20a) := by decide +kernel
theorem ramsey_K2_18_eq_69 : Ramsey 18 18 69 :=
  good_17.exact 17 3 23 (ZMod.card _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_18_eq_69
theorem good_19 : Good (G := ZMod 19) (tr 0x20f04 0x4a052) (tr 0x8801 0x2500) (tr 0x1081 0x14028) (tr 0x4127a 0x34084) := by decide +kernel
theorem ramsey_K2_20_eq_77 : Ramsey 20 20 77 :=
  good_19.exact 19 7 11 (ZMod.card _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_20_eq_77
theorem good_21 : Good (G := ZMod 21) (tr 0x70038 0x89244) (tr 0x50041 0xa500) (tr 0x104c83 0x2100) (tr 0x810bc 0x124a02) := by decide +kernel
theorem ramsey_K2_22_ge_85 : ¬ Forces 22 22 (Fin 84) := good_21.lower 21 (ZMod.card _)
#print axioms ramsey_K2_22_ge_85
theorem good_23 : Good (G := ZMod 23) (tr 0x104208 0x28140) (tr 0x50e600 0x5111a) (tr 0x240025 0x493c92) (tr 0x80005 0x2208e0) := by decide +kernel
theorem ramsey_K2_24_eq_93 : Ramsey 24 24 93 :=
  good_23.exact 23 3 31 (ZMod.card _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_24_eq_93
theorem good_25 : Good (G := ZMod 25) (tr 0x40b408 0x1110222) (tr 0x650220 0x10c841) (tr 0x84840 0xa60195) (tr 0x800590 0x10a300e) := by decide +kernel
theorem ramsey_K2_26_ge_101 : ¬ Forces 26 26 (Fin 100) := good_25.lower 25 (ZMod.card _)
#print axioms ramsey_K2_26_ge_101
theorem good_27 : Good (G := ZMod 27) (tr 0x1409028 0x146280) (tr 0x2510150 0x826206) (tr 0x8a0510 0x6210847) (tr 0x52088a1 0xc1408) := by decide +kernel
theorem ramsey_K2_28_ge_109 : ¬ Forces 28 28 (Fin 108) := good_27.lower 27 (ZMod.card _)
#print axioms ramsey_K2_28_ge_109
theorem good_29 : Good (G := ZMod 29) (tr 0x110c0c22 0xb12340) (tr 0x120004c2 0x816804) (tr 0xa000014 0x442d089) (tr 0xd188101 0x661238) := by decide +kernel
theorem ramsey_K2_30_ge_117 : ¬ Forces 30 30 (Fin 116) := good_29.lower 29 (ZMod.card _)
#print axioms ramsey_K2_30_ge_117
theorem good_31 : Good (G := ZMod 31) (tr 0x20a24504 0x40db020) (tr 0x462025 0x43800052) (tr 0x18000019 0x43500ac2) (tr 0x1038cb00 0x2c011488) := by decide +kernel
theorem ramsey_K2_32_ge_125 : ¬ Forces 32 32 (Fin 124) := good_31.lower 31 (ZMod.card _)
#print axioms ramsey_K2_32_ge_125
theorem good_33 : Good (G := ZMod 33) (tr 0x13000320 0x586800) (tr 0x34504611 0x48862168) (tr 0x28830450 0x1c424908f) (tr 0x2291802 0x181008084) := by decide +kernel
theorem ramsey_K2_34_eq_133 : Ramsey 34 34 133 :=
  good_33.exact 33 7 19 (ZMod.card _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_34_eq_133
theorem good_35 : Good (G := ZMod 35) (tr 0x4401f8022 0x32120484c) (tr 0x441020414 0x10a502008) (tr 0x16c03680 0x88000111) (tr 0x2908508e0 0x2428d303) := by decide +kernel
theorem ramsey_K2_36_eq_141 : Ramsey 36 36 141 :=
  good_35.exact 35 3 47 (ZMod.card _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_36_eq_141
theorem good_37 : Good (G := ZMod 37) (tr 0x800528004 0x12211200) (tr 0x117348406 0xe0886178) (tr 0x7410c20b9 0x10ac804d42) (tr 0x600000081 0x1808431a00) := by decide +kernel
theorem ramsey_K2_38_ge_149 : ¬ Forces 38 38 (Fin 148) := good_37.lower 37 (ZMod.card _)
#print axioms ramsey_K2_38_ge_149
theorem good_49 : Good (G := ZMod 49) (tr 0x530403008328 0x10408d02c4082) (tr 0x805200123c44 0x15104c10c0102) (tr 0x807120123805 0x28820cc10450) (tr 0x2a800c010029 0x42932e0c290) := by decide +kernel
theorem ramsey_K2_50_ge_197 : ¬ Forces 50 50 (Fin 196) := good_49.lower 49 (ZMod.card _)
#print axioms ramsey_K2_50_ge_197
theorem good_61 : Good (G := ZMod 61) (tr 0x8c00900002400c4 0x10160800041a020) (tr 0x480010400140286 0xa101144084010) (tr 0x226847213885911 0x1418120dec12060a) (tr 0x1a508e000a201049 0x12560eab1c3ad20) := by decide +kernel
theorem ramsey_K2_62_ge_245 : ¬ Forces 62 62 (Fin 244) := good_61.lower 61 (ZMod.card _)
#print axioms ramsey_K2_62_ge_245
theorem good_65 : Good (G := ZMod 65) (tr 0x9080214a1004240 0x8240500300280904) (tr 0x680010934044204 0x14023208000029038) (tr 0x164a381285207149a 0x10142cc00cd0a021) (tr 0xb90c803643112583 0x505e4088e80840) := by decide +kernel
theorem ramsey_K2_66_ge_261 : ¬ Forces 66 66 (Fin 260) := good_65.lower 65 (ZMod.card _)
#print axioms ramsey_K2_66_ge_261
end K2nRamsey

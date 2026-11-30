import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Four distinct positive cubes for primes through 10000

`FourCubePrimeCases.bounded` proves the finite part of OEIS A384132 for every prime
`1000 < p ≤ 10000` with `p % 3 = 1`. Such a prime is `1` modulo `6`. The tables cover
all 1500 integers in that residue class in the interval. Each entry gives either a
proper factor or four increasing positive bases whose cubes sum to `p ^ 3`.

Source: https://oeis.org/A384132
-/

namespace FourCubePrimeCases

inductive Certificate where
  | factor (d : ℕ)
  | cubes (x y z w : ℕ)

def represented (p : ℕ) : Prop := ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧
  x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = p ^ 3

def valid (p : ℕ) : Certificate → Bool
  | .factor d => decide (1 < d ∧ d < p ∧ p % d = 0)
  | .cubes x y z w => decide (0 < x ∧ x < y ∧ y < z ∧ z < w ∧
      x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = p ^ 3)

theorem valid_sound {p : ℕ} (hp : p.Prime) {c : Certificate} (hc : valid p c = true) :
    represented p := by
  cases c with
  | factor d =>
    obtain ⟨hlo, hhi, hdiv⟩ := of_decide_eq_true hc
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv)
    omega
  | cubes x y z w => exact ⟨x, y, z, w, of_decide_eq_true hc⟩

def checkBlock (start : ℕ) : List Certificate → Bool
  | [] => true
  | c :: cs => valid start c && checkBlock (start + 6) cs

theorem block_sound {cs : List Certificate} {start i : ℕ} (h : checkBlock start cs = true)
    (hi : i < cs.length) (hp : (start + 6 * i).Prime) : represented (start + 6 * i) := by
  induction cs generalizing start i with
  | nil => simp at hi
  | cons c cs ih =>
    change (valid start c && checkBlock (start + 6) cs) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    cases i with
    | zero => simpa using valid_sound (p := start) (by simpa using hp) hc
    | succ i =>
      have heq : start + 6 * (i + 1) = (start + 6) + 6 * i := by omega
      rw [heq] at hp ⊢
      exact ih hrest (by simpa using hi) hp

def Covers (lo hi : ℕ) : Prop :=
  ∀ p, lo ≤ p → p < hi → p % 6 = 1 → p.Prime → represented p

private theorem from_block {start : ℕ} {cs : List Certificate} (ha : start % 6 = 1)
    (hlen : cs.length = 25) (hc : checkBlock start cs = true) : Covers start (start + 150) := by
  intro p hlo hhi hmod hp
  let i := (p - start) / 6
  have hform : p = start + 6 * i := by dsimp [i]; omega
  have hi : i < cs.length := by rw [hlen]; dsimp [i]; omega
  rw [hform] at hp ⊢
  exact block_sound hc hi hp

private theorem append {a b c : ℕ} (h₁ : Covers a b) (h₂ : Covers b c) : Covers a c := by
  intro p hlo hhi hmod hp
  by_cases h : p < b
  · exact h₁ p hlo h hmod hp
  · exact h₂ p (by omega) hhi hmod hp

private def data0 : List Certificate := [.factor 17, .cubes 28 57 276 1002, .factor 5,
    .cubes 157 177 231 1014, .factor 13, .cubes 57 135 385 1014,
    .cubes 8 139 217 1035, .factor 5, .cubes 99 184 364 1034,
    .factor 7, .cubes 52 179 243 1057, .cubes 104 117 196 1066,
    .factor 5, .factor 23, .cubes 127 288 322 1070,
    .cubes 72 112 285 1086, .factor 7, .factor 5,
    .factor 11, .cubes 70 184 269 1110, .cubes 28 117 181 1121,
    .cubes 198 222 249 1120, .factor 5, .factor 7,
    .factor 31]

private theorem checked0 : Covers 1003 1153 :=
  from_block (cs := data0) (by decide) (by decide) (by decide +kernel)

private def data1 : List Certificate := [.cubes 49 148 290 1146, .factor 19, .factor 5,
    .cubes 147 177 271 1164, .factor 11, .factor 7,
    .factor 29, .factor 5, .cubes 18 91 199 1199,
    .factor 17, .cubes 184 189 208 1208, .factor 23,
    .factor 5, .cubes 91 202 209 1227, .cubes 96 156 301 1230,
    .factor 11, .cubes 40 76 161 1248, .factor 5,
    .factor 13, .factor 7, .factor 19,
    .cubes 31 39 308 1273, .factor 5, .cubes 112 207 213 1287,
    .cubes 87 163 172 1295]

private theorem checked1 : Covers 1153 1303 :=
  from_block (cs := data1) (by decide) (by decide) (by decide +kernel)

private def data2 : List Certificate := [.cubes 81 247 292 1295, .factor 7, .factor 5,
    .cubes 28 105 292 1316, .cubes 150 193 219 1323, .factor 31,
    .factor 13, .factor 5, .factor 7,
    .factor 23, .factor 29, .factor 37,
    .factor 5, .cubes 30 301 309 1371, .factor 19,
    .factor 7, .cubes 5 222 289 1393, .factor 5,
    .factor 17, .factor 13, .cubes 7 71 330 1417,
    .cubes 60 259 351 1419, .factor 5, .factor 11,
    .cubes 185 318 331 1435]

private theorem checked2 : Covers 1303 1453 :=
  from_block (cs := data2) (by decide) (by decide) (by decide +kernel)

private def data3 : List Certificate := [.cubes 152 310 406 1437, .cubes 112 114 307 1454, .factor 5,
    .cubes 151 316 420 1454, .factor 7, .cubes 75 238 356 1474,
    .cubes 94 118 161 1488, .factor 5, .factor 19,
    .factor 11, .factor 17, .factor 7,
    .factor 5, .cubes 3 150 154 1530, .factor 29,
    .cubes 223 303 433 1526, .cubes 53 112 178 1548, .factor 5,
    .factor 7, .cubes 37 231 339 1560, .factor 11,
    .cubes 34 92 490 1563, .factor 5, .factor 37,
    .cubes 4 10 197 1596]

private theorem checked3 : Covers 1453 1603 :=
  from_block (cs := data3) (by decide) (by decide) (by decide +kernel)

private def data4 : List Certificate := [.factor 7, .cubes 128 217 222 1606, .factor 5,
    .cubes 138 282 357 1612, .cubes 91 158 370 1620, .factor 23,
    .factor 11, .factor 5, .factor 13,
    .cubes 124 204 313 1652, .cubes 63 196 436 1652, .cubes 12 133 340 1664,
    .factor 5, .factor 41, .factor 7,
    .cubes 131 183 259 1690, .cubes 21 286 305 1693, .factor 5,
    .factor 29, .factor 17, .cubes 67 152 172 1722,
    .factor 7, .factor 5, .cubes 253 262 308 1734,
    .cubes 111 196 211 1745]

private theorem checked4 : Covers 1603 1753 :=
  from_block (cs := data4) (by decide) (by decide) (by decide +kernel)

private def data5 : List Certificate := [.cubes 133 405 471 1734, .cubes 37 113 378 1753, .factor 5,
    .factor 7, .cubes 30 222 481 1764, .cubes 49 185 429 1774,
    .cubes 79 139 252 1787, .factor 5, .cubes 46 286 378 1793,
    .factor 13, .factor 7, .factor 17,
    .factor 5, .cubes 13 183 324 1827, .factor 11,
    .factor 19, .factor 43, .factor 5,
    .cubes 13 28 218 1860, .cubes 51 350 370 1858, .cubes 165 273 411 1864,
    .cubes 100 279 538 1862, .factor 5, .factor 31,
    .factor 7]

private theorem checked5 : Covers 1753 1903 :=
  from_block (cs := data5) (by decide) (by decide) (by decide +kernel)

private def data6 : List Certificate := [.factor 11, .factor 23, .factor 5,
    .factor 17, .factor 41, .cubes 58 310 390 1925,
    .factor 7, .factor 5, .cubes 118 164 175 1950,
    .factor 19, .factor 13, .factor 11,
    .factor 5, .factor 7, .cubes 220 223 597 1967,
    .cubes 166 348 364 1985, .cubes 7 354 398 1990, .factor 5,
    .cubes 191 322 607 1989, .cubes 140 352 481 2004, .factor 7,
    .cubes 214 244 420 2021, .factor 5, .factor 13,
    .factor 23]

private theorem checked6 : Covers 1903 2053 :=
  from_block (cs := data6) (by decide) (by decide) (by decide +kernel)

private def data7 : List Certificate := [.cubes 22 98 333 2050, .factor 29, .factor 5,
    .factor 19, .factor 31, .cubes 157 189 305 2080,
    .cubes 69 109 335 2086, .factor 5, .factor 11,
    .factor 7, .cubes 47 247 402 2107, .factor 13,
    .factor 5, .cubes 40 99 406 2126, .cubes 19 301 345 2132,
    .cubes 153 357 361 2136, .factor 7, .factor 5,
    .cubes 49 196 273 2159, .factor 11, .factor 41,
    .cubes 91 105 231 2178, .factor 5, .factor 7,
    .factor 13]

private theorem checked7 : Covers 2053 2203 :=
  from_block (cs := data7) (by decide) (by decide) (by decide +kernel)

private def data8 : List Certificate := [.cubes 219 336 376 2196, .factor 47, .factor 5,
    .cubes 135 187 274 2219, .factor 17, .factor 7,
    .cubes 111 151 440 2233, .factor 5, .cubes 78 147 226 2250,
    .factor 37, .factor 31, .cubes 3 135 235 2268,
    .factor 5, .cubes 91 191 199 2280, .cubes 182 229 517 2277,
    .cubes 46 55 315 2291, .factor 11, .factor 5,
    .cubes 293 364 597 2293, .factor 7, .factor 23,
    .factor 17, .factor 5, .cubes 270 273 633 2323,
    .cubes 259 300 414 2340]

private theorem checked8 : Covers 2203 2353 :=
  from_block (cs := data8) (by decide) (by decide) (by decide +kernel)

private def data9 : List Certificate := [.factor 13, .factor 7, .factor 5,
    .cubes 243 323 469 2362, .cubes 2 490 513 2362, .cubes 201 286 413 2377,
    .cubes 1 216 289 2387, .factor 5, .factor 7,
    .factor 29, .factor 19, .factor 41,
    .factor 5, .factor 11, .cubes 17 169 235 2436,
    .factor 7, .factor 31, .factor 5,
    .factor 23, .cubes 118 202 203 2466, .cubes 54 438 592 2457,
    .factor 37, .factor 5, .factor 47,
    .factor 11]

private theorem checked9 : Covers 2353 2503 :=
  from_block (cs := data9) (by decide) (by decide) (by decide +kernel)

private def data10 : List Certificate := [.cubes 7 118 506 2496, .factor 13, .factor 5,
    .cubes 30 271 455 2515, .factor 7, .factor 17,
    .cubes 43 287 481 2532, .factor 5, .cubes 55 364 366 2546,
    .cubes 64 267 271 2555, .factor 11, .factor 7,
    .factor 5, .factor 29, .factor 13,
    .cubes 61 234 301 2591, .factor 23, .factor 5,
    .factor 7, .cubes 294 334 466 2609, .factor 43,
    .factor 11, .factor 5, .factor 19,
    .cubes 207 244 662 2632]

private theorem checked10 : Covers 2503 2653 :=
  from_block (cs := data10) (by decide) (by decide) (by decide +kernel)

private def data11 : List Certificate := [.factor 7, .cubes 269 292 343 2655, .factor 5,
    .cubes 212 249 469 2665, .cubes 304 445 461 2667, .cubes 4 59 532 2676,
    .cubes 120 175 331 2687, .factor 5, .factor 37,
    .cubes 202 305 679 2691, .cubes 173 226 415 2709, .cubes 145 223 546 2711,
    .factor 5, .cubes 102 426 427 2724, .factor 7,
    .factor 13, .cubes 159 392 415 2743, .factor 5,
    .factor 11, .cubes 166 252 519 2760, .factor 47,
    .factor 7, .factor 5, .cubes 3 364 517 2783,
    .cubes 35 55 547 2790]

private theorem checked11 : Covers 2653 2803 :=
  from_block (cs := data11) (by decide) (by decide) (by decide +kernel)

private def data12 : List Certificate := [.cubes 160 329 379 2799, .factor 53, .factor 5,
    .factor 7, .factor 11, .cubes 117 268 301 2831,
    .factor 17, .factor 5, .cubes 79 298 413 2847,
    .cubes 67 135 279 2856, .factor 7, .factor 19,
    .factor 5, .factor 43, .cubes 96 196 255 2886,
    .factor 11, .factor 13, .factor 5,
    .factor 41, .cubes 63 118 911 2887, .factor 37,
    .factor 29, .factor 5, .factor 17,
    .factor 7]

private theorem checked12 : Covers 2803 2953 :=
  from_block (cs := data12) (by decide) (by decide) (by decide +kernel)

private def data13 : List Certificate := [.cubes 24 126 289 2952, .factor 11, .factor 5,
    .cubes 54 135 469 2967, .factor 13, .factor 19,
    .factor 7, .factor 5, .cubes 94 180 273 3000,
    .factor 31, .factor 23, .cubes 208 357 547 3011,
    .factor 5, .factor 7, .cubes 42 314 373 3034,
    .factor 17, .cubes 95 325 424 3045, .factor 5,
    .cubes 127 293 553 3054, .cubes 44 499 742 3048, .factor 7,
    .cubes 181 212 537 3073, .factor 5, .factor 11,
    .factor 19]

private theorem checked13 : Covers 2953 3103 :=
  from_block (cs := data13) (by decide) (by decide) (by decide +kernel)

private def data14 : List Certificate := [.factor 29, .cubes 159 193 261 3108, .factor 5,
    .cubes 38 423 463 3115, .factor 53, .factor 13,
    .factor 43, .factor 5, .factor 23,
    .factor 7, .cubes 399 495 778 3141, .cubes 333 377 448 3163,
    .factor 5, .cubes 139 204 663 3171, .cubes 27 204 280 3186,
    .factor 31, .factor 7, .factor 5,
    .factor 13, .cubes 51 385 605 3208, .factor 11,
    .cubes 36 462 493 3222, .factor 5, .factor 7,
    .factor 17]

private theorem checked14 : Covers 3103 3253 :=
  from_block (cs := data14) (by decide) (by decide) (by decide +kernel)

private def data15 : List Certificate := [.cubes 200 301 537 3247, .cubes 159 333 442 3255, .factor 5,
    .cubes 127 382 413 3267, .factor 29, .factor 7,
    .factor 11, .factor 5, .cubes 57 402 403 3297,
    .cubes 147 208 656 3298, .cubes 232 553 564 3302, .cubes 259 348 417 3315,
    .factor 5, .cubes 35 363 373 3328, .factor 47,
    .cubes 435 724 777 3315, .factor 17, .factor 5,
    .cubes 152 184 289 3360, .factor 7, .cubes 378 416 565 3364,
    .factor 31, .factor 5, .cubes 82 364 794 3375,
    .factor 43]

private theorem checked15 : Covers 3253 3403 :=
  from_block (cs := data15) (by decide) (by decide) (by decide +kernel)

private def data16 : List Certificate := [.factor 41, .factor 7, .factor 5,
    .factor 11, .factor 23, .cubes 181 537 539 3424,
    .factor 19, .factor 5, .factor 7,
    .cubes 84 145 470 3454, .cubes 87 163 406 3461, .cubes 170 469 600 3460,
    .factor 5, .factor 59, .factor 11,
    .factor 7, .cubes 298 299 679 3489, .factor 5,
    .cubes 27 295 364 3509, .cubes 325 432 602 3508, .factor 13,
    .cubes 354 377 772 3514, .factor 5, .cubes 178 469 536 3534,
    .cubes 26 76 483 3544]

private theorem checked16 : Covers 3403 3553 :=
  from_block (cs := data16) (by decide) (by decide) (by decide +kernel)

private def data17 : List Certificate := [.factor 11, .cubes 111 283 708 3549, .factor 5,
    .cubes 111 511 736 3557, .factor 7, .cubes 127 430 609 3575,
    .factor 37, .factor 5, .factor 13,
    .cubes 63 402 592 3600, .cubes 64 221 304 3612, .factor 7,
    .factor 5, .cubes 61 245 724 3621, .cubes 205 238 260 3636,
    .cubes 18 230 475 3640, .factor 41, .factor 5,
    .factor 7, .factor 19, .cubes 494 553 822 3652,
    .factor 13, .factor 5, .cubes 32 214 483 3688,
    .cubes 133 159 540 3693]

private theorem checked17 : Covers 3553 3703 :=
  from_block (cs := data17) (by decide) (by decide) (by decide +kernel)

private def data18 : List Certificate := [.factor 7, .cubes 193 462 607 3701, .factor 5,
    .factor 61, .cubes 7 62 346 3726, .cubes 176 277 462 3730,
    .cubes 35 444 547 3733, .factor 5, .factor 11,
    .factor 13, .factor 53, .cubes 164 196 313 3768,
    .factor 5, .factor 19, .factor 7,
    .cubes 17 42 637 3787, .factor 29, .factor 5,
    .factor 37, .factor 11, .cubes 4 265 539 3819,
    .factor 7, .factor 5, .factor 23,
    .cubes 21 40 891 3831]

private theorem checked18 : Covers 3703 3853 :=
  from_block (cs := data18) (by decide) (by decide) (by decide +kernel)

private def data19 : List Certificate := [.cubes 84 361 507 3849, .factor 17, .factor 5,
    .factor 7, .cubes 182 325 456 3874, .factor 11,
    .cubes 162 208 497 3886, .factor 5, .factor 47,
    .cubes 309 343 407 3904, .factor 7, .cubes 352 465 509 3913,
    .factor 5, .cubes 154 435 526 3926, .factor 31,
    .cubes 271 385 666 3935, .factor 11, .factor 5,
    .factor 17, .cubes 84 127 451 3965, .factor 29,
    .factor 23, .factor 5, .factor 13,
    .factor 7]

private theorem checked19 : Covers 3853 4003 :=
  from_block (cs := data19) (by decide) (by decide) (by decide +kernel)

private def data20 : List Certificate := [.cubes 123 234 322 4002, .factor 19, .factor 5,
    .cubes 117 358 1050 3996, .cubes 72 358 731 4018, .factor 37,
    .factor 7, .factor 5, .cubes 27 652 889 4031,
    .cubes 336 361 398 4054, .factor 17, .factor 13,
    .factor 5, .factor 7, .factor 61,
    .cubes 40 125 364 4092, .cubes 307 337 512 4095, .factor 5,
    .cubes 150 463 532 4106, .factor 23, .factor 7,
    .cubes 259 318 537 4125, .factor 5, .factor 41,
    .factor 11]

private theorem checked20 : Covers 4003 4153 :=
  from_block (cs := data20) (by decide) (by decide) (by decide +kernel)

private def data21 : List Certificate := [.cubes 309 527 661 4144, .cubes 87 190 354 4158, .factor 5,
    .factor 43, .cubes 17 160 364 4176, .factor 47,
    .factor 59, .factor 5, .cubes 185 298 912 4186,
    .factor 7, .factor 11, .cubes 117 573 700 4209,
    .factor 5, .cubes 112 399 458 4228, .factor 19,
    .cubes 198 339 553 4239, .factor 7, .factor 5,
    .cubes 130 259 447 4259, .factor 17, .cubes 390 455 559 4267,
    .factor 11, .factor 5, .factor 7,
    .cubes 38 249 532 4294]

private theorem checked21 : Covers 4153 4303 :=
  from_block (cs := data21) (by decide) (by decide) (by decide +kernel)

private def data22 : List Certificate := [.factor 13, .factor 31, .factor 5,
    .factor 29, .cubes 484 486 604 4319, .factor 7,
    .cubes 97 434 523 4335, .factor 5, .factor 19,
    .cubes 194 333 502 4354, .cubes 388 504 646 4355, .factor 17,
    .factor 5, .factor 13, .factor 41,
    .factor 23, .factor 53, .factor 5,
    .factor 11, .factor 7, .cubes 129 265 1029 4404,
    .factor 43, .factor 5, .cubes 222 457 574 4436,
    .cubes 340 354 455 4444]

private theorem checked22 : Covers 4303 4453 :=
  from_block (cs := data22) (by decide) (by decide) (by decide +kernel)

private def data23 : List Certificate := [.factor 61, .factor 7, .factor 5,
    .factor 17, .factor 11, .cubes 418 497 549 4477,
    .factor 67, .factor 5, .factor 7,
    .cubes 100 227 364 4506, .cubes 52 457 594 4508, .cubes 39 189 379 4518,
    .factor 5, .factor 23, .factor 13,
    .factor 7, .cubes 173 312 532 4546, .factor 5,
    .cubes 465 484 778 4550, .cubes 300 578 1084 4543, .factor 17,
    .factor 19, .factor 5, .cubes 399 468 738 4582,
    .cubes 445 474 496 4592]

private theorem checked23 : Covers 4453 4603 :=
  from_block (cs := data23) (by decide) (by decide) (by decide +kernel)

private def data24 : List Certificate := [.cubes 16 392 507 4600, .factor 11, .factor 5,
    .cubes 13 270 354 4620, .factor 7, .factor 41,
    .cubes 286 303 427 4637, .factor 5, .cubes 364 491 999 4633,
    .cubes 318 319 403 4655, .cubes 23 186 574 4660, .factor 7,
    .factor 5, .factor 31, .factor 43,
    .factor 13, .factor 37, .factor 5,
    .factor 7, .factor 53, .cubes 189 304 615 4719,
    .cubes 145 494 1156 4704, .factor 5, .factor 11,
    .factor 47]

private theorem checked24 : Covers 4603 4753 :=
  from_block (cs := data24) (by decide) (by decide) (by decide +kernel)

private def data25 : List Certificate := [.factor 7, .cubes 143 256 364 4758, .factor 5,
    .factor 13, .factor 17, .cubes 457 574 737 4773,
    .cubes 46 277 362 4788, .factor 5, .cubes 325 595 801 4790,
    .factor 11, .cubes 22 350 549 4810, .factor 61,
    .factor 5, .cubes 82 316 903 4820, .factor 7,
    .factor 29, .factor 13, .factor 5,
    .cubes 245 556 676 4854, .factor 31, .factor 11,
    .factor 7, .factor 5, .factor 67,
    .factor 59]

private theorem checked25 : Covers 4753 4903 :=
  from_block (cs := data25) (by decide) (by decide) (by decide +kernel)

private def data26 : List Certificate := [.cubes 223 624 630 4896, .cubes 77 424 754 4902, .factor 5,
    .factor 7, .factor 13, .cubes 58 700 845 4920,
    .factor 11, .factor 5, .cubes 340 443 847 4941,
    .cubes 113 469 696 4951, .factor 7, .cubes 54 217 596 4966,
    .factor 5, .factor 17, .cubes 133 447 655 4982,
    .cubes 19 324 487 4991, .cubes 44 171 763 4993, .factor 5,
    .cubes 87 397 679 5006, .factor 29, .cubes 163 273 587 5020,
    .factor 47, .factor 5, .factor 71,
    .factor 7]

private theorem checked26 : Covers 4903 5053 :=
  from_block (cs := data26) (by decide) (by decide) (by decide +kernel)

private def data27 : List Certificate := [.factor 31, .cubes 217 396 433 5057, .factor 5,
    .factor 11, .cubes 307 407 763 5070, .factor 13,
    .factor 7, .factor 5, .cubes 408 521 637 5095,
    .cubes 653 784 1035 5083, .cubes 327 390 883 5103, .cubes 7 554 724 5112,
    .factor 5, .factor 7, .factor 11,
    .factor 37, .factor 19, .factor 5,
    .factor 13, .cubes 74 441 733 5161, .factor 7,
    .cubes 51 280 853 5171, .factor 5, .factor 29,
    .cubes 173 195 613 5194]

private theorem checked27 : Covers 5053 5203 :=
  from_block (cs := data27) (by decide) (by decide) (by decide +kernel)

private def data28 : List Certificate := [.factor 11, .cubes 325 449 763 5202, .factor 5,
    .factor 23, .cubes 231 313 339 5226, .cubes 4 333 663 5229,
    .factor 13, .factor 5, .factor 59,
    .factor 7, .factor 19, .factor 11,
    .factor 5, .cubes 201 322 348 5280, .factor 17,
    .factor 67, .factor 7, .factor 5,
    .factor 47, .factor 13, .cubes 294 571 726 5316,
    .factor 73, .factor 5, .factor 7,
    .cubes 364 454 816 5339]

private theorem checked28 : Covers 5203 5353 :=
  from_block (cs := data28) (by decide) (by decide) (by decide +kernel)

private def data29 : List Certificate := [.factor 53, .factor 23, .factor 5,
    .factor 41, .factor 19, .factor 7,
    .factor 17, .factor 5, .factor 11,
    .cubes 178 287 388 5406, .cubes 151 241 413 5412, .cubes 548 693 823 5407,
    .factor 5, .cubes 145 175 431 5430, .cubes 13 840 902 5422,
    .cubes 259 524 772 5436, .cubes 144 416 577 5446, .factor 5,
    .factor 43, .factor 7, .factor 13,
    .cubes 413 561 664 5473, .factor 5, .factor 17,
    .factor 23]

private theorem checked29 : Covers 5353 5503 :=
  from_block (cs := data29) (by decide) (by decide) (by decide +kernel)

private def data30 : List Certificate := [.cubes 208 218 415 5502, .factor 7, .factor 5,
    .cubes 259 517 785 5514, .cubes 326 504 871 5518, .factor 11,
    .factor 29, .factor 5, .factor 7,
    .cubes 13 334 1052 5544, .cubes 49 195 647 5560, .cubes 549 553 1075 5552,
    .factor 5, .cubes 99 307 399 5580, .factor 37,
    .factor 7, .factor 11, .factor 5,
    .factor 31, .factor 41, .cubes 279 352 742 5618,
    .factor 13, .factor 5, .cubes 70 120 873 5634,
    .cubes 103 336 384 5646]

private theorem checked30 : Covers 5503 5653 :=
  from_block (cs := data30) (by decide) (by decide) (by decide +kernel)

private def data31 : List Certificate := [.cubes 21 624 852 5644, .cubes 214 483 1314 5634, .factor 5,
    .factor 53, .factor 7, .cubes 51 560 1084 5668,
    .cubes 209 379 1032 5677, .factor 5, .cubes 435 451 679 5696,
    .factor 13, .factor 29, .factor 7,
    .factor 5, .factor 11, .cubes 315 370 487 5735,
    .cubes 67 530 943 5733, .cubes 247 252 913 5741, .factor 5,
    .factor 7, .factor 73, .factor 23,
    .cubes 100 315 408 5778, .factor 5, .cubes 274 399 748 5786,
    .factor 11]

private theorem checked31 : Covers 5653 5803 :=
  from_block (cs := data31) (by decide) (by decide) (by decide +kernel)

private def data32 : List Certificate := [.factor 7, .factor 37, .factor 5,
    .cubes 780 813 933 5803, .cubes 144 332 643 5824, .factor 19,
    .cubes 192 511 645 5835, .factor 5, .cubes 315 376 754 5846,
    .cubes 284 553 808 5850, .factor 11, .cubes 234 565 1106 5854,
    .factor 5, .cubes 319 494 1029 5869, .factor 7,
    .factor 71, .factor 17, .factor 5,
    .factor 23, .factor 61, .cubes 204 454 904 5915,
    .factor 7, .factor 5, .factor 13,
    .factor 19]

private theorem checked32 : Covers 5803 5953 :=
  from_block (cs := data32) (by decide) (by decide) (by decide +kernel)

private def data33 : List Certificate := [.cubes 321 328 336 5952, .factor 59, .factor 5,
    .factor 7, .factor 43, .factor 31,
    .factor 53, .factor 5, .factor 17,
    .cubes 283 763 897 5996, .factor 7, .factor 13,
    .factor 5, .factor 37, .cubes 223 355 546 6035,
    .cubes 555 562 860 6034, .factor 23, .factor 5,
    .factor 11, .cubes 3 506 952 6058, .cubes 279 421 702 6069,
    .cubes 13 109 1034 6069, .factor 5, .cubes 210 322 946 6083,
    .factor 7]

private theorem checked33 : Covers 5953 6103 :=
  from_block (cs := data33) (by decide) (by decide) (by decide +kernel)

private def data34 : List Certificate := [.factor 17, .factor 41, .factor 5,
    .cubes 178 766 1001 6108, .factor 11, .cubes 634 670 702 6125,
    .factor 7, .factor 5, .cubes 81 679 783 6144,
    .factor 47, .cubes 310 544 1203 6146, .factor 31,
    .factor 5, .factor 7, .factor 23,
    .factor 11, .cubes 312 567 979 6189, .factor 5,
    .cubes 172 320 427 6210, .cubes 43 147 483 6216, .factor 7,
    .cubes 141 360 406 6228, .factor 5, .factor 79,
    .cubes 175 250 458 6246]

private theorem checked34 : Covers 6103 6253 :=
  from_block (cs := data34) (by decide) (by decide) (by decide +kernel)

private def data35 : List Certificate := [.factor 13, .factor 11, .factor 5,
    .cubes 7 206 478 6270, .cubes 481 523 602 6273, .factor 61,
    .factor 19, .factor 5, .cubes 533 886 978 6286,
    .factor 7, .factor 59, .factor 71,
    .factor 5, .factor 13, .cubes 429 567 604 6333,
    .cubes 28 298 455 6342, .factor 7, .factor 5,
    .cubes 495 651 934 6351, .cubes 126 632 943 6358, .cubes 57 171 784 6369,
    .cubes 359 568 637 6375, .factor 5, .factor 7,
    .cubes 133 140 490 6396]

private theorem checked35 : Covers 6253 6403 :=
  from_block (cs := data35) (by decide) (by decide) (by decide +kernel)

private def data36 : List Certificate := [.factor 19, .factor 13, .factor 5,
    .cubes 324 428 637 6418, .cubes 702 772 1267 6404, .factor 7,
    .factor 47, .factor 5, .cubes 35 282 706 6448,
    .factor 11, .factor 23, .cubes 144 376 982 6461,
    .factor 5, .cubes 1 237 483 6480, .factor 13,
    .factor 43, .factor 67, .factor 5,
    .factor 17, .factor 7, .factor 11,
    .cubes 55 245 717 6526, .factor 5, .factor 31,
    .cubes 214 464 651 6544]

private theorem checked36 : Covers 6403 6553 :=
  from_block (cs := data36) (by decide) (by decide) (by decide +kernel)

private def data37 : List Certificate := [.cubes 454 760 792 6545, .factor 7, .factor 5,
    .cubes 24 163 966 6564, .cubes 170 193 490 6576, .factor 29,
    .factor 11, .factor 5, .factor 7,
    .cubes 152 399 688 6604, .factor 17, .cubes 463 896 1155 6601,
    .factor 5, .factor 19, .cubes 284 724 805 6630,
    .factor 7, .factor 61, .factor 5,
    .cubes 4 237 728 6658, .factor 59, .cubes 553 702 1068 6660,
    .cubes 91 570 851 6673, .factor 5, .cubes 147 179 733 6688,
    .factor 37]

private theorem checked37 : Covers 6553 6703 :=
  from_block (cs := data37) (by decide) (by decide) (by decide +kernel)

private def data38 : List Certificate := [.cubes 256 366 847 6698, .cubes 189 751 801 6702, .factor 5,
    .factor 11, .factor 7, .cubes 350 637 801 6727,
    .factor 23, .factor 5, .factor 43,
    .factor 29, .cubes 273 319 1478 6739, .factor 7,
    .factor 5, .cubes 468 917 1060 6766, .factor 11,
    .cubes 473 490 691 6789, .factor 13, .factor 5,
    .factor 7, .factor 17, .cubes 97 105 652 6821,
    .cubes 43 561 726 6825, .factor 5, .cubes 357 361 363 6840,
    .factor 41]

private theorem checked38 : Covers 6703 6853 :=
  from_block (cs := data38) (by decide) (by decide) (by decide +kernel)

private def data39 : List Certificate := [.factor 7, .factor 19, .factor 5,
    .cubes 346 543 924 6864, .factor 13, .cubes 78 139 655 6881,
    .factor 83, .factor 5, .factor 67,
    .cubes 39 433 859 6902, .factor 31, .factor 11,
    .factor 5, .factor 29, .factor 7,
    .factor 53, .cubes 384 469 650 6946, .factor 5,
    .cubes 467 657 973 6952, .cubes 144 406 423 6966, .factor 19,
    .factor 7, .factor 5, .cubes 747 1033 1120 6971,
    .cubes 405 497 631 6994]

private theorem checked39 : Covers 6853 7003 :=
  from_block (cs := data39) (by decide) (by decide) (by decide +kernel)

private def data40 : List Certificate := [.factor 47, .factor 43, .factor 5,
    .factor 7, .cubes 232 390 1036 7019, .factor 13,
    .cubes 513 819 867 7030, .factor 5, .factor 11,
    .cubes 231 343 459 7056, .factor 7, .cubes 486 604 952 7061,
    .factor 5, .factor 73, .factor 19,
    .factor 41, .factor 31, .factor 5,
    .factor 13, .factor 11, .factor 17,
    .cubes 105 859 1181 7114, .factor 5, .factor 37,
    .factor 7]

private theorem checked40 : Covers 7003 7153 :=
  from_block (cs := data40) (by decide) (by decide) (by decide +kernel)

private def data41 : List Certificate := [.factor 23, .cubes 182 283 963 7153, .factor 5,
    .factor 71, .cubes 345 427 701 7174, .factor 11,
    .factor 7, .factor 5, .factor 19,
    .cubes 412 417 553 7205, .cubes 221 594 628 7210, .cubes 262 819 1338 7200,
    .factor 5, .factor 7, .cubes 430 637 1382 7218,
    .cubes 213 259 507 7242, .factor 11, .factor 5,
    .factor 53, .factor 13, .factor 7,
    .factor 29, .factor 5, .factor 23,
    .cubes 268 357 831 7293]

private theorem checked41 : Covers 7153 7303 :=
  from_block (cs := data41) (by decide) (by decide) (by decide +kernel)

private def data42 : List Certificate := [.factor 67, .cubes 19 51 543 7308, .factor 5,
    .cubes 35 763 804 7315, .factor 17, .cubes 196 613 962 7326,
    .factor 41, .factor 5, .cubes 215 226 520 7350,
    .factor 7, .factor 37, .cubes 545 559 1281 7354,
    .factor 5, .factor 11, .factor 83,
    .cubes 342 345 436 7392, .factor 7, .factor 5,
    .cubes 124 1139 1180 7392, .cubes 272 441 730 7414, .factor 13,
    .factor 17, .factor 5, .factor 7,
    .factor 11]

private theorem checked42 : Covers 7303 7453 :=
  from_block (cs := data42) (by decide) (by decide) (by decide +kernel)

private def data43 : List Certificate := [.factor 29, .cubes 331 344 448 7458, .factor 5,
    .factor 31, .cubes 741 795 1533 7450, .factor 7,
    .cubes 49 194 1146 7480, .factor 5, .factor 13,
    .cubes 48 819 990 7498, .factor 11, .factor 73,
    .factor 5, .factor 17, .cubes 268 497 1116 7528,
    .factor 19, .cubes 244 506 717 7546, .factor 5,
    .cubes 147 563 946 7555, .factor 7, .cubes 53 916 1218 7558,
    .factor 11, .factor 5, .cubes 44 679 964 7584,
    .factor 71]

private theorem checked43 : Covers 7453 7603 :=
  from_block (cs := data43) (by decide) (by decide) (by decide +kernel)

private def data44 : List Certificate := [.cubes 147 263 793 7600, .factor 7, .factor 5,
    .cubes 159 724 1729 7589, .factor 29, .factor 17,
    .cubes 301 417 1361 7624, .factor 5, .factor 7,
    .factor 13, .factor 79, .cubes 273 894 1009 7659,
    .factor 5, .cubes 140 520 729 7678, .cubes 457 714 845 7681,
    .factor 7, .cubes 166 658 843 7694, .factor 5,
    .factor 11, .cubes 304 612 653 7714, .cubes 78 987 1108 7710,
    .factor 59, .factor 5, .cubes 741 1120 1250 7720,
    .factor 61]

private theorem checked44 : Covers 7603 7753 :=
  from_block (cs := data44) (by decide) (by decide) (by decide +kernel)

private def data45 : List Certificate := [.cubes 504 706 921 7746, .cubes 42 180 559 7758, .factor 5,
    .factor 19, .factor 7, .factor 43,
    .cubes 245 829 883 7782, .factor 5, .factor 29,
    .factor 37, .factor 13, .factor 7,
    .factor 5, .factor 41, .factor 17,
    .factor 11, .factor 47, .factor 5,
    .factor 7, .cubes 211 334 518 7866, .cubes 383 469 1045 7866,
    .cubes 1 35 571 7878, .factor 5, .factor 13,
    .factor 53]

private theorem checked45 : Covers 7753 7903 :=
  from_block (cs := data45) (by decide) (by decide) (by decide +kernel)

private def data46 : List Certificate := [.factor 7, .factor 11, .factor 5,
    .factor 89, .cubes 559 569 591 7924, .cubes 232 758 1077 7924,
    .factor 17, .factor 5, .cubes 49 873 1013 7942,
    .factor 73, .cubes 7 339 1089 7956, .factor 13,
    .factor 5, .factor 23, .factor 7,
    .cubes 64 567 1105 7985, .factor 19, .factor 5,
    .cubes 46 76 987 8006, .cubes 180 441 466 8016, .factor 71,
    .factor 7, .factor 5, .factor 11,
    .factor 13]

private theorem checked46 : Covers 7903 8053 :=
  from_block (cs := data46) (by decide) (by decide) (by decide +kernel)

private def data47 : List Certificate := [.cubes 189 195 565 8052, .cubes 500 760 1059 8050, .factor 5,
    .factor 7, .factor 41, .factor 59,
    .cubes 287 871 883 8082, .factor 5, .cubes 106 573 589 8099,
    .factor 11, .factor 7, .factor 23,
    .factor 5, .factor 47, .factor 79,
    .factor 17, .factor 29, .factor 5,
    .cubes 143 495 1024 8155, .cubes 426 559 1400 8152, .factor 11,
    .cubes 115 150 842 8176, .factor 5, .cubes 22 23 586 8190,
    .factor 7]

private theorem checked47 : Covers 8053 8203 :=
  from_block (cs := data47) (by decide) (by decide) (by decide +kernel)

private def data48 : List Certificate := [.factor 13, .cubes 399 837 1053 8200, .factor 5,
    .cubes 76 162 845 8218, .factor 19, .cubes 798 1068 1150 8217,
    .factor 7, .factor 5, .factor 37,
    .factor 23, .cubes 639 811 861 8256, .cubes 79 728 757 8265,
    .factor 5, .factor 7, .cubes 682 847 897 8279,
    .cubes 168 220 845 8290, .factor 43, .factor 5,
    .cubes 44 682 1407 8296, .cubes 325 399 1297 8306, .factor 7,
    .cubes 488 715 915 8323, .factor 5, .factor 19,
    .factor 17]

private theorem checked48 : Covers 8203 8353 :=
  from_block (cs := data48) (by decide) (by decide) (by decide +kernel)

private def data49 : List Certificate := [.cubes 201 648 1170 8344, .factor 13, .factor 5,
    .factor 11, .cubes 145 364 542 8376, .factor 83,
    .cubes 252 894 1053 8380, .factor 5, .factor 31,
    .factor 7, .factor 47, .cubes 387 798 1104 8410,
    .factor 5, .cubes 678 693 1141 8421, .factor 11,
    .cubes 175 897 994 8435, .factor 7, .factor 5,
    .cubes 399 705 1149 8452, .cubes 84 304 851 8464, .factor 37,
    .factor 61, .factor 5, .factor 7,
    .factor 29]

private theorem checked49 : Covers 8353 8503 :=
  from_block (cs := data49) (by decide) (by decide) (by decide +kernel)

private def data50 : List Certificate := [.factor 11, .factor 67, .factor 5,
    .cubes 361 390 994 8516, .cubes 616 1236 1423 8504, .factor 7,
    .cubes 91 423 712 8537, .factor 5, .factor 17,
    .factor 43, .cubes 18 476 1651 8542, .factor 11,
    .factor 5, .cubes 153 502 1061 8575, .factor 31,
    .factor 13, .cubes 94 111 872 8596, .factor 5,
    .factor 79, .factor 7, .cubes 146 469 1285 8613,
    .cubes 61 336 570 8628, .factor 5, .cubes 602 874 1041 8632,
    .cubes 22 315 1385 8635]

private theorem checked50 : Covers 8503 8653 :=
  from_block (cs := data50) (by decide) (by decide) (by decide +kernel)

private def data51 : List Certificate := [.factor 17, .factor 7, .factor 5,
    .factor 13, .cubes 405 725 1534 8659, .factor 19,
    .cubes 382 702 1476 8673, .factor 5, .factor 7,
    .cubes 346 699 910 8702, .cubes 147 523 1131 8706, .cubes 560 583 1188 8710,
    .factor 5, .cubes 376 403 1008 8726, .cubes 128 214 601 8736,
    .factor 7, .factor 13, .factor 5,
    .cubes 81 462 508 8760, .factor 11, .factor 31,
    .cubes 420 715 1056 8772, .factor 5, .factor 59,
    .factor 19]

private theorem checked51 : Covers 8653 8803 :=
  from_block (cs := data51) (by decide) (by decide) (by decide +kernel)

private def data52 : List Certificate := [.cubes 280 540 803 8800, .factor 23, .factor 5,
    .cubes 689 793 931 8814, .factor 7, .factor 11,
    .cubes 351 418 1018 8834, .factor 5, .factor 53,
    .factor 17, .cubes 117 277 597 8862, .factor 7,
    .factor 5, .factor 83, .cubes 94 847 1016 8880,
    .cubes 364 828 829 8888, .factor 11, .factor 5,
    .factor 7, .factor 37, .cubes 105 684 859 8919,
    .cubes 770 841 1032 8920, .factor 5, .cubes 737 865 1035 8932,
    .factor 23]

private theorem checked52 : Covers 8803 8953 :=
  from_block (cs := data52) (by decide) (by decide) (by decide +kernel)

private def data53 : List Certificate := [.factor 7, .factor 17, .factor 5,
    .cubes 329 1033 1084 8961, .factor 47, .factor 13,
    .factor 89, .factor 5, .cubes 30 202 1246 8993,
    .cubes 432 448 1015 9002, .cubes 382 621 879 9009, .factor 29,
    .factor 5, .factor 11, .factor 7,
    .cubes 832 1005 1225 9029, .cubes 49 600 915 9045, .factor 5,
    .factor 13, .cubes 14 540 835 9064, .factor 43,
    .factor 7, .factor 5, .cubes 203 664 762 9088,
    .factor 11]

private theorem checked53 : Covers 8953 9103 :=
  from_block (cs := data53) (by decide) (by decide) (by decide +kernel)

private def data54 : List Certificate := [.cubes 240 265 987 9099, .cubes 147 489 505 9108, .factor 5,
    .factor 7, .cubes 463 514 1148 9120, .cubes 10 210 1258 9125,
    .factor 13, .factor 5, .cubes 364 368 535 9150,
    .cubes 43 59 631 9156, .factor 7, .factor 53,
    .factor 5, .cubes 48 910 1005 9174, .cubes 184 763 1326 9176,
    .factor 29, .cubes 144 199 624 9198, .factor 5,
    .factor 61, .factor 13, .factor 23,
    .factor 11, .factor 5, .cubes 112 858 865 9236,
    .factor 7]

private theorem checked54 : Covers 9103 9253 :=
  from_block (cs := data54) (by decide) (by decide) (by decide +kernel)

private def data55 : List Certificate := [.factor 19, .factor 47, .factor 5,
    .factor 73, .cubes 357 484 1042 9272, .cubes 266 961 1299 9271,
    .factor 7, .factor 5, .factor 71,
    .factor 41, .factor 67, .cubes 251 343 589 9318,
    .factor 5, .factor 7, .cubes 28 713 750 9334,
    .cubes 534 567 1144 9336, .cubes 343 451 732 9347, .factor 5,
    .factor 11, .factor 17, .factor 7,
    .factor 83, .factor 5, .cubes 403 694 1197 9383,
    .cubes 7 831 1327 9386]

private theorem checked55 : Covers 9253 9403 :=
  from_block (cs := data55) (by decide) (by decide) (by decide +kernel)

private def data56 : List Certificate := [.cubes 91 103 641 9402, .factor 97, .factor 5,
    .cubes 6 198 637 9420, .factor 11, .cubes 693 795 1161 9424,
    .cubes 153 249 1384 9429, .factor 5, .factor 13,
    .factor 7, .cubes 573 703 931 9458, .factor 17,
    .factor 5, .factor 19, .factor 53,
    .factor 11, .factor 7, .factor 5,
    .cubes 874 893 1435 9495, .factor 31, .factor 89,
    .factor 13, .factor 5, .factor 7,
    .cubes 52 378 603 9546]

private theorem checked56 : Covers 9403 9553 :=
  from_block (cs := data56) (by decide) (by decide) (by decide +kernel)

private def data57 : List Certificate := [.factor 41, .factor 11, .factor 5,
    .factor 17, .factor 61, .factor 7,
    .factor 43, .factor 5, .cubes 22 896 1209 9592,
    .factor 13, .cubes 286 357 1096 9608, .cubes 495 501 952 9615,
    .factor 5, .cubes 621 693 1245 9622, .factor 23,
    .cubes 155 364 610 9642, .cubes 112 297 1181 9643, .factor 5,
    .cubes 133 568 1724 9642, .factor 7, .factor 17,
    .cubes 791 936 1660 9658, .factor 5, .factor 11,
    .cubes 84 806 1753 9676]

private theorem checked57 : Covers 9553 9703 :=
  from_block (cs := data57) (by decide) (by decide) (by decide +kernel)

private def data58 : List Certificate := [.factor 31, .factor 7, .factor 5,
    .cubes 147 559 730 9719, .factor 71, .cubes 88 264 941 9730,
    .cubes 296 673 931 9735, .factor 5, .factor 7,
    .factor 11, .factor 13, .cubes 687 895 987 9762,
    .factor 5, .cubes 74 304 637 9780, .cubes 538 750 1198 9779,
    .factor 7, .factor 41, .factor 5,
    .cubes 483 696 1290 9802, .cubes 150 1018 1078 9809, .factor 11,
    .cubes 210 757 1716 9810, .factor 5, .factor 13,
    .factor 43]

private theorem checked58 : Covers 9703 9853 :=
  from_block (cs := data58) (by decide) (by decide) (by decide +kernel)

private def data59 : List Certificate := [.factor 59, .cubes 203 586 1608 9844, .factor 5,
    .cubes 181 406 1031 9867, .factor 7, .cubes 14 510 907 9880,
    .factor 11, .factor 5, .cubes 7 396 1963 9875,
    .cubes 75 709 1632 9891, .factor 23, .factor 7,
    .factor 5, .cubes 148 514 1547 9918, .factor 19,
    .factor 61, .cubes 259 403 1119 9944, .factor 5,
    .factor 7, .cubes 70 960 1144 9959, .cubes 234 1045 1343 9961,
    .factor 17, .factor 5, .factor 97,
    .factor 13]

private theorem checked59 : Covers 9853 10003 :=
  from_block (cs := data59) (by decide) (by decide) (by decide +kernel)

private theorem all_blocks : Covers 1003 10003 :=
  (append (append (append (append (append (append checked0 checked1) (append checked2 checked3)) (append (append checked4 checked5) (append checked6 checked7))) (append (append (append checked8 checked9) (append checked10 checked11)) (append (append checked12 checked13) (append checked14 checked15)))) (append (append (append (append checked16 checked17) (append checked18 checked19)) (append (append checked20 checked21) (append checked22 checked23))) (append (append (append checked24 checked25) (append checked26 checked27)) (append (append checked28 checked29) (append checked30 checked31))))) (append (append (append (append (append checked32 checked33) (append checked34 checked35)) (append (append checked36 checked37) (append checked38 checked39))) (append (append (append checked40 checked41) (append checked42 checked43)) (append (append checked44 checked45) (append checked46 checked47)))) (append (append (append (append checked48 checked49) (append checked50 checked51)) (append (append checked52 checked53) (append checked54 checked55))) (append (append checked56 checked57) (append checked58 checked59)))))

theorem bounded {p : ℕ} (hp : p.Prime) (hl : 1000 < p) (hu : p ≤ 10000)
    (hmod : p % 3 = 1) : represented p := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact all_blocks p (by omega) (by omega) (by omega) hp

end FourCubePrimeCases

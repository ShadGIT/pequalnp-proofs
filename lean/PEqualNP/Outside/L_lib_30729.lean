import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_30729
private def ER : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], [56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69], [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83], [84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97], [98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111], [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125], [126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139], [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153], [154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167], [168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181], [182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195], [196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209]]
private def TS : List (List Nat) := [[0], [98], [14], [1], [99], [15], [2], [100], [16], [3], [17], [4], [102], [18], [5], [19], [6], [20, 196], [7], [21], [8], [22], [9], [23], [10], [24], [11], [25], [12], [26], [27], [197], [126, 198], [28, 198], [103, 198], [13, 182, 198], [13, 140, 198], [13, 42, 198], [20, 199], [101, 183], [127, 198], [29, 198], [104], [200], [105, 183], [20, 201], [106], [202], [203], [56, 107], [108], [20, 204], [109], [205], [110], [20, 206], [111], [207], [208], [209], [184], [41, 105], [40, 185], [186, 198], [195, 198], [101, 139], [13, 194, 198], [137, 198], [38, 198], [136, 198], [36, 198], [30], [101, 135], [35], [134, 198], [132], [33, 198], [34], [130, 198], [128], [138, 185], [13, 141, 187, 198], [144], [147], [142], [143], [13, 53, 198], [13, 145, 187, 198], [146], [50], [148], [51, 198], [149, 198], [13, 150, 198], [44], [49], [48], [129], [133], [192, 198], [13, 57, 198], [69, 107], [68], [64], [60], [58], [59], [61, 107], [62], [65], [63], [67, 107], [66, 107], [31, 105], [39, 105], [37, 105], [32, 198], [105, 193], [46, 191, 198], [54], [45], [43, 191, 198], [47, 105, 191], [190, 198], [189], [188], [105, 151, 187], [153, 198], [152], [52, 105, 191], [55, 198], [47, 101, 191], [52, 101, 191], [101, 131], [101, 193], [101, 151, 187]]
private theorem notBoolTrue (x : Bool) : (!x) = true ↔ x = false := by cases x <;> decide
private theorem anyNeg (f : Nat → Bool) (xs : List Nat) (he : xs.all f ≠ true) :
    xs.any (fun n => !(f n)) = true := by
  induction xs with
  | nil => exact False.elim (he rfl)
  | cons n xs ih =>
    cases h : f n
    · simp only [List.any_cons, h, Bool.not_false, Bool.true_or]
    · simp only [List.all_cons, h, Bool.true_and] at he
      simp only [List.any_cons, h, Bool.not_true, Bool.false_or]
      exact ih he
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem trustedCover30729 (b : Nat → Bool) (h : ER.all (fun r => r.any b) = true) :
    TS.any (fun r => r.all b) = true := by
  classical
  by_contra hn
  have c0 : (b 0 = true) ∨ (b 1 = true) ∨ (b 2 = true) ∨ (b 3 = true) ∨ (b 4 = true) ∨ (b 5 = true) ∨ (b 6 = true) ∨ (b 7 = true) ∨ (b 8 = true) ∨ (b 9 = true) ∨ (b 10 = true) ∨ (b 11 = true) ∨ (b 12 = true) ∨ (b 13 = true) ∨ False := by
    have k := List.all_eq_true.mp h [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c1 : (b 14 = true) ∨ (b 15 = true) ∨ (b 16 = true) ∨ (b 17 = true) ∨ (b 18 = true) ∨ (b 19 = true) ∨ (b 20 = true) ∨ (b 21 = true) ∨ (b 22 = true) ∨ (b 23 = true) ∨ (b 24 = true) ∨ (b 25 = true) ∨ (b 26 = true) ∨ (b 27 = true) ∨ False := by
    have k := List.all_eq_true.mp h [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c2 : (b 28 = true) ∨ (b 29 = true) ∨ (b 30 = true) ∨ (b 31 = true) ∨ (b 32 = true) ∨ (b 33 = true) ∨ (b 34 = true) ∨ (b 35 = true) ∨ (b 36 = true) ∨ (b 37 = true) ∨ (b 38 = true) ∨ (b 39 = true) ∨ (b 40 = true) ∨ (b 41 = true) ∨ False := by
    have k := List.all_eq_true.mp h [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c3 : (b 42 = true) ∨ (b 43 = true) ∨ (b 44 = true) ∨ (b 45 = true) ∨ (b 46 = true) ∨ (b 47 = true) ∨ (b 48 = true) ∨ (b 49 = true) ∨ (b 50 = true) ∨ (b 51 = true) ∨ (b 52 = true) ∨ (b 53 = true) ∨ (b 54 = true) ∨ (b 55 = true) ∨ False := by
    have k := List.all_eq_true.mp h [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c4 : (b 56 = true) ∨ (b 57 = true) ∨ (b 58 = true) ∨ (b 59 = true) ∨ (b 60 = true) ∨ (b 61 = true) ∨ (b 62 = true) ∨ (b 63 = true) ∨ (b 64 = true) ∨ (b 65 = true) ∨ (b 66 = true) ∨ (b 67 = true) ∨ (b 68 = true) ∨ (b 69 = true) ∨ False := by
    have k := List.all_eq_true.mp h [56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c5 : (b 70 = true) ∨ (b 71 = true) ∨ (b 72 = true) ∨ (b 73 = true) ∨ (b 74 = true) ∨ (b 75 = true) ∨ (b 76 = true) ∨ (b 77 = true) ∨ (b 78 = true) ∨ (b 79 = true) ∨ (b 80 = true) ∨ (b 81 = true) ∨ (b 82 = true) ∨ (b 83 = true) ∨ False := by
    have k := List.all_eq_true.mp h [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c6 : (b 84 = true) ∨ (b 85 = true) ∨ (b 86 = true) ∨ (b 87 = true) ∨ (b 88 = true) ∨ (b 89 = true) ∨ (b 90 = true) ∨ (b 91 = true) ∨ (b 92 = true) ∨ (b 93 = true) ∨ (b 94 = true) ∨ (b 95 = true) ∨ (b 96 = true) ∨ (b 97 = true) ∨ False := by
    have k := List.all_eq_true.mp h [84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c7 : (b 98 = true) ∨ (b 99 = true) ∨ (b 100 = true) ∨ (b 101 = true) ∨ (b 102 = true) ∨ (b 103 = true) ∨ (b 104 = true) ∨ (b 105 = true) ∨ (b 106 = true) ∨ (b 107 = true) ∨ (b 108 = true) ∨ (b 109 = true) ∨ (b 110 = true) ∨ (b 111 = true) ∨ False := by
    have k := List.all_eq_true.mp h [98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c8 : (b 112 = true) ∨ (b 113 = true) ∨ (b 114 = true) ∨ (b 115 = true) ∨ (b 116 = true) ∨ (b 117 = true) ∨ (b 118 = true) ∨ (b 119 = true) ∨ (b 120 = true) ∨ (b 121 = true) ∨ (b 122 = true) ∨ (b 123 = true) ∨ (b 124 = true) ∨ (b 125 = true) ∨ False := by
    have k := List.all_eq_true.mp h [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c9 : (b 126 = true) ∨ (b 127 = true) ∨ (b 128 = true) ∨ (b 129 = true) ∨ (b 130 = true) ∨ (b 131 = true) ∨ (b 132 = true) ∨ (b 133 = true) ∨ (b 134 = true) ∨ (b 135 = true) ∨ (b 136 = true) ∨ (b 137 = true) ∨ (b 138 = true) ∨ (b 139 = true) ∨ False := by
    have k := List.all_eq_true.mp h [126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c10 : (b 140 = true) ∨ (b 141 = true) ∨ (b 142 = true) ∨ (b 143 = true) ∨ (b 144 = true) ∨ (b 145 = true) ∨ (b 146 = true) ∨ (b 147 = true) ∨ (b 148 = true) ∨ (b 149 = true) ∨ (b 150 = true) ∨ (b 151 = true) ∨ (b 152 = true) ∨ (b 153 = true) ∨ False := by
    have k := List.all_eq_true.mp h [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c11 : (b 154 = true) ∨ (b 155 = true) ∨ (b 156 = true) ∨ (b 157 = true) ∨ (b 158 = true) ∨ (b 159 = true) ∨ (b 160 = true) ∨ (b 161 = true) ∨ (b 162 = true) ∨ (b 163 = true) ∨ (b 164 = true) ∨ (b 165 = true) ∨ (b 166 = true) ∨ (b 167 = true) ∨ False := by
    have k := List.all_eq_true.mp h [154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c12 : (b 168 = true) ∨ (b 169 = true) ∨ (b 170 = true) ∨ (b 171 = true) ∨ (b 172 = true) ∨ (b 173 = true) ∨ (b 174 = true) ∨ (b 175 = true) ∨ (b 176 = true) ∨ (b 177 = true) ∨ (b 178 = true) ∨ (b 179 = true) ∨ (b 180 = true) ∨ (b 181 = true) ∨ False := by
    have k := List.all_eq_true.mp h [168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c13 : (b 182 = true) ∨ (b 183 = true) ∨ (b 184 = true) ∨ (b 185 = true) ∨ (b 186 = true) ∨ (b 187 = true) ∨ (b 188 = true) ∨ (b 189 = true) ∨ (b 190 = true) ∨ (b 191 = true) ∨ (b 192 = true) ∨ (b 193 = true) ∨ (b 194 = true) ∨ (b 195 = true) ∨ False := by
    have k := List.all_eq_true.mp h [182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c14 : (b 196 = true) ∨ (b 197 = true) ∨ (b 198 = true) ∨ (b 199 = true) ∨ (b 200 = true) ∨ (b 201 = true) ∨ (b 202 = true) ∨ (b 203 = true) ∨ (b 204 = true) ∨ (b 205 = true) ∨ (b 206 = true) ∨ (b 207 = true) ∨ (b 208 = true) ∨ (b 209 = true) ∨ False := by
    have k := List.all_eq_true.mp h [196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209] (by decide)
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true] using k
  have c15 : (b 0 = false) ∨ False := by
    have z : ([0] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[0], by decide, k⟩)
    have k := anyNeg b [0] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c16 : (b 98 = false) ∨ False := by
    have z : ([98] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[98], by decide, k⟩)
    have k := anyNeg b [98] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c17 : (b 14 = false) ∨ False := by
    have z : ([14] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[14], by decide, k⟩)
    have k := anyNeg b [14] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c18 : (b 1 = false) ∨ False := by
    have z : ([1] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[1], by decide, k⟩)
    have k := anyNeg b [1] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c19 : (b 99 = false) ∨ False := by
    have z : ([99] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[99], by decide, k⟩)
    have k := anyNeg b [99] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c20 : (b 15 = false) ∨ False := by
    have z : ([15] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[15], by decide, k⟩)
    have k := anyNeg b [15] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c21 : (b 2 = false) ∨ False := by
    have z : ([2] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[2], by decide, k⟩)
    have k := anyNeg b [2] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c22 : (b 100 = false) ∨ False := by
    have z : ([100] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[100], by decide, k⟩)
    have k := anyNeg b [100] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c23 : (b 16 = false) ∨ False := by
    have z : ([16] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[16], by decide, k⟩)
    have k := anyNeg b [16] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c24 : (b 3 = false) ∨ False := by
    have z : ([3] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[3], by decide, k⟩)
    have k := anyNeg b [3] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c25 : (b 17 = false) ∨ False := by
    have z : ([17] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[17], by decide, k⟩)
    have k := anyNeg b [17] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c26 : (b 4 = false) ∨ False := by
    have z : ([4] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[4], by decide, k⟩)
    have k := anyNeg b [4] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c27 : (b 102 = false) ∨ False := by
    have z : ([102] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[102], by decide, k⟩)
    have k := anyNeg b [102] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c28 : (b 18 = false) ∨ False := by
    have z : ([18] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[18], by decide, k⟩)
    have k := anyNeg b [18] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c29 : (b 5 = false) ∨ False := by
    have z : ([5] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[5], by decide, k⟩)
    have k := anyNeg b [5] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c30 : (b 19 = false) ∨ False := by
    have z : ([19] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[19], by decide, k⟩)
    have k := anyNeg b [19] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c31 : (b 6 = false) ∨ False := by
    have z : ([6] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[6], by decide, k⟩)
    have k := anyNeg b [6] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c32 : (b 20 = false) ∨ (b 196 = false) ∨ False := by
    have z : ([20, 196] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[20, 196], by decide, k⟩)
    have k := anyNeg b [20, 196] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c33 : (b 7 = false) ∨ False := by
    have z : ([7] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[7], by decide, k⟩)
    have k := anyNeg b [7] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c34 : (b 21 = false) ∨ False := by
    have z : ([21] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[21], by decide, k⟩)
    have k := anyNeg b [21] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c35 : (b 8 = false) ∨ False := by
    have z : ([8] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[8], by decide, k⟩)
    have k := anyNeg b [8] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c36 : (b 22 = false) ∨ False := by
    have z : ([22] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[22], by decide, k⟩)
    have k := anyNeg b [22] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c37 : (b 9 = false) ∨ False := by
    have z : ([9] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[9], by decide, k⟩)
    have k := anyNeg b [9] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c38 : (b 23 = false) ∨ False := by
    have z : ([23] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[23], by decide, k⟩)
    have k := anyNeg b [23] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c39 : (b 10 = false) ∨ False := by
    have z : ([10] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[10], by decide, k⟩)
    have k := anyNeg b [10] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c40 : (b 24 = false) ∨ False := by
    have z : ([24] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[24], by decide, k⟩)
    have k := anyNeg b [24] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c41 : (b 11 = false) ∨ False := by
    have z : ([11] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[11], by decide, k⟩)
    have k := anyNeg b [11] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c42 : (b 25 = false) ∨ False := by
    have z : ([25] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[25], by decide, k⟩)
    have k := anyNeg b [25] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c43 : (b 12 = false) ∨ False := by
    have z : ([12] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[12], by decide, k⟩)
    have k := anyNeg b [12] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c44 : (b 26 = false) ∨ False := by
    have z : ([26] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[26], by decide, k⟩)
    have k := anyNeg b [26] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c45 : (b 27 = false) ∨ False := by
    have z : ([27] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[27], by decide, k⟩)
    have k := anyNeg b [27] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c46 : (b 197 = false) ∨ False := by
    have z : ([197] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[197], by decide, k⟩)
    have k := anyNeg b [197] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c47 : (b 126 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([126, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[126, 198], by decide, k⟩)
    have k := anyNeg b [126, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c48 : (b 28 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([28, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[28, 198], by decide, k⟩)
    have k := anyNeg b [28, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c49 : (b 103 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([103, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[103, 198], by decide, k⟩)
    have k := anyNeg b [103, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c50 : (b 13 = false) ∨ (b 182 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([13, 182, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[13, 182, 198], by decide, k⟩)
    have k := anyNeg b [13, 182, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c51 : (b 13 = false) ∨ (b 140 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([13, 140, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[13, 140, 198], by decide, k⟩)
    have k := anyNeg b [13, 140, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c52 : (b 13 = false) ∨ (b 42 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([13, 42, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[13, 42, 198], by decide, k⟩)
    have k := anyNeg b [13, 42, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c53 : (b 20 = false) ∨ (b 199 = false) ∨ False := by
    have z : ([20, 199] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[20, 199], by decide, k⟩)
    have k := anyNeg b [20, 199] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c54 : (b 101 = false) ∨ (b 183 = false) ∨ False := by
    have z : ([101, 183] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[101, 183], by decide, k⟩)
    have k := anyNeg b [101, 183] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c55 : (b 127 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([127, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[127, 198], by decide, k⟩)
    have k := anyNeg b [127, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c56 : (b 29 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([29, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[29, 198], by decide, k⟩)
    have k := anyNeg b [29, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c57 : (b 104 = false) ∨ False := by
    have z : ([104] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[104], by decide, k⟩)
    have k := anyNeg b [104] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c58 : (b 200 = false) ∨ False := by
    have z : ([200] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[200], by decide, k⟩)
    have k := anyNeg b [200] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c59 : (b 105 = false) ∨ (b 183 = false) ∨ False := by
    have z : ([105, 183] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[105, 183], by decide, k⟩)
    have k := anyNeg b [105, 183] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c60 : (b 20 = false) ∨ (b 201 = false) ∨ False := by
    have z : ([20, 201] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[20, 201], by decide, k⟩)
    have k := anyNeg b [20, 201] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c61 : (b 106 = false) ∨ False := by
    have z : ([106] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[106], by decide, k⟩)
    have k := anyNeg b [106] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c62 : (b 202 = false) ∨ False := by
    have z : ([202] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[202], by decide, k⟩)
    have k := anyNeg b [202] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c63 : (b 203 = false) ∨ False := by
    have z : ([203] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[203], by decide, k⟩)
    have k := anyNeg b [203] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c64 : (b 56 = false) ∨ (b 107 = false) ∨ False := by
    have z : ([56, 107] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[56, 107], by decide, k⟩)
    have k := anyNeg b [56, 107] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c65 : (b 108 = false) ∨ False := by
    have z : ([108] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[108], by decide, k⟩)
    have k := anyNeg b [108] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c66 : (b 20 = false) ∨ (b 204 = false) ∨ False := by
    have z : ([20, 204] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[20, 204], by decide, k⟩)
    have k := anyNeg b [20, 204] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c67 : (b 109 = false) ∨ False := by
    have z : ([109] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[109], by decide, k⟩)
    have k := anyNeg b [109] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c68 : (b 205 = false) ∨ False := by
    have z : ([205] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[205], by decide, k⟩)
    have k := anyNeg b [205] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c69 : (b 110 = false) ∨ False := by
    have z : ([110] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[110], by decide, k⟩)
    have k := anyNeg b [110] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c70 : (b 20 = false) ∨ (b 206 = false) ∨ False := by
    have z : ([20, 206] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[20, 206], by decide, k⟩)
    have k := anyNeg b [20, 206] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c71 : (b 111 = false) ∨ False := by
    have z : ([111] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[111], by decide, k⟩)
    have k := anyNeg b [111] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c72 : (b 207 = false) ∨ False := by
    have z : ([207] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[207], by decide, k⟩)
    have k := anyNeg b [207] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c73 : (b 208 = false) ∨ False := by
    have z : ([208] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[208], by decide, k⟩)
    have k := anyNeg b [208] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c74 : (b 209 = false) ∨ False := by
    have z : ([209] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[209], by decide, k⟩)
    have k := anyNeg b [209] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c75 : (b 184 = false) ∨ False := by
    have z : ([184] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[184], by decide, k⟩)
    have k := anyNeg b [184] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c76 : (b 41 = false) ∨ (b 105 = false) ∨ False := by
    have z : ([41, 105] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[41, 105], by decide, k⟩)
    have k := anyNeg b [41, 105] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c77 : (b 40 = false) ∨ (b 185 = false) ∨ False := by
    have z : ([40, 185] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[40, 185], by decide, k⟩)
    have k := anyNeg b [40, 185] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c78 : (b 186 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([186, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[186, 198], by decide, k⟩)
    have k := anyNeg b [186, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c79 : (b 195 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([195, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[195, 198], by decide, k⟩)
    have k := anyNeg b [195, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c80 : (b 101 = false) ∨ (b 139 = false) ∨ False := by
    have z : ([101, 139] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[101, 139], by decide, k⟩)
    have k := anyNeg b [101, 139] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c81 : (b 13 = false) ∨ (b 194 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([13, 194, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[13, 194, 198], by decide, k⟩)
    have k := anyNeg b [13, 194, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c82 : (b 137 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([137, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[137, 198], by decide, k⟩)
    have k := anyNeg b [137, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c83 : (b 38 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([38, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[38, 198], by decide, k⟩)
    have k := anyNeg b [38, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c84 : (b 136 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([136, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[136, 198], by decide, k⟩)
    have k := anyNeg b [136, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c85 : (b 36 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([36, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[36, 198], by decide, k⟩)
    have k := anyNeg b [36, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c86 : (b 30 = false) ∨ False := by
    have z : ([30] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[30], by decide, k⟩)
    have k := anyNeg b [30] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c87 : (b 101 = false) ∨ (b 135 = false) ∨ False := by
    have z : ([101, 135] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[101, 135], by decide, k⟩)
    have k := anyNeg b [101, 135] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c88 : (b 35 = false) ∨ False := by
    have z : ([35] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[35], by decide, k⟩)
    have k := anyNeg b [35] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c89 : (b 134 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([134, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[134, 198], by decide, k⟩)
    have k := anyNeg b [134, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c90 : (b 132 = false) ∨ False := by
    have z : ([132] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[132], by decide, k⟩)
    have k := anyNeg b [132] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c91 : (b 33 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([33, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[33, 198], by decide, k⟩)
    have k := anyNeg b [33, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c92 : (b 34 = false) ∨ False := by
    have z : ([34] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[34], by decide, k⟩)
    have k := anyNeg b [34] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c93 : (b 130 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([130, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[130, 198], by decide, k⟩)
    have k := anyNeg b [130, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c94 : (b 128 = false) ∨ False := by
    have z : ([128] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[128], by decide, k⟩)
    have k := anyNeg b [128] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c95 : (b 138 = false) ∨ (b 185 = false) ∨ False := by
    have z : ([138, 185] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[138, 185], by decide, k⟩)
    have k := anyNeg b [138, 185] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c96 : (b 13 = false) ∨ (b 141 = false) ∨ (b 187 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([13, 141, 187, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[13, 141, 187, 198], by decide, k⟩)
    have k := anyNeg b [13, 141, 187, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c97 : (b 144 = false) ∨ False := by
    have z : ([144] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[144], by decide, k⟩)
    have k := anyNeg b [144] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c98 : (b 147 = false) ∨ False := by
    have z : ([147] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[147], by decide, k⟩)
    have k := anyNeg b [147] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c99 : (b 142 = false) ∨ False := by
    have z : ([142] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[142], by decide, k⟩)
    have k := anyNeg b [142] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c100 : (b 143 = false) ∨ False := by
    have z : ([143] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[143], by decide, k⟩)
    have k := anyNeg b [143] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c101 : (b 13 = false) ∨ (b 53 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([13, 53, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[13, 53, 198], by decide, k⟩)
    have k := anyNeg b [13, 53, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c102 : (b 13 = false) ∨ (b 145 = false) ∨ (b 187 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([13, 145, 187, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[13, 145, 187, 198], by decide, k⟩)
    have k := anyNeg b [13, 145, 187, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c103 : (b 146 = false) ∨ False := by
    have z : ([146] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[146], by decide, k⟩)
    have k := anyNeg b [146] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c104 : (b 50 = false) ∨ False := by
    have z : ([50] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[50], by decide, k⟩)
    have k := anyNeg b [50] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c105 : (b 148 = false) ∨ False := by
    have z : ([148] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[148], by decide, k⟩)
    have k := anyNeg b [148] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c106 : (b 51 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([51, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[51, 198], by decide, k⟩)
    have k := anyNeg b [51, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c107 : (b 149 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([149, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[149, 198], by decide, k⟩)
    have k := anyNeg b [149, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c108 : (b 13 = false) ∨ (b 150 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([13, 150, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[13, 150, 198], by decide, k⟩)
    have k := anyNeg b [13, 150, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c109 : (b 44 = false) ∨ False := by
    have z : ([44] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[44], by decide, k⟩)
    have k := anyNeg b [44] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c110 : (b 49 = false) ∨ False := by
    have z : ([49] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[49], by decide, k⟩)
    have k := anyNeg b [49] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c111 : (b 48 = false) ∨ False := by
    have z : ([48] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[48], by decide, k⟩)
    have k := anyNeg b [48] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c112 : (b 129 = false) ∨ False := by
    have z : ([129] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[129], by decide, k⟩)
    have k := anyNeg b [129] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c113 : (b 133 = false) ∨ False := by
    have z : ([133] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[133], by decide, k⟩)
    have k := anyNeg b [133] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c114 : (b 192 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([192, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[192, 198], by decide, k⟩)
    have k := anyNeg b [192, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c115 : (b 13 = false) ∨ (b 57 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([13, 57, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[13, 57, 198], by decide, k⟩)
    have k := anyNeg b [13, 57, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c116 : (b 69 = false) ∨ (b 107 = false) ∨ False := by
    have z : ([69, 107] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[69, 107], by decide, k⟩)
    have k := anyNeg b [69, 107] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c117 : (b 68 = false) ∨ False := by
    have z : ([68] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[68], by decide, k⟩)
    have k := anyNeg b [68] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c118 : (b 64 = false) ∨ False := by
    have z : ([64] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[64], by decide, k⟩)
    have k := anyNeg b [64] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c119 : (b 60 = false) ∨ False := by
    have z : ([60] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[60], by decide, k⟩)
    have k := anyNeg b [60] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c120 : (b 58 = false) ∨ False := by
    have z : ([58] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[58], by decide, k⟩)
    have k := anyNeg b [58] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c121 : (b 59 = false) ∨ False := by
    have z : ([59] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[59], by decide, k⟩)
    have k := anyNeg b [59] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c122 : (b 61 = false) ∨ (b 107 = false) ∨ False := by
    have z : ([61, 107] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[61, 107], by decide, k⟩)
    have k := anyNeg b [61, 107] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c123 : (b 62 = false) ∨ False := by
    have z : ([62] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[62], by decide, k⟩)
    have k := anyNeg b [62] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c124 : (b 65 = false) ∨ False := by
    have z : ([65] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[65], by decide, k⟩)
    have k := anyNeg b [65] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c125 : (b 63 = false) ∨ False := by
    have z : ([63] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[63], by decide, k⟩)
    have k := anyNeg b [63] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c126 : (b 67 = false) ∨ (b 107 = false) ∨ False := by
    have z : ([67, 107] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[67, 107], by decide, k⟩)
    have k := anyNeg b [67, 107] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c127 : (b 66 = false) ∨ (b 107 = false) ∨ False := by
    have z : ([66, 107] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[66, 107], by decide, k⟩)
    have k := anyNeg b [66, 107] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c128 : (b 31 = false) ∨ (b 105 = false) ∨ False := by
    have z : ([31, 105] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[31, 105], by decide, k⟩)
    have k := anyNeg b [31, 105] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c129 : (b 39 = false) ∨ (b 105 = false) ∨ False := by
    have z : ([39, 105] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[39, 105], by decide, k⟩)
    have k := anyNeg b [39, 105] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c130 : (b 37 = false) ∨ (b 105 = false) ∨ False := by
    have z : ([37, 105] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[37, 105], by decide, k⟩)
    have k := anyNeg b [37, 105] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c131 : (b 32 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([32, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[32, 198], by decide, k⟩)
    have k := anyNeg b [32, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c132 : (b 105 = false) ∨ (b 193 = false) ∨ False := by
    have z : ([105, 193] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[105, 193], by decide, k⟩)
    have k := anyNeg b [105, 193] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c133 : (b 46 = false) ∨ (b 191 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([46, 191, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[46, 191, 198], by decide, k⟩)
    have k := anyNeg b [46, 191, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c134 : (b 54 = false) ∨ False := by
    have z : ([54] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[54], by decide, k⟩)
    have k := anyNeg b [54] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c135 : (b 45 = false) ∨ False := by
    have z : ([45] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[45], by decide, k⟩)
    have k := anyNeg b [45] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c136 : (b 43 = false) ∨ (b 191 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([43, 191, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[43, 191, 198], by decide, k⟩)
    have k := anyNeg b [43, 191, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c137 : (b 47 = false) ∨ (b 105 = false) ∨ (b 191 = false) ∨ False := by
    have z : ([47, 105, 191] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[47, 105, 191], by decide, k⟩)
    have k := anyNeg b [47, 105, 191] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c138 : (b 190 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([190, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[190, 198], by decide, k⟩)
    have k := anyNeg b [190, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c139 : (b 189 = false) ∨ False := by
    have z : ([189] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[189], by decide, k⟩)
    have k := anyNeg b [189] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c140 : (b 188 = false) ∨ False := by
    have z : ([188] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[188], by decide, k⟩)
    have k := anyNeg b [188] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c141 : (b 105 = false) ∨ (b 151 = false) ∨ (b 187 = false) ∨ False := by
    have z : ([105, 151, 187] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[105, 151, 187], by decide, k⟩)
    have k := anyNeg b [105, 151, 187] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c142 : (b 153 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([153, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[153, 198], by decide, k⟩)
    have k := anyNeg b [153, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c143 : (b 152 = false) ∨ False := by
    have z : ([152] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[152], by decide, k⟩)
    have k := anyNeg b [152] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c144 : (b 52 = false) ∨ (b 105 = false) ∨ (b 191 = false) ∨ False := by
    have z : ([52, 105, 191] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[52, 105, 191], by decide, k⟩)
    have k := anyNeg b [52, 105, 191] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c145 : (b 55 = false) ∨ (b 198 = false) ∨ False := by
    have z : ([55, 198] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[55, 198], by decide, k⟩)
    have k := anyNeg b [55, 198] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c146 : (b 47 = false) ∨ (b 101 = false) ∨ (b 191 = false) ∨ False := by
    have z : ([47, 101, 191] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[47, 101, 191], by decide, k⟩)
    have k := anyNeg b [47, 101, 191] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c147 : (b 52 = false) ∨ (b 101 = false) ∨ (b 191 = false) ∨ False := by
    have z : ([52, 101, 191] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[52, 101, 191], by decide, k⟩)
    have k := anyNeg b [52, 101, 191] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c148 : (b 101 = false) ∨ (b 131 = false) ∨ False := by
    have z : ([101, 131] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[101, 131], by decide, k⟩)
    have k := anyNeg b [101, 131] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c149 : (b 101 = false) ∨ (b 193 = false) ∨ False := by
    have z : ([101, 193] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[101, 193], by decide, k⟩)
    have k := anyNeg b [101, 193] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c150 : (b 101 = false) ∨ (b 151 = false) ∨ (b 187 = false) ∨ False := by
    have z : ([101, 151, 187] : List Nat).all b ≠ true := by
      intro k; exact hn (List.any_eq_true.mpr ⟨[101, 151, 187], by decide, k⟩)
    have k := anyNeg b [101, 151, 187] z
    simpa only [List.any_cons, List.any_nil, Bool.or_eq_true, Bool.false_eq_true, notBoolTrue] using k
  have c151 : (b 107 = false) ∨ False := by
    by_contra hh
    have a0 : (b 107 = true) := by
      cases he : b 107 <;> first | rfl | exact False.elim (hh (Or.inl he))
    have u0 : (b 0 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c15
    have u1 : (b 98 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c16
    have u2 : (b 14 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c17
    have u3 : (b 1 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c18
    have u4 : (b 99 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c19
    have u5 : (b 15 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c20
    have u6 : (b 2 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c21
    have u7 : (b 100 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c22
    have u8 : (b 16 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c23
    have u9 : (b 3 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c24
    have u10 : (b 17 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c25
    have u11 : (b 4 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c26
    have u12 : (b 102 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c27
    have u13 : (b 18 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c28
    have u14 : (b 5 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c29
    have u15 : (b 19 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c30
    have u16 : (b 6 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c31
    have u17 : (b 7 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c33
    have u18 : (b 21 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c34
    have u19 : (b 8 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c35
    have u20 : (b 22 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c36
    have u21 : (b 9 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c37
    have u22 : (b 23 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c38
    have u23 : (b 10 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c39
    have u24 : (b 24 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c40
    have u25 : (b 11 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c41
    have u26 : (b 25 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c42
    have u27 : (b 12 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c43
    have u28 : (b 26 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c44
    have u29 : (b 27 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c45
    have u30 : (b 197 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c46
    have u31 : (b 104 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c57
    have u32 : (b 200 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c58
    have u33 : (b 106 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c61
    have u34 : (b 202 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c62
    have u35 : (b 203 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c63
    have u36 : (b 56 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c64
    have u37 : (b 108 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c65
    have u38 : (b 109 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c67
    have u39 : (b 205 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c68
    have u40 : (b 110 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c69
    have u41 : (b 111 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c71
    have u42 : (b 207 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c72
    have u43 : (b 208 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c73
    have u44 : (b 209 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c74
    have u45 : (b 184 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c75
    have u46 : (b 30 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c86
    have u47 : (b 35 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c88
    have u48 : (b 132 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c90
    have u49 : (b 34 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c92
    have u50 : (b 128 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c94
    have u51 : (b 144 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c97
    have u52 : (b 147 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c98
    have u53 : (b 142 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c99
    have u54 : (b 143 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c100
    have u55 : (b 146 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c103
    have u56 : (b 50 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c104
    have u57 : (b 148 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c105
    have u58 : (b 44 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c109
    have u59 : (b 49 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c110
    have u60 : (b 48 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c111
    have u61 : (b 129 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c112
    have u62 : (b 133 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c113
    have u63 : (b 69 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c116
    have u64 : (b 68 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c117
    have u65 : (b 64 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c118
    have u66 : (b 60 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c119
    have u67 : (b 58 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c120
    have u68 : (b 59 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c121
    have u69 : (b 61 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c122
    have u70 : (b 62 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c123
    have u71 : (b 65 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c124
    have u72 : (b 63 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c125
    have u73 : (b 67 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c126
    have u74 : (b 66 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c127
    have u75 : (b 54 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c134
    have u76 : (b 45 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c135
    have u77 : (b 189 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c139
    have u78 : (b 188 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c140
    have u79 : (b 152 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c143
    have u80 : (b 13 = true) := by
      simpa only [u0, u3, u6, u9, u11, u14, u16, u17, u19, u21, u23, u25, u27, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c0
    have u81 : (b 20 = true) := by
      simpa only [u2, u5, u8, u10, u13, u15, u18, u20, u22, u24, u26, u28, u29, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c1
    have u82 : (b 57 = true) := by
      simpa only [u36, u67, u68, u66, u69, u70, u72, u65, u71, u74, u73, u64, u63, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c4
    have u83 : (b 196 = false) := by
      simpa only [u81, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c32
    have u84 : (b 199 = false) := by
      simpa only [u81, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c53
    have u85 : (b 201 = false) := by
      simpa only [u81, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c60
    have u86 : (b 204 = false) := by
      simpa only [u81, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c66
    have u87 : (b 206 = false) := by
      simpa only [u81, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c70
    have u88 : (b 198 = false) := by
      simpa only [u80, u82, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c115
    simpa only [u83, u30, u88, u84, u32, u85, u34, u35, u86, u39, u87, u42, u43, u44, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c14
  have c152 : (b 105 = false) ∨ (b 187 = true) ∨ False := by
    by_contra hh
    have a0 : (b 105 = true) := by
      cases he : b 105 <;> first | rfl | exact False.elim (hh (Or.inl he))
    have a1 : (b 187 = false) := by
      cases he : b 187 <;> first | rfl | exact False.elim (hh (Or.inr (Or.inl he)))
    have u0 : (b 0 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c15
    have u1 : (b 98 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c16
    have u2 : (b 14 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c17
    have u3 : (b 1 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c18
    have u4 : (b 99 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c19
    have u5 : (b 15 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c20
    have u6 : (b 2 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c21
    have u7 : (b 100 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c22
    have u8 : (b 16 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c23
    have u9 : (b 3 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c24
    have u10 : (b 17 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c25
    have u11 : (b 4 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c26
    have u12 : (b 102 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c27
    have u13 : (b 18 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c28
    have u14 : (b 5 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c29
    have u15 : (b 19 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c30
    have u16 : (b 6 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c31
    have u17 : (b 7 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c33
    have u18 : (b 21 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c34
    have u19 : (b 8 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c35
    have u20 : (b 22 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c36
    have u21 : (b 9 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c37
    have u22 : (b 23 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c38
    have u23 : (b 10 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c39
    have u24 : (b 24 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c40
    have u25 : (b 11 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c41
    have u26 : (b 25 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c42
    have u27 : (b 12 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c43
    have u28 : (b 26 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c44
    have u29 : (b 27 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c45
    have u30 : (b 197 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c46
    have u31 : (b 104 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c57
    have u32 : (b 200 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c58
    have u33 : (b 183 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c59
    have u34 : (b 106 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c61
    have u35 : (b 202 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c62
    have u36 : (b 203 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c63
    have u37 : (b 108 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c65
    have u38 : (b 109 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c67
    have u39 : (b 205 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c68
    have u40 : (b 110 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c69
    have u41 : (b 111 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c71
    have u42 : (b 207 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c72
    have u43 : (b 208 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c73
    have u44 : (b 209 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c74
    have u45 : (b 184 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c75
    have u46 : (b 41 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c76
    have u47 : (b 30 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c86
    have u48 : (b 35 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c88
    have u49 : (b 132 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c90
    have u50 : (b 34 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c92
    have u51 : (b 128 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c94
    have u52 : (b 144 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c97
    have u53 : (b 147 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c98
    have u54 : (b 142 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c99
    have u55 : (b 143 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c100
    have u56 : (b 146 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c103
    have u57 : (b 50 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c104
    have u58 : (b 148 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c105
    have u59 : (b 44 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c109
    have u60 : (b 49 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c110
    have u61 : (b 48 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c111
    have u62 : (b 129 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c112
    have u63 : (b 133 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c113
    have u64 : (b 68 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c117
    have u65 : (b 64 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c118
    have u66 : (b 60 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c119
    have u67 : (b 58 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c120
    have u68 : (b 59 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c121
    have u69 : (b 62 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c123
    have u70 : (b 65 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c124
    have u71 : (b 63 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c125
    have u72 : (b 31 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c128
    have u73 : (b 39 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c129
    have u74 : (b 37 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c130
    have u75 : (b 193 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c132
    have u76 : (b 54 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c134
    have u77 : (b 45 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c135
    have u78 : (b 189 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c139
    have u79 : (b 188 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c140
    have u80 : (b 152 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c143
    have u81 : (b 107 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c151
    have u82 : (b 13 = true) := by
      simpa only [u0, u3, u6, u9, u11, u14, u16, u17, u19, u21, u23, u25, u27, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c0
    have u83 : (b 20 = true) := by
      simpa only [u2, u5, u8, u10, u13, u15, u18, u20, u22, u24, u26, u28, u29, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c1
    have u84 : (b 196 = false) := by
      simpa only [u83, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c32
    have u85 : (b 199 = false) := by
      simpa only [u83, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c53
    have u86 : (b 201 = false) := by
      simpa only [u83, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c60
    have u87 : (b 204 = false) := by
      simpa only [u83, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c66
    have u88 : (b 206 = false) := by
      simpa only [u83, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c70
    have u89 : (b 198 = true) := by
      simpa only [u84, u30, u85, u32, u86, u35, u36, u87, u39, u88, u42, u43, u44, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c14
    have u90 : (b 126 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c47
    have u91 : (b 28 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c48
    have u92 : (b 103 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c49
    have u93 : (b 182 = false) := by
      simpa only [u82, u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c50
    have u94 : (b 140 = false) := by
      simpa only [u82, u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c51
    have u95 : (b 42 = false) := by
      simpa only [u82, u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c52
    have u96 : (b 127 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c55
    have u97 : (b 29 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c56
    have u98 : (b 186 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c78
    have u99 : (b 195 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c79
    have u100 : (b 194 = false) := by
      simpa only [u82, u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c81
    have u101 : (b 137 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c82
    have u102 : (b 38 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c83
    have u103 : (b 136 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c84
    have u104 : (b 36 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c85
    have u105 : (b 134 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c89
    have u106 : (b 33 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c91
    have u107 : (b 130 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c93
    have u108 : (b 53 = false) := by
      simpa only [u82, u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c101
    have u109 : (b 51 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c106
    have u110 : (b 149 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c107
    have u111 : (b 150 = false) := by
      simpa only [u82, u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c108
    have u112 : (b 192 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c114
    have u113 : (b 57 = false) := by
      simpa only [u82, u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c115
    have u114 : (b 32 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c131
    have u115 : (b 190 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c138
    have u116 : (b 153 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c142
    have u117 : (b 55 = false) := by
      simpa only [u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c145
    have u118 : (b 40 = true) := by
      simpa only [u91, u97, u47, u72, u114, u106, u50, u48, u104, u74, u102, u73, u46, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c2
    have u119 : (b 185 = false) := by
      simpa only [u118, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c77
    have u120 : (b 191 = true) := by
      simpa only [u93, u33, u45, u119, u98, a1, u79, u78, u115, u112, u75, u100, u99, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c13
    have u121 : (b 46 = false) := by
      simpa only [u120, u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c133
    have u122 : (b 43 = false) := by
      simpa only [u120, u89, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c136
    have u123 : (b 47 = false) := by
      simpa only [a0, u120, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c137
    have u124 : (b 52 = false) := by
      simpa only [a0, u120, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c144
    simpa only [u95, u122, u59, u77, u121, u123, u61, u60, u57, u109, u124, u108, u76, u117, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c3
  have c153 : (b 187 = true) ∨ False := by
    by_contra hh
    have a0 : (b 187 = false) := by
      cases he : b 187 <;> first | rfl | exact False.elim (hh (Or.inl he))
    have u0 : (b 0 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c15
    have u1 : (b 98 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c16
    have u2 : (b 14 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c17
    have u3 : (b 1 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c18
    have u4 : (b 99 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c19
    have u5 : (b 15 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c20
    have u6 : (b 2 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c21
    have u7 : (b 100 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c22
    have u8 : (b 16 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c23
    have u9 : (b 3 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c24
    have u10 : (b 17 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c25
    have u11 : (b 4 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c26
    have u12 : (b 102 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c27
    have u13 : (b 18 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c28
    have u14 : (b 5 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c29
    have u15 : (b 19 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c30
    have u16 : (b 6 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c31
    have u17 : (b 7 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c33
    have u18 : (b 21 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c34
    have u19 : (b 8 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c35
    have u20 : (b 22 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c36
    have u21 : (b 9 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c37
    have u22 : (b 23 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c38
    have u23 : (b 10 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c39
    have u24 : (b 24 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c40
    have u25 : (b 11 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c41
    have u26 : (b 25 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c42
    have u27 : (b 12 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c43
    have u28 : (b 26 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c44
    have u29 : (b 27 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c45
    have u30 : (b 197 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c46
    have u31 : (b 104 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c57
    have u32 : (b 200 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c58
    have u33 : (b 106 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c61
    have u34 : (b 202 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c62
    have u35 : (b 203 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c63
    have u36 : (b 108 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c65
    have u37 : (b 109 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c67
    have u38 : (b 205 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c68
    have u39 : (b 110 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c69
    have u40 : (b 111 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c71
    have u41 : (b 207 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c72
    have u42 : (b 208 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c73
    have u43 : (b 209 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c74
    have u44 : (b 184 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c75
    have u45 : (b 30 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c86
    have u46 : (b 35 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c88
    have u47 : (b 132 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c90
    have u48 : (b 34 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c92
    have u49 : (b 128 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c94
    have u50 : (b 144 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c97
    have u51 : (b 147 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c98
    have u52 : (b 142 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c99
    have u53 : (b 143 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c100
    have u54 : (b 146 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c103
    have u55 : (b 50 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c104
    have u56 : (b 148 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c105
    have u57 : (b 44 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c109
    have u58 : (b 49 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c110
    have u59 : (b 48 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c111
    have u60 : (b 129 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c112
    have u61 : (b 133 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c113
    have u62 : (b 68 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c117
    have u63 : (b 64 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c118
    have u64 : (b 60 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c119
    have u65 : (b 58 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c120
    have u66 : (b 59 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c121
    have u67 : (b 62 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c123
    have u68 : (b 65 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c124
    have u69 : (b 63 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c125
    have u70 : (b 54 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c134
    have u71 : (b 45 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c135
    have u72 : (b 189 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c139
    have u73 : (b 188 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c140
    have u74 : (b 152 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c143
    have u75 : (b 107 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c151
    have u76 : (b 105 = false) := by
      simpa only [a0, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c152
    have u77 : (b 13 = true) := by
      simpa only [u0, u3, u6, u9, u11, u14, u16, u17, u19, u21, u23, u25, u27, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c0
    have u78 : (b 20 = true) := by
      simpa only [u2, u5, u8, u10, u13, u15, u18, u20, u22, u24, u26, u28, u29, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c1
    have u79 : (b 196 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c32
    have u80 : (b 199 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c53
    have u81 : (b 201 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c60
    have u82 : (b 204 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c66
    have u83 : (b 206 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c70
    have u84 : (b 198 = true) := by
      simpa only [u79, u30, u80, u32, u81, u34, u35, u82, u38, u83, u41, u42, u43, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c14
    have u85 : (b 126 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c47
    have u86 : (b 28 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c48
    have u87 : (b 103 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c49
    have u88 : (b 182 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c50
    have u89 : (b 140 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c51
    have u90 : (b 42 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c52
    have u91 : (b 127 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c55
    have u92 : (b 29 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c56
    have u93 : (b 186 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c78
    have u94 : (b 195 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c79
    have u95 : (b 194 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c81
    have u96 : (b 137 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c82
    have u97 : (b 38 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c83
    have u98 : (b 136 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c84
    have u99 : (b 36 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c85
    have u100 : (b 134 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c89
    have u101 : (b 33 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c91
    have u102 : (b 130 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c93
    have u103 : (b 53 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c101
    have u104 : (b 51 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c106
    have u105 : (b 149 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c107
    have u106 : (b 150 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c108
    have u107 : (b 192 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c114
    have u108 : (b 57 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c115
    have u109 : (b 32 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c131
    have u110 : (b 190 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c138
    have u111 : (b 153 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c142
    have u112 : (b 55 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c145
    have u113 : (b 101 = true) := by
      simpa only [u1, u4, u7, u12, u87, u31, u76, u33, u75, u36, u37, u39, u40, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c7
    have u114 : (b 183 = false) := by
      simpa only [u113, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c54
    have u115 : (b 139 = false) := by
      simpa only [u113, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c80
    have u116 : (b 135 = false) := by
      simpa only [u113, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c87
    have u117 : (b 131 = false) := by
      simpa only [u113, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c148
    have u118 : (b 193 = false) := by
      simpa only [u113, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c149
    have u119 : (b 138 = true) := by
      simpa only [u85, u91, u49, u60, u102, u117, u47, u61, u100, u116, u98, u96, u115, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c9
    have u120 : (b 185 = false) := by
      simpa only [u119, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c95
    have u121 : (b 191 = true) := by
      simpa only [u88, u114, u44, u120, u93, a0, u73, u72, u110, u107, u118, u95, u94, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c13
    have u122 : (b 46 = false) := by
      simpa only [u121, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c133
    have u123 : (b 43 = false) := by
      simpa only [u121, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c136
    have u124 : (b 47 = false) := by
      simpa only [u113, u121, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c146
    have u125 : (b 52 = false) := by
      simpa only [u113, u121, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c147
    simpa only [u90, u123, u57, u71, u122, u124, u59, u58, u55, u104, u125, u103, u70, u112, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c3
  have c154 : False := by
    have u0 : (b 0 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c15
    have u1 : (b 98 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c16
    have u2 : (b 14 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c17
    have u3 : (b 1 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c18
    have u4 : (b 99 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c19
    have u5 : (b 15 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c20
    have u6 : (b 2 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c21
    have u7 : (b 100 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c22
    have u8 : (b 16 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c23
    have u9 : (b 3 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c24
    have u10 : (b 17 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c25
    have u11 : (b 4 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c26
    have u12 : (b 102 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c27
    have u13 : (b 18 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c28
    have u14 : (b 5 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c29
    have u15 : (b 19 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c30
    have u16 : (b 6 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c31
    have u17 : (b 7 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c33
    have u18 : (b 21 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c34
    have u19 : (b 8 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c35
    have u20 : (b 22 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c36
    have u21 : (b 9 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c37
    have u22 : (b 23 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c38
    have u23 : (b 10 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c39
    have u24 : (b 24 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c40
    have u25 : (b 11 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c41
    have u26 : (b 25 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c42
    have u27 : (b 12 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c43
    have u28 : (b 26 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c44
    have u29 : (b 27 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c45
    have u30 : (b 197 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c46
    have u31 : (b 104 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c57
    have u32 : (b 200 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c58
    have u33 : (b 106 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c61
    have u34 : (b 202 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c62
    have u35 : (b 203 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c63
    have u36 : (b 108 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c65
    have u37 : (b 109 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c67
    have u38 : (b 205 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c68
    have u39 : (b 110 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c69
    have u40 : (b 111 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c71
    have u41 : (b 207 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c72
    have u42 : (b 208 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c73
    have u43 : (b 209 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c74
    have u44 : (b 184 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c75
    have u45 : (b 30 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c86
    have u46 : (b 35 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c88
    have u47 : (b 132 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c90
    have u48 : (b 34 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c92
    have u49 : (b 128 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c94
    have u50 : (b 144 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c97
    have u51 : (b 147 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c98
    have u52 : (b 142 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c99
    have u53 : (b 143 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c100
    have u54 : (b 146 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c103
    have u55 : (b 50 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c104
    have u56 : (b 148 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c105
    have u57 : (b 44 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c109
    have u58 : (b 49 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c110
    have u59 : (b 48 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c111
    have u60 : (b 129 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c112
    have u61 : (b 133 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c113
    have u62 : (b 68 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c117
    have u63 : (b 64 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c118
    have u64 : (b 60 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c119
    have u65 : (b 58 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c120
    have u66 : (b 59 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c121
    have u67 : (b 62 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c123
    have u68 : (b 65 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c124
    have u69 : (b 63 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c125
    have u70 : (b 54 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c134
    have u71 : (b 45 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c135
    have u72 : (b 189 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c139
    have u73 : (b 188 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c140
    have u74 : (b 152 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c143
    have u75 : (b 107 = false) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c151
    have u76 : (b 187 = true) := by
      simpa only [Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c153
    have u77 : (b 13 = true) := by
      simpa only [u0, u3, u6, u9, u11, u14, u16, u17, u19, u21, u23, u25, u27, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c0
    have u78 : (b 20 = true) := by
      simpa only [u2, u5, u8, u10, u13, u15, u18, u20, u22, u24, u26, u28, u29, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c1
    have u79 : (b 196 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c32
    have u80 : (b 199 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c53
    have u81 : (b 201 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c60
    have u82 : (b 204 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c66
    have u83 : (b 206 = false) := by
      simpa only [u78, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c70
    have u84 : (b 198 = true) := by
      simpa only [u79, u30, u80, u32, u81, u34, u35, u82, u38, u83, u41, u42, u43, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c14
    have u85 : (b 126 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c47
    have u86 : (b 28 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c48
    have u87 : (b 103 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c49
    have u88 : (b 182 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c50
    have u89 : (b 140 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c51
    have u90 : (b 42 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c52
    have u91 : (b 127 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c55
    have u92 : (b 29 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c56
    have u93 : (b 186 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c78
    have u94 : (b 195 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c79
    have u95 : (b 194 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c81
    have u96 : (b 137 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c82
    have u97 : (b 38 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c83
    have u98 : (b 136 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c84
    have u99 : (b 36 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c85
    have u100 : (b 134 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c89
    have u101 : (b 33 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c91
    have u102 : (b 130 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c93
    have u103 : (b 141 = false) := by
      simpa only [u77, u76, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c96
    have u104 : (b 53 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c101
    have u105 : (b 145 = false) := by
      simpa only [u77, u76, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c102
    have u106 : (b 51 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c106
    have u107 : (b 149 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c107
    have u108 : (b 150 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c108
    have u109 : (b 192 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c114
    have u110 : (b 57 = false) := by
      simpa only [u77, u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c115
    have u111 : (b 32 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c131
    have u112 : (b 190 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c138
    have u113 : (b 153 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c142
    have u114 : (b 55 = false) := by
      simpa only [u84, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c145
    have u115 : (b 151 = true) := by
      simpa only [u89, u103, u52, u53, u50, u105, u54, u51, u56, u107, u108, u74, u113, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c10
    have u116 : (b 105 = false) := by
      simpa only [u115, u76, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c141
    have u117 : (b 101 = false) := by
      simpa only [u115, u76, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c150
    simpa only [u1, u4, u7, u117, u12, u87, u31, u116, u33, u75, u36, u37, u39, u40, Bool.false_eq_true, Bool.true_eq_false, false_or, or_false] using c7
  exact c154
namespace K30729
private noncomputable def walkIn (M : List (List Nat)) (A : List Nat)
    (step : ∀ u ∈ A, ∃ v ∈ A, v ∈ M.getD u []) (start : {u : Nat // u ∈ A}) :
    Nat → {u : Nat // u ∈ A}
  | 0 => start
  | i + 1 =>
    let u := walkIn M A step start i
    ⟨Classical.choose (step u.val u.property),
     (Classical.choose_spec (step u.val u.property)).1⟩

theorem two_of_sink_free (M : List (List Nat)) (P Q : List Nat) (a b : Nat)
    (ha : a ∈ P) (hb : b ∈ Q)
    (hp : ∀ u ∈ P, ∃ v ∈ P, v ∈ M.getD u [])
    (hq : ∀ u ∈ Q, ∃ v ∈ Q, v ∈ M.getD u [])
    (disj : ∀ v ∈ P, v ∉ Q) :
    ∃ p q : Nat → Nat, p 0 = a ∧ q 0 = b ∧
      (∀ i : Nat, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : Nat, p i ≠ q j) := by
  let p := walkIn M P hp ⟨a, ha⟩
  let q := walkIn M Q hq ⟨b, hb⟩
  refine ⟨fun i => (p i).val, fun i => (q i).val, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨(Classical.choose_spec (hp (p i).val (p i).property)).2,
      (Classical.choose_spec (hq (q i).val (q i).property)).2⟩
  · intro i j e
    change (p i).val = (q j).val at e
    exact disj (p i).val (p i).property (by rw [e]; exact (q j).property)

theorem row_has_extra (A : List Nat) (v a b : Nat)
    (hs : 3 ≤ A.toFinset.card) (hx : ∀ w ∈ A, w < 17 ∧ w ≠ v) :
    ∃ w ∈ A, w < 17 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
  classical
  by_contra hn
  have hh : A.toFinset ⊆ ([a,b] : List Nat).toFinset := by
    intro w hw
    have hm := List.mem_toFinset.mp hw
    apply List.mem_toFinset.mpr
    by_cases hwa : w = a
    · simp [hwa]
    by_cases hwb : w = b
    · simp [hwb]
    exact False.elim (hn ⟨w, hm, (hx w hm).1, (hx w hm).2, hwa, hwb⟩)
  have hc := Finset.card_le_card hh
  have hd := List.toFinset_card_le ([a,b] : List Nat)
  simp only [List.length_cons, List.length_nil] at hd
  omega
end K30729

open K30729
private def baseN : List (List Nat) := [[1, 7], [2, 8, 16], [3, 9], [4, 10], [5, 11], [6, 12], [13, 14], [1, 2], [2, 3], [3, 15], [4, 5], [5, 6], [0, 6, 16], [0, 1], [0, 1], [4, 7], [7, 8]]
private def edges : List (Nat × Nat) := [ (0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(2,0),(2,1),(2,4),(2,5),(2,6),(2,7),(2,8),(2,10),(2,11),(2,12),(2,13),(2,14),(2,15),(2,16),(3,0),(3,1),(3,2),(3,5),(3,6),(3,7),(3,8),(3,9),(3,11),(3,12),(3,13),(3,14),(3,15),(3,16),(4,0),(4,1),(4,2),(4,3),(4,6),(4,7),(4,8),(4,9),(4,10),(4,12),(4,13),(4,14),(4,15),(4,16),(5,0),(5,1),(5,2),(5,3),(5,4),(5,7),(5,8),(5,9),(5,10),(5,11),(5,13),(5,14),(5,15),(5,16),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(6,15),(6,16),(7,0),(7,3),(7,4),(7,5),(7,6),(7,8),(7,9),(7,10),(7,11),(7,12),(7,13),(7,14),(7,15),(7,16),(8,0),(8,1),(8,4),(8,5),(8,6),(8,7),(8,9),(8,10),(8,11),(8,12),(8,13),(8,14),(8,15),(8,16),(9,0),(9,1),(9,2),(9,4),(9,5),(9,6),(9,7),(9,8),(9,10),(9,11),(9,12),(9,13),(9,14),(9,16),(10,0),(10,1),(10,2),(10,3),(10,6),(10,7),(10,8),(10,9),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(11,0),(11,1),(11,2),(11,3),(11,4),(11,7),(11,8),(11,9),(11,10),(11,12),(11,13),(11,14),(11,15),(11,16),(13,2),(13,3),(13,4),(13,5),(13,6),(13,7),(13,8),(13,9),(13,10),(13,11),(13,12),(13,14),(13,15),(13,16),(14,2),(14,3),(14,4),(14,5),(14,6),(14,7),(14,8),(14,9),(14,10),(14,11),(14,12),(14,13),(14,15),(14,16),(15,0),(15,1),(15,2),(15,3),(15,5),(15,6),(15,8),(15,9),(15,10),(15,11),(15,12),(15,13),(15,14),(15,16),(16,0),(16,1),(16,2),(16,3),(16,4),(16,5),(16,6),(16,9),(16,10),(16,11),(16,12),(16,13),(16,14),(16,15) ]
structure Group30729 where
  v : Nat
  a : Nat
  b : Nat
  indices : List Nat
private def gs : List Group30729 := [ ⟨0,1,7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,⟨2,3,9,[14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,⟨3,4,10,[28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]⟩,⟨4,5,11,[42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]⟩,⟨5,6,12,[56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]⟩,⟨6,13,14,[70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83]⟩,⟨7,1,2,[84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97]⟩,⟨8,2,3,[98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]⟩,⟨9,3,15,[112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125]⟩,⟨10,4,5,[126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139]⟩,⟨11,5,6,[140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153]⟩,⟨13,0,1,[154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167]⟩,⟨14,0,1,[168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181]⟩,⟨15,4,7,[182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195]⟩,⟨16,7,8,[196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209]⟩ ]
structure Cert30729 where
  p : List Nat
  q : List Nat
  inds : List Nat
private def cs : List Cert30729 := [
⟨[7, 1, 8, 3, 10, 5, 12, 16, 7],[9, 15, 4, 11, 6, 13, 0, 2, 9],[0]⟩,
⟨[7, 2, 3, 10, 5, 12, 16, 7],[9, 15, 4, 11, 6, 13, 0, 1, 8, 0],[98]⟩,
⟨[7, 1, 2, 0, 1],[9, 3, 4, 5, 12, 16, 8, 3],[14]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 6, 13, 0, 3],[1]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 1],[99]⟩,
⟨[7, 1, 2, 1],[9, 3, 4, 5, 12, 16, 8, 3],[15]⟩,
⟨[7, 1, 2, 3, 10, 5, 12, 16, 7],[9, 15, 4, 11, 6, 13, 0, 4],[2]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 4],[100]⟩,
⟨[7, 1, 2, 4, 11, 6, 13, 0, 1],[9, 3, 10, 5, 12, 16, 8, 3],[16]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 6, 13, 0, 5],[3]⟩,
⟨[7, 2, 5, 12, 0, 7],[9, 3, 4, 11, 6, 13, 1, 8, 3],[17]⟩,
⟨[7, 1, 2, 3, 10, 5, 12, 16, 7],[9, 15, 4, 11, 6, 13, 0, 6],[4]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 6],[102]⟩,
⟨[7, 1, 2, 6, 13, 0, 1],[9, 3, 4, 5, 12, 16, 8, 3],[18]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 6, 13, 0, 8, 2, 3],[5]⟩,
⟨[7, 1, 2, 7],[9, 3, 4, 5, 12, 16, 8, 3],[19]⟩,
⟨[7, 1, 2, 3, 10, 5, 12, 16, 7],[9, 15, 4, 11, 6, 13, 0, 9],[6]⟩,
⟨[7, 2, 8, 2],[9, 3, 4, 5, 6, 13, 0, 1, 16, 0],[20, 196]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 6, 13, 0, 10, 4],[7]⟩,
⟨[7, 2, 10, 5, 12, 0, 7],[9, 3, 4, 11, 6, 13, 1, 8, 3],[21]⟩,
⟨[7, 1, 2, 3, 10, 5, 12, 16, 7],[9, 15, 4, 11, 6, 13, 0, 11],[8]⟩,
⟨[7, 1, 2, 11, 6, 13, 0, 1],[9, 3, 4, 5, 12, 16, 8, 3],[22]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 6, 13, 0, 12, 0],[9]⟩,
⟨[7, 2, 12, 0, 7],[9, 3, 4, 5, 6, 13, 1, 8, 3],[23]⟩,
⟨[7, 1, 2, 3, 10, 5, 12, 16, 7],[9, 15, 4, 11, 6, 13, 0, 13],[10]⟩,
⟨[7, 1, 2, 13, 0, 1],[9, 3, 4, 5, 12, 16, 8, 3],[24]⟩,
⟨[7, 1, 2, 3, 10, 5, 12, 16, 7],[9, 15, 4, 11, 6, 13, 0, 14, 0],[11]⟩,
⟨[7, 1, 2, 14, 0, 1],[9, 3, 4, 5, 12, 16, 8, 3],[25]⟩,
⟨[7, 1, 2, 3, 10, 5, 12, 16, 7],[9, 15, 4, 11, 6, 13, 0, 15],[12]⟩,
⟨[7, 1, 2, 15, 4, 11, 6, 13, 0, 1],[9, 3, 10, 5, 12, 16, 8, 3],[26]⟩,
⟨[7, 2, 16, 7],[9, 3, 4, 5, 6, 13, 0, 1, 8, 3],[27]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 16, 1],[197]⟩,
⟨[7, 1, 8, 3, 10, 0, 1],[9, 15, 4, 5, 12, 16, 2, 9],[126, 198]⟩,
⟨[7, 1, 8, 3, 0, 1],[9, 15, 4, 5, 12, 16, 2, 9],[28, 198]⟩,
⟨[7, 1, 8, 7],[9, 3, 4, 5, 12, 16, 2, 3],[103, 198]⟩,
⟨[7, 1, 8, 3, 4, 5, 6, 13, 1],[9, 15, 0, 16, 2, 9],[13, 182, 198]⟩,
⟨[7, 1, 8, 3, 10, 5, 6, 13, 1],[9, 15, 4, 11, 0, 16, 2, 9],[13, 140, 198]⟩,
⟨[7, 1, 8, 3, 10, 5, 6, 13, 1],[9, 15, 4, 0, 16, 2, 9],[13, 42, 198]⟩,
⟨[7, 1, 2, 8, 2],[9, 3, 4, 5, 12, 16, 3],[20, 199]⟩,
⟨[7, 2, 3, 4, 11, 6, 13, 0, 7],[9, 15, 1, 8, 5, 12, 16, 8],[101, 183]⟩,
⟨[7, 1, 8, 3, 10, 1],[9, 15, 4, 5, 12, 16, 2, 9],[127, 198]⟩,
⟨[7, 1, 8, 3, 1],[9, 15, 4, 5, 12, 16, 2, 9],[29, 198]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 9],[104]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 16, 4],[200]⟩,
⟨[7, 2, 3, 4, 11, 6, 13, 0, 7],[9, 15, 1, 8, 10, 5, 12, 16, 8],[105, 183]⟩,
⟨[7, 1, 2, 8, 2],[9, 3, 4, 5, 12, 16, 5],[20, 201]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 11],[106]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 16, 6],[202]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 16, 9],[203]⟩,
⟨[7, 2, 3, 10, 5, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 12, 6],[56, 107]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 13],[108]⟩,
⟨[7, 1, 2, 8, 2],[9, 3, 4, 5, 12, 16, 10, 4],[20, 204]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 14, 1],[109]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 16, 11],[205]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 15],[110]⟩,
⟨[7, 1, 2, 8, 2],[9, 3, 4, 5, 12, 16, 12],[20, 206]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 16, 8],[111]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 16, 13],[207]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 16, 14, 1],[208]⟩,
⟨[7, 2, 3, 10, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 16, 15],[209]⟩,
⟨[7, 1, 8, 3, 4, 5, 6, 13, 0, 1],[9, 15, 2, 9],[184]⟩,
⟨[7, 2, 3, 16, 7],[9, 15, 4, 5, 6, 13, 0, 1, 8, 10, 4],[41, 105]⟩,
⟨[7, 1, 16, 7],[9, 3, 15, 3],[40, 185]⟩,
⟨[7, 1, 8, 3, 4, 11, 6, 13, 0, 1],[9, 15, 5, 12, 16, 2, 9],[186, 198]⟩,
⟨[7, 1, 8, 3, 4, 5, 6, 13, 0, 1],[9, 15, 16, 2, 9],[195, 198]⟩,
⟨[7, 2, 3, 10, 16, 7],[9, 15, 4, 5, 6, 13, 0, 1, 8, 5],[101, 139]⟩,
⟨[7, 1, 8, 3, 4, 5, 6, 13, 1],[9, 15, 14, 0, 16, 2, 9],[13, 194, 198]⟩,
⟨[7, 1, 8, 3, 10, 14, 0, 1],[9, 15, 4, 5, 12, 16, 2, 9],[137, 198]⟩,
⟨[7, 1, 8, 3, 13, 0, 1],[9, 15, 4, 5, 12, 16, 2, 9],[38, 198]⟩,
⟨[7, 1, 8, 3, 10, 13, 0, 1],[9, 15, 4, 5, 12, 16, 2, 9],[136, 198]⟩,
⟨[7, 1, 8, 3, 11, 6, 13, 0, 1],[9, 15, 4, 5, 12, 16, 2, 9],[36, 198]⟩,
⟨[7, 1, 16, 7],[9, 3, 2, 3],[30]⟩,
⟨[7, 2, 3, 10, 12, 0, 7],[9, 15, 4, 5, 6, 13, 1, 8, 5],[101, 135]⟩,
⟨[7, 1, 16, 7],[9, 3, 9],[35]⟩,
⟨[7, 1, 8, 3, 10, 11, 6, 13, 0, 1],[9, 15, 4, 5, 12, 16, 2, 9],[134, 198]⟩,
⟨[7, 1, 16, 7],[9, 3, 10, 8, 2, 3],[132]⟩,
⟨[7, 1, 8, 3, 7],[9, 15, 4, 5, 12, 16, 2, 9],[33, 198]⟩,
⟨[7, 1, 16, 7],[9, 3, 8, 2, 3],[34]⟩,
⟨[7, 1, 8, 3, 10, 6, 13, 0, 1],[9, 15, 4, 5, 12, 16, 2, 9],[130, 198]⟩,
⟨[7, 1, 16, 7],[9, 3, 10, 2, 3],[128]⟩,
⟨[7, 1, 16, 7],[9, 3, 10, 15, 3],[138, 185]⟩,
⟨[7, 1, 8, 3, 4, 11, 1],[9, 15, 6, 13, 0, 16, 2, 9],[13, 141, 187, 198]⟩,
⟨[7, 1, 2, 3, 10, 5, 6, 13, 0, 1],[9, 15, 4, 11, 4],[144]⟩,
⟨[7, 1, 2, 3, 10, 5, 6, 13, 0, 1],[9, 15, 4, 11, 9],[147]⟩,
⟨[7, 1, 8, 3, 10, 5, 6, 13, 0, 1],[9, 15, 4, 11, 2, 9],[142]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 11, 3],[143]⟩,
⟨[7, 1, 8, 3, 10, 5, 6, 13, 1],[9, 15, 4, 14, 0, 16, 2, 9],[13, 53, 198]⟩,
⟨[7, 1, 8, 3, 4, 11, 7],[9, 15, 6, 13, 0, 16, 2, 9],[13, 145, 187, 198]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 11, 8, 2, 3],[146]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 10, 4],[50]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 11, 10, 4],[148]⟩,
⟨[7, 1, 8, 3, 10, 5, 6, 13, 0, 1],[9, 15, 4, 12, 16, 2, 9],[51, 198]⟩,
⟨[7, 1, 8, 3, 10, 5, 6, 13, 0, 1],[9, 15, 4, 11, 12, 16, 2, 9],[149, 198]⟩,
⟨[7, 1, 8, 3, 10, 5, 6, 14, 1],[9, 15, 4, 11, 13, 0, 16, 2, 9],[13, 150, 198]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 2, 3],[44]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 9],[49]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 8, 3],[48]⟩,
⟨[7, 1, 16, 7],[9, 3, 10, 3],[129]⟩,
⟨[7, 1, 16, 7],[9, 3, 10, 9],[133]⟩,
⟨[7, 1, 8, 3, 4, 5, 6, 13, 0, 1],[9, 15, 12, 16, 2, 9],[192, 198]⟩,
⟨[7, 1, 8, 3, 10, 5, 1],[9, 15, 4, 11, 6, 13, 0, 16, 2, 9],[13, 57, 198]⟩,
⟨[7, 2, 3, 10, 5, 16, 7],[9, 15, 4, 11, 6, 13, 1, 8, 12, 6],[69, 107]⟩,
⟨[7, 1, 16, 7],[9, 15, 4, 5, 15],[68]⟩,
⟨[7, 1, 16, 7],[9, 3, 10, 5, 10],[64]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 4],[60]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 2, 3],[58]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 3],[59]⟩,
⟨[7, 2, 3, 10, 5, 7],[9, 15, 4, 11, 6, 13, 1, 8, 12, 6],[61, 107]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 8, 3],[62]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 11, 5],[65]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 5, 9],[63]⟩,
⟨[7, 2, 3, 10, 5, 14, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 12, 6],[67, 107]⟩,
⟨[7, 2, 3, 10, 5, 13, 0, 7],[9, 15, 4, 11, 6, 14, 1, 8, 12, 6],[66, 107]⟩,
⟨[7, 2, 3, 5, 12, 0, 7],[9, 15, 4, 11, 6, 13, 1, 8, 10, 4],[31, 105]⟩,
⟨[7, 2, 3, 14, 0, 7],[9, 15, 4, 5, 6, 13, 1, 8, 10, 4],[39, 105]⟩,
⟨[7, 2, 3, 12, 0, 7],[9, 15, 4, 5, 6, 13, 1, 8, 10, 4],[37, 105]⟩,
⟨[7, 1, 8, 3, 6, 13, 0, 1],[9, 15, 4, 5, 12, 16, 2, 9],[32, 198]⟩,
⟨[7, 2, 3, 4, 11, 6, 14, 0, 7],[9, 15, 13, 1, 8, 10, 5, 12, 16, 8],[105, 193]⟩,
⟨[7, 1, 8, 3, 4, 6, 13, 0, 1],[9, 15, 11, 5, 12, 16, 2, 9],[46, 191, 198]⟩,
⟨[7, 1, 2, 3, 10, 5, 6, 13, 0, 1],[9, 15, 4, 15],[54]⟩,
⟨[7, 1, 16, 7],[9, 3, 4, 3],[45]⟩,
⟨[7, 1, 8, 3, 4, 1],[9, 15, 11, 5, 12, 16, 2, 9],[43, 191, 198]⟩,
⟨[7, 2, 3, 4, 7],[9, 15, 11, 5, 12, 0, 1, 8, 10, 5],[47, 105, 191]⟩,
⟨[7, 1, 8, 3, 4, 11, 6, 13, 0, 1],[9, 15, 10, 5, 12, 16, 2, 9],[190, 198]⟩,
⟨[7, 1, 2, 3, 4, 5, 6, 13, 0, 1],[9, 15, 9],[189]⟩,
⟨[7, 1, 16, 7],[9, 15, 8, 2, 9],[188]⟩,
⟨[7, 2, 3, 4, 11, 14, 0, 7],[9, 15, 6, 13, 1, 8, 10, 5, 6],[105, 151, 187]⟩,
⟨[7, 1, 8, 3, 10, 5, 6, 13, 0, 1],[9, 15, 4, 11, 16, 2, 9],[153, 198]⟩,
⟨[7, 1, 2, 3, 10, 5, 6, 13, 0, 1],[9, 15, 4, 11, 15],[152]⟩,
⟨[7, 2, 3, 4, 13, 0, 7],[9, 15, 11, 5, 6, 14, 1, 8, 10, 5],[52, 105, 191]⟩,
⟨[7, 1, 8, 3, 10, 5, 6, 13, 0, 1],[9, 15, 4, 16, 2, 9],[55, 198]⟩,
⟨[7, 2, 3, 4, 7],[9, 15, 11, 5, 12, 0, 1, 8, 5],[47, 101, 191]⟩,
⟨[7, 2, 3, 4, 13, 0, 7],[9, 15, 11, 5, 6, 14, 1, 8, 5],[52, 101, 191]⟩,
⟨[7, 2, 3, 10, 7],[9, 15, 4, 5, 12, 0, 1, 8, 5],[101, 131]⟩,
⟨[7, 2, 3, 4, 11, 6, 14, 0, 7],[9, 15, 13, 1, 8, 5, 12, 16, 8],[101, 193]⟩,
⟨[7, 2, 3, 4, 11, 14, 0, 7],[9, 15, 6, 13, 1, 8, 5, 6],[101, 151, 187]⟩]

private def bits30729 (M : List (List Nat)) (k : Nat) : Bool :=
  let e := edges.getD k (0,0)
  decide (e.2 ∈ M.getD e.1 [])

private theorem bitEq30729 (M : List (List Nat)) (k : Nat) (_hk : k < 210) :
    bits30729 M k = true ↔
      (edges.getD k (0,0)).2 ∈ M.getD (edges.getD k (0,0)).1 [] := by
  simp only [bits30729, decide_eq_true_eq]

private def groupOK (g : Group30729) : Bool :=
  decide (g.v < 17) &&
    (List.range 17).all (fun w => if w ≠ g.v ∧ w ≠ g.a ∧ w ≠ g.b then
      g.indices.any (fun k => decide (k < 210 ∧ edges.getD k (0,0) = (g.v,w)))
    else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem groupsOK : gs.all groupOK = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem groupsER : gs.map Group30729.indices = ER := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rowsHit (M : List (List Nat))
    (hm : ∀ v : Nat, v < 17 →
      (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ER.all (fun r => r.any (bits30729 M)) = true := by
  rw [← groupsER]
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
  have good := List.all_eq_true.mp groupsOK g hg
  simp only [groupOK, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨w, hw, hlt, hv, ha, hb⟩ := row_has_extra _ g.v g.a g.b (hm g.v good.1).2 (hm g.v good.1).1
  have hrow := List.all_eq_true.mp good.2 w (List.mem_range.mpr hlt)
  rw [if_pos ⟨hv,ha,hb⟩] at hrow
  obtain ⟨k,hk,hval⟩ := List.any_eq_true.mp hrow
  have hp := of_decide_eq_true hval
  refine List.any_eq_true.mpr ⟨k,hk,(bitEq30729 M k hp.1).mpr ?_⟩
  rw [hp.2]
  exact hw

private def canUse (t : List Nat) (u w : Nat) : Bool :=
  decide (w ∈ baseN.getD u []) ||
    t.any (fun i => decide (i < 210 ∧ edges.getD i (0,0) = (u,w)))

private def succOK (t P : List Nat) : Bool :=
  P.all (fun u => P.any (fun w => canUse t u w))

private def certOK (c : Cert30729) : Bool :=
  decide (7 ∈ c.p) && (decide (9 ∈ c.q) &&
    (succOK c.inds c.p && (succOK c.inds c.q &&
      c.p.all (fun u => decide (u ∉ c.q)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certsOK : cs.all certOK = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certsTS : cs.map Cert30729.inds = TS := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem succ_sound (M : List (List Nat)) (t P : List Nat)
    (base : ∀ u w : Nat, w ∈ baseN.getD u [] → w ∈ M.getD u [])
    (hit : t.all (bits30729 M) = true) (cert : succOK t P = true) :
    ∀ u ∈ P, ∃ w ∈ P, w ∈ M.getD u [] := by
  intro u hu
  obtain ⟨w,hw,huw⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert u hu)
  refine ⟨w,hw,?_⟩
  simp only [canUse, Bool.or_eq_true, decide_eq_true_eq] at huw
  rcases huw with hB | he
  · exact base u w hB
  · obtain ⟨k,hk,hkw⟩ := List.any_eq_true.mp he
    have hg := of_decide_eq_true hkw
    have hp := (bitEq30729 M k hg.1).mp (List.all_eq_true.mp hit k hk)
    rw [hg.2] at hp
    exact hp

end PEqualNP.Outside.L_lib_30729

open PEqualNP.Outside.L_lib_30729 in
open PEqualNP.Outside.L_lib_30729.K30729 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_30729 :
  let N : List (List Nat) :=
    [[1, 7], [2, 8, 16], [3, 9], [4, 10], [5, 11], [6, 12], [13, 14],
     [1, 2], [2, 3], [3, 15], [4, 5], [5, 6], [0, 6, 16], [0, 1], [0, 1],
     [4, 7], [7, 8]]
  ∀ M : List (List Nat), M.length = 17 →
    (∀ v : Nat, v < 17 →
      (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 9 ∧
      (∀ i : Nat, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : Nat, p i ≠ q j) := by
  dsimp only
  intro M hlen hM
  have hb : ∀ u w : Nat, w ∈ baseN.getD u [] → w ∈ M.getD u [] := by
    intro u w hw
    by_cases h : u < 17
    · exact (hM u h).1 w hw
    · have h' : baseN[u]? = none := List.getElem?_eq_none (by exact Nat.le_of_not_gt h)
      simp [List.getD_eq_getElem?_getD, h'] at hw
  have hh := trustedCover30729 (bits30729 M) (rowsHit M (fun v hv => (hM v hv).2))
  rw [← certsTS] at hh
  obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp hh
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  have good := List.all_eq_true.mp certsOK c hc
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at good
  exact two_of_sink_free M c.p c.q 7 9 good.1 good.2.1
    (succ_sound M c.inds c.p hb hit good.2.2.1)
    (succ_sound M c.inds c.q hb hit good.2.2.2.1)
    (fun u hu => of_decide_eq_true (List.all_eq_true.mp good.2.2.2.2 u hu))


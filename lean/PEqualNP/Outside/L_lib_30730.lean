import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_30730
private def ER : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], [56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69], [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83], [84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97], [98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111], [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125], [126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139], [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153], [154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167], [168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181], [182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195], [196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209], [210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223], [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237]]
private def TS : List (List Nat) := [[182], [56], [43], [170], [15], [42, 225], [45], [172], [174], [176], [17], [0, 183], [184], [18, 185], [186], [187], [188, 211], [189], [190, 211], [191], [193, 211], [194], [195], [1, 225], [1, 224], [183, 226], [193, 226], [220, 227], [168, 193], [210, 227], [177, 193, 197], [207], [180, 193, 197], [175, 193, 197], [173, 193, 197], [178], [169, 193, 197], [171, 193, 197], [179], [181, 193, 197], [193, 196], [193, 198], [200], [140, 193], [150], [126, 227], [193, 237], [193, 224], [98, 222], [106, 222], [111, 222], [108, 222], [193, 220], [193, 218], [193, 210, 225], [193, 213], [102, 222], [104, 193], [193, 219], [193, 216], [193, 215], [193, 217], [210, 234], [193, 228], [210, 233], [210, 235], [210, 231], [193, 232], [210, 229], [193, 230], [210, 236], [214, 229], [153, 193], [148], [142, 193], [144], [136, 193], [129, 193], [71, 214], [78, 214], [61], [145, 193, 206], [151], [146], [204], [193, 209], [108, 193, 203], [193, 205], [202], [58], [68], [63], [65], [69], [141, 193, 206], [154, 193, 223], [167, 193], [158, 223], [161, 193], [155, 193], [159, 193], [156, 193, 223], [166, 223], [157, 193], [162, 223], [165, 223], [164, 223], [163, 193], [160, 223], [162, 221], [160, 193], [127, 193], [46, 76], [18, 193, 199], [25], [20, 193, 199], [21], [27, 193, 199], [23], [22, 193, 199], [49], [55, 222], [47], [50, 222], [52], [16, 193, 199], [24], [19], [26, 193, 199], [14, 193, 199], [143, 193, 206], [149, 193, 206], [109, 193, 203], [100, 222], [110, 193, 203], [98, 214], [102, 193, 203], [98, 221], [98, 193, 225], [212, 233], [212, 231], [212, 227], [212, 234], [212, 236], [212, 235], [212, 229], [101, 193], [111, 193, 212], [106, 193, 212], [105, 193], [100, 193, 203], [99, 193], [107, 193], [103, 193], [193, 208], [132, 193], [131, 193], [139, 154, 193], [126, 193, 225], [133, 193], [73, 214], [48, 201], [55, 214], [46, 201], [50, 214], [44, 214], [54, 201], [51], [53], [42, 227], [214, 234], [221, 231], [193, 231], [110, 130], [102, 221], [166, 221], [139, 165], [139, 158], [139, 156, 193], [164, 221], [139, 166], [139, 164], [126, 236], [126, 235], [126, 233], [193, 234], [193, 229], [106, 214], [111, 214], [147, 193, 206], [152, 193, 206], [106, 221], [109, 227], [110, 137], [110, 135, 227], [100, 227], [70, 227], [81, 227], [77, 227], [73, 227], [75, 227], [71, 227], [72, 227], [79, 227], [111, 221], [109, 221], [55, 212], [50, 212], [44, 201], [42, 236], [109, 235], [109, 201, 233], [221, 233], [188, 230], [190, 230], [192, 230], [183, 230], [192, 237], [190, 237], [183, 237], [188, 237], [183, 228], [183, 232], [183, 215], [183, 218], [183, 219], [183, 217], [183, 213], [183, 216], [134, 183], [129, 183], [42, 128], [132, 183], [131, 183], [133, 183], [138, 183], [157, 183], [163, 183], [167, 183], [161, 183], [159, 183], [160, 221], [190, 224], [190, 228], [190, 232], [190, 226], [220, 235], [188, 226], [192, 226], [26, 185], [27, 185], [20, 185], [16, 185], [22, 185], [110, 135, 235], [136, 235], [127, 235], [79, 235], [77, 235], [81, 235], [71, 235], [73, 235], [72, 235], [78, 221], [75, 235], [42, 235], [46, 80], [70, 235], [103, 235], [100, 235], [107, 235], [99, 235], [105, 235], [98, 235], [54, 135], [48, 108], [44, 235], [50, 223], [55, 108], [211, 235], [78, 223, 235], [192, 218], [155, 188], [108, 218], [104, 188], [190, 218], [106, 218], [111, 218], [132, 188], [110, 134], [110, 138], [192, 216], [192, 222], [190, 216], [188, 216], [183, 222], [190, 222], [190, 203], [161, 190], [132, 190], [221, 229], [221, 234], [188, 232], [208, 221], [127, 188], [136, 188], [129, 188], [131, 188], [110, 135, 188], [133, 188], [126, 188, 225], [188, 224], [188, 228], [221, 236], [159, 188], [156, 188, 223], [161, 188], [154, 188, 223], [163, 188], [167, 188], [157, 188], [188, 234], [188, 229], [126, 231], [139, 154, 188], [160, 188], [139, 156, 188], [139, 162], [102, 218], [98, 218], [100, 218], [188, 213], [188, 220], [188, 215], [188, 217], [188, 219], [79, 214], [46, 74], [75, 214], [72, 214], [81, 214], [77, 214], [70, 214], [48, 102], [54, 130], [54, 128], [188, 210, 225], [100, 221], [105, 221], [109, 214], [192, 228], [192, 213], [192, 215], [192, 217], [192, 219], [110, 128, 188], [60, 158, 221], [62, 221], [50, 221], [77, 221], [71, 221], [73, 221], [81, 221], [79, 221], [72, 221], [75, 221], [70, 221], [44, 221], [109, 188], [100, 214], [105, 214], [190, 196, 225], [131, 190], [133, 190], [136, 190], [129, 190], [127, 190], [190, 217], [190, 219], [190, 215], [190, 213], [156, 190, 223], [163, 190], [157, 190], [154, 190, 223], [159, 190], [155, 190], [167, 190], [190, 220], [190, 210, 225], [57, 221], [66, 221], [59, 221], [64, 221], [54, 137], [104, 190], [104, 192], [104, 183], [46, 83], [2, 183], [8, 212], [13, 212], [10, 225], [12, 183], [6, 183], [5, 225], [11, 225], [4, 183], [3, 225], [9, 225], [7, 225], [3, 224], [10, 224], [11, 224], [7, 224], [5, 224], [9, 224], [55, 128], [48, 110], [14, 185], [192, 232], [134, 192], [54, 139], [132, 192], [48, 111], [138, 192], [55, 154], [3, 235], [5, 235], [11, 235], [10, 155], [55, 156], [1, 155], [9, 235], [7, 235], [13, 183], [183, 236], [183, 233], [183, 231], [183, 234], [183, 229], [3, 227], [9, 227], [7, 227], [5, 227], [11, 227], [44, 227], [98, 227], [103, 227], [105, 227], [107, 227], [99, 227], [78, 223, 227], [136, 227], [127, 227], [211, 227], [105, 188], [103, 188], [107, 188], [99, 188], [101, 188], [42, 214], [54, 108], [54, 102], [129, 192], [133, 192], [101, 192], [163, 192], [167, 192], [159, 192], [157, 192], [161, 192], [67, 198], [192, 233], [192, 231], [48, 106], [101, 183], [8, 183], [12, 192], [6, 192], [2, 192], [4, 192], [0, 192], [190, 199], [46, 82], [126, 190, 225], [131, 192], [13, 192], [8, 192], [110, 135, 193], [6, 188], [2, 188], [0, 188], [12, 188], [4, 188], [107, 190], [103, 190], [101, 190], [99, 190], [12, 190], [4, 190], [0, 190], [6, 190], [2, 190], [110, 135, 165], [158, 190, 209], [190, 197], [190, 206], [190, 201], [158, 205], [192, 236], [192, 234], [192, 229]]
namespace R
abbrev C := List Nat
abbrev F := Array C
def flip (l : Nat) : Nat := if l % 2 = 0 then l+1 else l-1
def v (b : Nat → Bool) (l : Nat) := if l % 2 = 0 then b (l/2) else ! b (l/2)
abbrev Sat (b : Nat → Bool) (c : C) := c.any (v b) = true
def Model (b : Nat → Bool) (f : F) : Prop := ∀ (i : Nat) c, f[i]? = some c → Sat b c
theorem flipv (b : Nat → Bool) (l : Nat) : v b (flip l) = !v b l := by
  unfold flip v
  split <;> rename_i h
  · have a : (l+1)/2=l/2 := by omega
    have d : (l+1)%2=1 := by omega
    simp [a,d,h]
  · have a : (l-1)/2=l/2 := by omega
    have d : (l-1)%2=0 := by omega
    simp [a,d,h]
def prune (A c : C) : C := c.filter (fun l => !A.contains (flip l))
theorem pruneSat (b : Nat → Bool) {A c : C}
    (hA : ∀ l ∈ A, v b l = true) (hc : Sat b c) : Sat b (prune A c) := by
  obtain ⟨l,hl,hr⟩ := List.any_eq_true.mp hc
  apply List.any_eq_true.mpr
  refine ⟨l,List.mem_filter.mpr ⟨hl,?_⟩,hr⟩
  cases h : A.contains (flip l)
  · rfl
  · have hf := hA _ (List.contains_iff_mem.mp h)
    simp [flipv, hr] at hf
def propRun (f : F) (A : C) : List Nat → Bool
  | [] => false
  | i::is =>
    match f[i]? with
    | none => false
    | some c =>
      match prune A c with
      | [] => true
      | [l] => propRun f (l::A) is
      | _ => false
theorem propSound (b : Nat → Bool) (f : F) (m : Model b f)
    (A : C) (hA : ∀ l ∈ A, v b l = true) (hs : List Nat)
    (h : propRun f A hs = true) : False := by
  induction hs generalizing A with
  | nil => simp [propRun] at h
  | cons i is ih =>
    cases he : f[i]? with
    | none => simp [propRun, he] at h
    | some c =>
      have s := pruneSat b hA (m i c he)
      cases hp : prune A c with
      | nil => simp [hp, Sat] at s
      | cons l ls =>
        cases ls with
        | cons z zs => simp [propRun, he, hp] at h
        | nil =>
          have hl : v b l = true := by simpa [hp, Sat] using s
          apply ih (l::A) _ (by simpa [propRun,he,hp] using h)
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl
          · exact hA _ hx
theorem rup (b : Nat → Bool) (f : F) (m : Model b f) (c : C) (hs : List Nat)
    (h : propRun f (c.map flip) hs = true) : Sat b c := by
  by_contra hn
  apply propSound b f m (c.map flip) _ hs h
  intro l hl
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  have hx' : v b x = false := by
    cases ex : v b x
    · rfl
    · exact False.elim (hn (List.any_eq_true.mpr ⟨x,hx,ex⟩))
  simp [flipv,hx']
theorem add (b : Nat → Bool) (f : F) (m : Model b f) (c : C)
    (h : Sat b c) : Model b (f.push c) := by
  intro i x hx
  rw [Array.getElem?_push] at hx
  split at hx
  · cases Option.some.inj hx
    exact h
  · exact m _ _ hx
theorem vp (b : Nat → Bool) (x : Nat) : v b (2*x) = b x := by
  have h : (2*x) % 2 = 0 := by omega
  have h' : (2*x) / 2 = x := by omega
  simp [v,h,h']
theorem vn (b : Nat → Bool) (x : Nat) : v b (2*x+1) = !(b x) := by
  have h : (2*x+1) % 2 = 1 := by omega
  have h' : (2*x+1) / 2 = x := by omega
  simp [v,h,h']
end R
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
open R in
private theorem initial (b : Nat → Bool) (hb : ER.all (fun r => r.any b) = true)
    (ht : TS.any (fun r => r.all b) ≠ true) :
    Model b ((ER.map (List.map (fun x => 2*x)) ++ TS.map (List.map (fun x => 2*x+1))).toArray) := by
  intro i c hi
  have hc : c ∈ ER.map (List.map (fun x => 2*x)) ++ TS.map (List.map (fun x => 2*x+1)) := by
    exact List.mem_of_getElem? (by simpa using hi)
  rcases List.mem_append.mp hc with he | he
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    simpa [R.Sat, List.any_map, Function.comp_def, R.vp] using List.all_eq_true.mp hb r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    have hh : r.all b ≠ true := fun h => ht (List.any_eq_true.mpr ⟨r,hr,h⟩)
    simpa [R.Sat, List.any_map, Function.comp_def, R.vn] using anyNeg b r hh
private def baseF : R.F :=
  (ER.map (List.map (fun x => 2*x)) ++ TS.map (List.map (fun x => 2*x+1))).toArray
private def f1 : R.F := baseF.push [367, 2, 6, 10, 14, 18, 20, 22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step1 : R.propRun baseF (List.map R.flip [367, 2, 6, 10, 14, 18, 20, 22]) [28, 416, 420, 421, 424, 452, 494, 0] = true := by decide
private def f2 : R.F := f1.push [371]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step2 : R.propRun f1 (List.map R.flip [371]) [21, 27, 30, 131, 133, 135, 143, 144, 266, 267, 268, 269, 270, 436, 1] = true := by decide
private def f3 : R.F := f2.push [449, 384, 366]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step3 : R.propRun f2 (List.map R.flip [449, 384, 366]) [17, 29, 31, 32, 34, 36, 38, 39, 64, 259, 328, 531, 13] = true := by decide
private def f4 : R.F := f3.push [395, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step4 : R.propRun f3 (List.map R.flip [395, 387]) [20, 24, 25, 26, 45, 47, 49, 50, 51, 52, 53, 54, 55, 56, 12] = true := by decide
private def f5 : R.F := f4.push [253, 387, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step5 : R.propRun f4 (List.map R.flip [253, 387, 448]) [43, 62, 63, 80, 84, 86, 175, 189, 199, 200, 201, 202, 203, 16] = true := by decide
private def f6 : R.F := f5.push [445, 220, 202, 198, 206, 208, 210, 218, 214]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step6 : R.propRun f5 (List.map R.flip [445, 220, 202, 198, 206, 208, 210, 218, 214]) [65, 66, 67, 68, 73, 150, 7] = true := by decide
private def f7 : R.F := f6.push [213, 446, 426, 422, 430, 432, 434, 424, 438, 440, 420]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step7 : R.propRun f6 (List.map R.flip [213, 446, 426, 422, 430, 432, 434, 424, 438, 440, 420]) [66, 204, 208, 303, 15] = true := by decide
private def f8 : R.F := f7.push [93, 156, 146, 142, 150, 140, 154, 144, 158, 162]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step8 : R.propRun f7 (List.map R.flip [93, 156, 146, 142, 150, 140, 154, 144, 158, 162]) [129, 283, 354, 415, 501, 5] = true := by decide
private def f9 : R.F := f8.push [217, 100, 84, 88, 92]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step9 : R.propRun f8 (List.map R.flip [217, 100, 84, 88, 92]) [19, 23, 137, 139, 141, 184, 185, 292, 295, 479, 3] = true := by decide
private def f10 : R.F := f9.push [109, 222, 258, 252, 262, 264, 266, 272, 254, 198, 202, 200, 206, 208, 210, 196, 214, 212, 218]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step10 : R.propRun f9 (List.map R.flip [109, 222, 258, 252, 262, 264, 266, 272, 254, 198, 202, 200, 206, 208, 210, 196, 214, 212, 218]) [291, 361, 362, 411, 439, 479, 480, 7, 306, 307, 9] = true := by decide
private def f11 : R.F := f10.push [429, 198, 202, 254, 206, 208, 272, 266, 214, 264, 262, 252, 258]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step11 : R.propRun f10 (List.map R.flip [429, 198, 202, 254, 206, 208, 272, 266, 214, 264, 262, 252, 258]) [19, 23, 95, 96, 137, 139, 141, 152, 177, 179, 181, 182, 184, 185, 204, 205, 353, 355, 356, 357, 358, 359, 366, 386, 387, 478, 537, 538, 539, 3, 360, 435, 7] = true := by decide
private def f12 : R.F := f11.push [413, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step12 : R.propRun f11 (List.map R.flip [413, 387]) [60, 61, 89, 90, 91, 92, 98, 99, 100, 111, 147, 148, 206, 207, 10] = true := by decide
private def f13 : R.F := f12.push [421, 387, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step13 : R.propRun f12 (List.map R.flip [421, 387, 448]) [43, 46, 63, 71, 79, 80, 81, 82, 83, 84, 85, 86, 87, 16] = true := by decide
private def f14 : R.F := f13.push [447, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step14 : R.propRun f13 (List.map R.flip [447, 387]) [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 11] = true := by decide
private def f15 : R.F := f14.push [218, 222, 202, 206, 208, 210, 220, 214, 198, 216, 424, 426, 422, 430, 432, 434, 436, 438, 440, 428, 420, 446]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step15 : R.propRun f14 (List.map R.flip [218, 222, 202, 206, 208, 210, 220, 214, 198, 216, 424, 426, 422, 430, 432, 434, 436, 438, 440, 428, 420, 446]) [535, 536, 15, 154, 191, 364, 7] = true := by decide
private def f16 : R.F := f15.push [219, 92, 108, 448, 398, 424, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step16 : R.propRun f15 (List.map R.flip [219, 92, 108, 448, 398, 424, 387]) [19, 23, 37, 43, 48, 57, 58, 59, 63, 69, 70, 72, 75, 76, 77, 78, 80, 84, 86, 101, 102, 104, 105, 137, 139, 141, 149, 171, 184, 185, 189, 202, 203, 209, 222, 227, 366, 533, 541, 542, 543, 14, 15, 138, 140, 178, 225, 228, 3, 22, 226, 16] = true := by decide
private def f17 : R.F := f16.push [279, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step17 : R.propRun f16 (List.map R.flip [279, 387]) [113, 115, 116, 117, 120, 124, 127, 174, 193, 194, 195, 197, 198, 344, 11] = true := by decide
private def f18 : R.F := f17.push [218, 445, 252, 387, 212, 398]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step18 : R.propRun f17 (List.map R.flip [218, 445, 252, 387, 212, 398]) [19, 23, 48, 57, 58, 59, 65, 67, 74, 93, 94, 101, 102, 104, 105, 128, 137, 138, 139, 140, 141, 150, 163, 166, 168, 169, 170, 171, 172, 173, 176, 184, 185, 533, 535, 539, 541, 546, 151, 190, 210, 306, 307, 435, 506, 9, 14, 180, 225, 248, 3] = true := by decide
private def f19 : R.F := f18.push [219, 398, 448, 424, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step19 : R.propRun f18 (List.map R.flip [219, 398, 448, 424, 387]) [48, 57, 58, 59, 101, 102, 104, 105, 149, 171, 533, 541, 14, 180, 183, 545] = true := by decide
private def f20 : R.F := f19.push [84, 96, 387, 218, 222, 424, 420, 100, 88, 92, 108, 252]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step20 : R.propRun f19 (List.map R.flip [84, 96, 387, 218, 222, 424, 420, 100, 88, 92, 108, 252]) [19, 23, 37, 69, 70, 72, 74, 75, 76, 77, 78, 93, 94, 128, 137, 139, 141, 163, 166, 168, 169, 170, 172, 173, 176, 184, 185, 538, 540, 543, 544, 546, 3, 190, 210, 306, 307, 434, 506, 9] = true := by decide
private def f21 : R.F := f20.push [85, 452, 448, 456, 458, 460, 462, 464, 466, 468, 474]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step21 : R.propRun f20 (List.map R.flip [85, 452, 448, 456, 458, 460, 462, 464, 466, 468, 474]) [22, 186, 226, 282, 16] = true := by decide
private def f22 : R.F := f21.push [387, 424, 55]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step22 : R.propRun f21 (List.map R.flip [387, 424, 55]) [37, 43, 63, 64, 69, 70, 72, 74, 75, 76, 77, 78, 80, 84, 86, 93, 94, 128, 134, 163, 166, 168, 169, 170, 172, 173, 176, 189, 202, 203, 534, 540, 542, 543, 548, 536, 547, 15, 154, 221, 229, 280, 364, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 537, 539, 550, 538, 544, 549, 435] = true := by decide
private def f23 : R.F := f22.push [437, 208, 220, 218, 206, 198, 210, 204, 214, 212, 202, 222, 216]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step23 : R.propRun f22 (List.map R.flip [437, 208, 220, 218, 206, 198, 210, 204, 214, 212, 202, 222, 216]) [346, 347, 7] = true := by decide
private def f24 : R.F := f23.push [423, 384, 366]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step24 : R.propRun f23 (List.map R.flip [423, 384, 366]) [17, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 531, 13] = true := by decide
private def f25 : R.F := f24.push [439]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step25 : R.propRun f24 (List.map R.flip [439]) [17, 29, 31, 32, 34, 36, 38, 39, 75, 242, 352, 371, 395, 531, 13] = true := by decide
private def f26 : R.F := f25.push [421, 377, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step26 : R.propRun f25 (List.map R.flip [421, 377, 448]) [46, 79, 81, 82, 83, 85, 87, 230, 237, 264, 319, 329, 363, 16] = true := by decide
private def f27 : R.F := f26.push [447, 377]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step27 : R.propRun f26 (List.map R.flip [447, 377]) [114, 119, 121, 122, 123, 125, 299, 331, 332, 333, 334, 335, 336, 337, 11] = true := by decide
private def f28 : R.F := f27.push [455, 434, 220, 422, 218, 214, 210, 206, 198, 202, 208, 436, 222, 216, 426, 430, 440, 432, 420, 446, 272, 266, 264, 262, 254, 258]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step28 : R.propRun f27 (List.map R.flip [455, 434, 220, 422, 218, 214, 210, 206, 198, 202, 208, 436, 222, 216, 426, 430, 440, 432, 420, 446, 272, 266, 264, 262, 254, 258]) [62, 158, 540, 544, 554] = true := by decide
private def f29 : R.F := f28.push [425, 24, 4, 0, 12, 8, 448, 474, 452, 456, 460, 464]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step29 : R.propRun f28 (List.map R.flip [425, 24, 4, 0, 12, 8, 448, 474, 452, 456, 460, 464]) [156, 157, 158, 159, 160, 161, 162, 417, 418, 16, 40, 419, 422, 423, 425, 426, 427, 0] = true := by decide
private def f30 : R.F := f29.push [429, 198, 92, 216, 220, 218, 206, 108, 210, 214, 212, 202, 222, 208]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step30 : R.propRun f29 (List.map R.flip [429, 198, 92, 216, 220, 218, 206, 108, 210, 214, 212, 202, 222, 208]) [19, 23, 137, 139, 141, 152, 179, 181, 182, 184, 185, 386, 478, 3, 7, 360] = true := by decide
private def f31 : R.F := f30.push [377, 448, 220, 422, 218, 214, 210, 206, 198, 202, 208, 436, 222, 428, 424, 446, 216]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step31 : R.propRun f30 (List.map R.flip [377, 448, 220, 422, 218, 214, 210, 206, 198, 202, 208, 436, 222, 428, 424, 446, 216]) [311, 348, 349, 350, 351, 352, 544, 555] = true := by decide
private def f32 : R.F := f31.push [427]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step32 : R.propRun f31 (List.map R.flip [427]) [17, 29, 31, 32, 34, 36, 38, 39, 72, 244, 348, 368, 397, 531, 13] = true := by decide
private def f33 : R.F := f32.push [435]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step33 : R.propRun f32 (List.map R.flip [435]) [17, 29, 31, 32, 34, 36, 38, 39, 78, 243, 351, 370, 394, 531, 13] = true := by decide
private def f34 : R.F := f33.push [447, 381]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step34 : R.propRun f33 (List.map R.flip [447, 381]) [114, 119, 121, 122, 123, 125, 315, 398, 399, 400, 401, 402, 403, 404, 11] = true := by decide
private def f35 : R.F := f34.push [253, 458, 381, 448, 468]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step35 : R.propRun f34 (List.map R.flip [253, 458, 381, 448, 468]) [62, 199, 200, 201, 231, 235, 260, 261, 262, 340, 502, 16] = true := by decide
private def f36 : R.F := f35.push [317, 392, 381, 443]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step36 : R.propRun f35 (List.map R.flip [317, 392, 381, 443]) [18, 48, 59, 97, 101, 105, 106, 107, 108, 109, 110, 314, 320, 373, 374, 407, 408, 409, 410, 500, 522, 523, 524, 525, 526, 4, 14, 489] = true := by decide
private def f37 : R.F := f36.push [331, 252, 258, 262, 264, 266, 254, 256, 272, 221]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step37 : R.propRun f36 (List.map R.flip [331, 252, 258, 262, 264, 266, 254, 256, 272, 221]) [190, 193, 210, 306, 307, 521, 9] = true := by decide
private def f38 : R.F := f37.push [420, 448, 381, 428, 422]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step38 : R.propRun f37 (List.map R.flip [420, 448, 381, 428, 422]) [19, 23, 137, 139, 141, 184, 185, 231, 235, 260, 261, 262, 302, 310, 313, 315, 316, 389, 390, 391, 392, 393, 394, 395, 396, 397, 399, 400, 402, 403, 404, 405, 412, 512, 513, 514, 515, 516, 517, 518, 519, 520, 558, 563, 15, 126, 154, 188, 192, 196, 208, 221, 222, 229, 258, 280, 317, 318, 330, 364, 365, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 537, 550, 564, 538, 539, 544, 190, 210, 306, 307, 435, 3, 434, 443, 448, 566, 11, 194, 565, 9, 211, 271, 388, 16] = true := by decide
private def f39 : R.F := f38.push [384, 366, 376, 428, 386]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step39 : R.propRun f38 (List.map R.flip [384, 366, 376, 428, 386]) [17, 29, 31, 32, 34, 36, 38, 39, 531, 532, 553, 13, 231, 235, 260, 261, 262, 567, 46, 79, 81, 82, 83, 85, 87, 406, 16] = true := by decide
private def f40 : R.F := f39.push [381, 472, 428, 458, 468, 462, 466]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step40 : R.propRun f39 (List.map R.flip [381, 472, 428, 458, 468, 462, 466]) [35, 231, 235, 259, 260, 261, 262, 567, 46, 82, 406, 16] = true := by decide
private def f41 : R.F := f40.push [451, 24, 26, 4, 16, 0, 12, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step41 : R.propRun f40 (List.map R.flip [451, 24, 26, 4, 16, 0, 12, 8]) [40, 419, 422, 423, 425, 426, 427, 0] = true := by decide
private def f42 : R.F := f41.push [421, 448, 450, 474, 452, 456, 460, 464]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step42 : R.propRun f41 (List.map R.flip [421, 448, 450, 474, 452, 456, 460, 464]) [46, 79, 81, 82, 83, 85, 87, 16] = true := by decide
private def f43 : R.F := f42.push [317, 92, 108, 96, 88, 84, 254, 258, 260, 262, 264, 266, 252, 270, 272, 274, 268, 276, 444, 428, 420, 432, 430, 440, 436, 422, 424]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step43 : R.propRun f42 (List.map R.flip [317, 92, 108, 96, 88, 84, 254, 258, 260, 262, 264, 266, 252, 270, 272, 274, 268, 276, 444, 428, 420, 432, 430, 440, 436, 422, 424]) [19, 23, 114, 137, 139, 141, 184, 185, 194, 554, 561, 562, 9, 15, 375, 434, 3] = true := by decide
private def f44 : R.F := f43.push [311, 14, 26, 4, 16, 0, 24, 12, 18, 10, 22, 6, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step44 : R.propRun f43 (List.map R.flip [311, 14, 26, 4, 16, 0, 24, 12, 18, 10, 22, 6, 8]) [447, 449, 0] = true := by decide
private def f45 : R.F := f44.push [446, 316, 314, 310, 318, 322, 326, 334, 258, 262, 264, 266, 254, 252, 272, 88, 108, 92, 84, 432, 214, 218, 206, 198, 202, 208, 436, 210, 428, 424, 422, 440, 430, 420, 444]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step45 : R.propRun f44 (List.map R.flip [446, 316, 314, 310, 318, 322, 326, 334, 258, 262, 264, 266, 254, 252, 272, 88, 108, 92, 84, 432, 214, 218, 206, 198, 202, 208, 436, 210, 428, 424, 422, 440, 430, 420, 444]) [19, 23, 137, 139, 141, 184, 185, 554, 561, 562, 15, 126, 192, 196, 221, 258, 375, 538, 544, 435, 3, 434, 443, 448, 566, 11] = true := by decide
private def f46 : R.F := f45.push [111, 316, 314, 310, 318, 320, 322, 324, 326, 328, 330, 332, 334]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step46 : R.propRun f45 (List.map R.flip [111, 316, 314, 310, 318, 320, 322, 324, 326, 328, 330, 332, 334]) [443, 448, 11] = true := by decide
private def f47 : R.F := f46.push [316, 92, 200, 218, 206, 198, 210, 214, 202, 208, 88, 108, 196, 84, 314, 310, 318, 322, 326, 334, 258, 262, 264, 266, 254, 252, 272, 432, 436, 428, 424, 422, 440, 430, 420, 444]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step47 : R.propRun f46 (List.map R.flip [316, 92, 200, 218, 206, 198, 210, 214, 202, 208, 88, 108, 196, 84, 314, 310, 318, 322, 326, 334, 258, 262, 264, 266, 254, 252, 272, 432, 436, 428, 424, 422, 440, 430, 420, 444]) [19, 23, 137, 139, 141, 184, 185, 574, 119, 121, 122, 123, 125, 294, 538, 575, 3, 360, 435, 441, 492, 7] = true := by decide
private def f48 : R.F := f47.push [92, 108, 84, 258, 262, 264, 266, 268, 276, 444, 428, 420, 432, 430, 436, 424, 471, 202, 208, 314, 310, 318, 322, 326, 334]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step48 : R.propRun f47 (List.map R.flip [92, 108, 84, 258, 262, 264, 266, 268, 276, 444, 428, 420, 432, 430, 436, 424, 471, 202, 208, 314, 310, 318, 322, 326, 334]) [200, 227, 263, 272, 273, 285, 286, 287, 288, 289, 290, 293, 296, 554, 561, 562, 576, 114, 15, 221, 375, 538, 544, 190, 210, 271, 435, 572] = true := by decide
private def f49 : R.F := f48.push [157, 471, 444, 420, 432, 430, 436, 424]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step49 : R.propRun f48 (List.map R.flip [157, 471, 444, 420, 432, 430, 436, 424]) [96, 263, 280, 296, 297, 554, 561, 562, 15] = true := by decide
private def f50 : R.F := f49.push [471, 258, 262, 264, 266, 268, 276, 8, 444, 428, 12, 432, 430, 436, 24, 202, 208, 314, 318, 322, 326, 334, 26, 4, 16, 0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step50 : R.propRun f49 (List.map R.flip [471, 258, 262, 264, 266, 268, 276, 8, 444, 428, 12, 432, 430, 436, 24, 202, 208, 314, 318, 322, 326, 334, 26, 4, 16, 0]) [82, 161, 200, 272, 273, 274, 275, 276, 277, 278, 279, 281, 282, 284, 444, 445, 446, 450, 451, 573, 578, 537, 577, 291, 361, 362, 411, 439, 9] = true := by decide
private def f51 : R.F := f50.push [449, 24, 26, 4, 16, 0, 12, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step51 : R.propRun f50 (List.map R.flip [449, 24, 26, 4, 16, 0, 12, 8]) [41, 428, 429, 430, 431, 432, 433, 0] = true := by decide
private def f52 : R.F := f51.push [109, 272, 258, 254, 262, 264, 266, 252, 268, 276]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step52 : R.propRun f51 (List.map R.flip [109, 272, 258, 254, 262, 264, 266, 252, 268, 276]) [291, 361, 362, 411, 439, 9] = true := by decide
private def f53 : R.F := f52.push [92, 84, 258, 262, 264, 266, 268, 276, 444, 428, 420, 432, 430, 436, 424, 455, 202, 208, 314, 310, 318, 322, 326, 334]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step53 : R.propRun f52 (List.map R.flip [92, 84, 258, 262, 264, 266, 268, 276, 444, 428, 420, 432, 430, 436, 424, 455, 202, 208, 314, 310, 318, 322, 326, 334]) [44, 62, 209, 212, 463, 464, 465, 466, 467, 468, 470, 471, 472, 554, 561, 562, 581, 576, 114, 15, 221, 375, 538, 544, 190, 210, 211, 435, 572] = true := by decide
private def f54 : R.F := f53.push [385, 428]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step54 : R.propRun f53 (List.map R.flip [385, 428]) [232, 234, 265, 298, 308, 309, 367, 368, 369, 370, 371, 413, 437, 438, 440, 442, 481, 482, 483, 484, 485, 486, 487, 488, 490, 491, 495, 496, 497, 498, 499, 503, 504, 505, 527, 528, 529, 570, 579, 580, 16, 44, 46, 158, 186, 213, 214, 215, 216, 217, 218, 219, 220, 458, 459, 460, 461, 462, 472, 573, 582, 537, 280, 469, 15] = true := by decide
private def f55 : R.F := f54.push [441, 428]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step55 : R.propRun f54 (List.map R.flip [441, 428]) [17, 29, 31, 32, 34, 36, 38, 39, 44, 69, 263, 349, 405, 531, 583, 13, 28, 42, 233, 236, 238, 239, 416, 420, 421, 424, 452, 453, 454, 455, 456, 457, 494, 570, 580, 16] = true := by decide
private def f56 : R.F := f55.push [367, 454, 470, 448, 450]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step56 : R.propRun f55 (List.map R.flip [367, 454, 470, 448, 450]) [42, 233, 236, 238, 239, 453, 454, 455, 456, 457, 16] = true := by decide
private def f57 : R.F := f56.push [454, 444, 470, 448, 428, 420, 432, 430, 450, 436, 424, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step57 : R.propRun f56 (List.map R.flip [454, 444, 470, 448, 428, 420, 432, 430, 450, 436, 424, 376]) [554, 561, 562, 583, 584, 585, 553, 568, 43, 63, 80, 84, 86, 189, 202, 203, 543, 15, 229, 330, 16] = true := by decide
private def f58 : R.F := f57.push [444, 432, 420, 428, 430, 436, 424, 93, 470, 448, 450, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step58 : R.propRun f57 (List.map R.flip [444, 432, 420, 428, 430, 436, 424, 93, 470, 448, 450, 376]) [554, 561, 562, 584, 586, 213, 214, 215, 216, 217, 218, 219, 220, 472, 537, 280, 469, 15] = true := by decide
private def f59 : R.F := f58.push [399, 54, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step59 : R.propRun f58 (List.map R.flip [399, 54, 387]) [21, 27, 130, 131, 132, 133, 135, 136, 142, 143, 144, 145, 146, 1] = true := by decide
private def f60 : R.F := f59.push [445, 448, 424, 376, 428]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step60 : R.propRun f59 (List.map R.flip [445, 448, 424, 376, 428]) [66, 309, 312, 568, 534, 551, 588, 547, 548] = true := by decide
private def f61 : R.F := f60.push [387, 448, 428, 424, 93, 470, 420, 450, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step61 : R.propRun f60 (List.map R.flip [387, 448, 428, 424, 93, 470, 420, 450, 376]) [70, 76, 77, 587, 589] = true := by decide
private def f62 : R.F := f61.push [24, 4, 428, 424, 93, 470, 376, 26, 420, 16, 0, 12, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step62 : R.propRun f61 (List.map R.flip [24, 4, 428, 424, 93, 470, 376, 26, 420, 16, 0, 12, 8]) [570, 580, 583, 589, 590, 568, 240, 241, 245, 587] = true := by decide
private def f63 : R.F := f62.push [443, 93]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step63 : R.propRun f62 (List.map R.flip [443, 93]) [280, 376, 377, 378, 379, 380, 381, 382, 383, 537] = true := by decide
private def f64 : R.F := f63.push [387, 442, 420, 428, 424, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step64 : R.propRun f63 (List.map R.flip [387, 442, 420, 428, 424, 376]) [37, 64, 69, 70, 72, 75, 76, 77, 78, 543, 589, 15] = true := by decide
private def f65 : R.F := f64.push [93, 470, 424, 428, 376, 420]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step65 : R.propRun f64 (List.map R.flip [93, 470, 424, 428, 376, 420]) [583, 592, 593, 568, 28, 240, 241, 245, 312, 416, 420, 421, 424, 452, 494, 570, 580, 587] = true := by decide
private def f66 : R.F := f65.push [367, 470, 84, 262, 258, 266, 264, 92, 428, 420, 424, 310]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step66 : R.propRun f65 (List.map R.flip [367, 470, 84, 262, 258, 266, 264, 92, 428, 420, 424, 310]) [28, 240, 241, 245, 246, 252, 253, 254, 255, 256, 257, 312, 414, 416, 420, 421, 424, 452, 493, 494, 570, 580, 582, 585] = true := by decide
private def f67 : R.F := f66.push [470, 258, 424, 420, 84, 262, 264, 266, 428, 376, 310]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step67 : R.propRun f66 (List.map R.flip [470, 258, 424, 420, 84, 262, 264, 266, 428, 376, 310]) [554, 561, 562, 583, 584, 594, 595, 532, 553, 568, 593, 70, 74, 76, 77, 93, 128, 154, 163, 166, 168, 169, 170, 208, 221, 222, 364, 375, 384, 534, 538, 539, 543, 544, 549, 435] = true := by decide
private def f68 : R.F := f67.push [387, 196, 200, 218, 206, 198, 210, 214, 84, 424, 420, 88, 252, 258, 262, 264, 266, 272, 254, 422, 428, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step68 : R.propRun f67 (List.map R.flip [387, 196, 200, 218, 206, 198, 210, 214, 84, 424, 420, 88, 252, 258, 262, 264, 266, 272, 254, 422, 428, 376]) [69, 70, 72, 74, 75, 76, 77, 78, 116, 163, 543, 593, 596, 208, 221, 274, 275, 276, 277, 278, 279, 280, 281, 284, 375, 537, 538, 539, 544, 549, 435] = true := by decide
private def f69 : R.F := f68.push [258, 264, 266, 262, 428, 376, 84, 424, 420, 310]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step69 : R.propRun f68 (List.map R.flip [258, 264, 266, 262, 428, 376, 84, 424, 420, 310]) [583, 596, 200, 227, 272, 273, 285, 286, 287, 288, 289, 290, 293, 296, 597, 568, 28, 240, 241, 245, 246, 252, 253, 254, 255, 256, 257, 312, 414, 416, 420, 421, 424, 452, 493, 494, 579] = true := by decide
private def f70 : R.F := f69.push [259, 428]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step70 : R.propRun f69 (List.map R.flip [259, 428]) [94, 247, 323, 481, 568] = true := by decide
private def f71 : R.F := f70.push [367, 428, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step71 : R.propRun f70 (List.map R.flip [367, 428, 376]) [28, 240, 241, 245, 246, 247, 249, 250, 251, 252, 253, 254, 255, 256, 257, 312, 414, 416, 420, 421, 424, 452, 493, 494, 570, 579, 580, 585, 46, 158, 186, 458, 459, 460, 461, 462, 573, 582, 587] = true := by decide
private def f72 : R.F := f71.push [424, 428, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step72 : R.propRun f71 (List.map R.flip [424, 428, 376]) [583, 599, 600, 532, 568, 43, 63, 80, 84, 86, 116, 172, 173, 176, 189, 202, 203, 542, 593, 598, 229, 550] = true := by decide
private def f73 : R.F := f72.push [443, 252, 206, 198, 254, 214, 272, 202, 266, 208, 110, 264, 84, 258, 262]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step73 : R.propRun f72 (List.map R.flip [443, 252, 206, 198, 254, 214, 272, 202, 266, 208, 110, 264, 84, 258, 262]) [19, 23, 137, 139, 141, 154, 184, 185, 191, 208, 221, 222, 280, 364, 365, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 537, 538, 539, 3, 7, 435] = true := by decide
private def f74 : R.F := f73.push [399, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step74 : R.propRun f73 (List.map R.flip [399, 387]) [134, 588] = true := by decide
private def f75 : R.F := f74.push [97, 196, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step75 : R.propRun f74 (List.map R.flip [97, 196, 387]) [48, 57, 58, 59, 74, 101, 102, 104, 105, 163, 166, 168, 169, 170, 171, 178, 292, 360, 435, 441, 492, 533, 541, 603, 14, 149, 167, 7] = true := by decide
private def f76 : R.F := f75.push [407, 200, 216, 218, 196, 212, 222, 387]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step76 : R.propRun f75 (List.map R.flip [407, 200, 216, 218, 196, 212, 222, 387]) [74, 151, 153, 163, 166, 168, 169, 170, 7] = true := by decide
private def f77 : R.F := f76.push [200, 218, 100, 84, 216, 110, 196, 212, 222, 387, 258, 252]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step77 : R.propRun f76 (List.map R.flip [200, 218, 100, 84, 216, 110, 196, 212, 222, 387, 258, 252]) [19, 23, 48, 57, 58, 59, 74, 93, 101, 102, 104, 105, 128, 137, 139, 141, 163, 166, 168, 169, 170, 171, 172, 173, 176, 184, 185, 533, 539, 541, 603, 604, 605, 14, 180, 225, 3] = true := by decide
private def f78 : R.F := f77.push [403, 110, 84, 100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step78 : R.propRun f77 (List.map R.flip [403, 110, 84, 100]) [19, 23, 137, 139, 141, 178, 180, 183, 184, 185, 225, 3] = true := by decide
private def f79 : R.F := f78.push [428, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step79 : R.propRun f78 (List.map R.flip [428, 376]) [48, 59, 101, 105, 583, 600, 601, 156, 157, 158, 159, 160, 161, 162, 223, 224, 532, 568, 603, 43, 57, 58, 63, 80, 84, 86, 102, 104, 164, 165, 171, 533, 541, 550, 607, 14, 16, 103, 149, 155, 167, 605] = true := by decide
private def f80 : R.F := f79.push [387, 100, 84, 216, 110, 196, 212, 222, 218, 200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step80 : R.propRun f79 (List.map R.flip [387, 100, 84, 216, 110, 196, 212, 222, 218, 200]) [64, 94, 534, 606] = true := by decide
private def f81 : R.F := f80.push [385, 470, 448, 454]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step81 : R.propRun f80 (List.map R.flip [385, 470, 448, 454]) [232, 234, 265, 367, 437, 490, 491, 495, 496, 497, 498, 499, 504, 505, 527, 528, 529, 570, 16] = true := by decide
private def f82 : R.F := f81.push [215, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step82 : R.propRun f81 (List.map R.flip [215, 448]) [17, 29, 31, 32, 34, 36, 38, 39, 169, 287, 467, 475, 512, 531, 610, 13, 28, 416, 420, 421, 424, 452, 494, 570, 585] = true := by decide
private def f83 : R.F := f82.push [381, 252, 429]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step83 : R.propRun f82 (List.map R.flip [381, 252, 429]) [316, 389, 390, 391, 392, 393, 412, 512, 513, 514, 515, 540] = true := by decide
private def f84 : R.F := f83.push [451, 380, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step84 : R.propRun f83 (List.map R.flip [451, 380, 376]) [17, 22, 29, 31, 32, 34, 36, 38, 39, 40, 419, 422, 423, 425, 426, 427, 530, 531, 608, 95, 96, 152, 177, 179, 181, 182, 204, 205, 353, 355, 356, 357, 358, 359, 366, 386, 537, 538, 609, 13, 495, 496, 497, 498, 499, 504, 505, 570] = true := by decide
private def f85 : R.F := f84.push [455, 258, 429, 262, 208, 202, 266, 264]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step85 : R.propRun f84 (List.map R.flip [455, 258, 429, 262, 208, 202, 266, 264]) [62, 465, 467, 468, 470, 471, 540] = true := by decide
private def f86 : R.F := f85.push [385, 252]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step86 : R.propRun f85 (List.map R.flip [385, 252]) [232, 234, 265, 367, 413, 437, 440, 481, 482, 483, 490, 491, 495, 496, 497, 498, 499, 503, 504, 505, 527, 528, 529, 570, 580, 583, 611, 614, 16, 272, 273, 285, 288, 540] = true := by decide
private def f87 : R.F := f86.push [252, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step87 : R.propRun f86 (List.map R.flip [252, 376]) [17, 29, 31, 32, 34, 36, 38, 39, 531, 608, 612, 613, 615, 88, 95, 96, 152, 177, 179, 181, 182, 187, 204, 205, 353, 355, 356, 357, 358, 359, 366, 386, 478, 537, 538, 609, 13, 28, 42, 233, 236, 238, 239, 247, 249, 250, 251, 414, 416, 420, 421, 424, 452, 453, 454, 455, 493, 494, 580, 611, 614, 16, 272, 273, 285, 288, 540] = true := by decide
private def f88 : R.F := f87.push [8, 24, 384, 26, 4, 16, 0, 12, 376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step88 : R.propRun f87 (List.map R.flip [8, 24, 384, 26, 4, 16, 0, 12, 376]) [17, 29, 31, 32, 34, 36, 38, 39, 531, 570, 580, 608, 616, 62, 88, 187, 200, 534, 564, 585, 13] = true := by decide
private def f89 : R.F := f88.push [9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step89 : R.propRun f88 (List.map R.flip [9]) [17, 29, 31, 32, 34, 36, 38, 39, 424, 498, 511, 517, 531, 532, 616, 13, 534] = true := by decide
private def f90 : R.F := f89.push [253, 450, 456, 448, 460, 464, 452, 468, 458, 474]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step90 : R.propRun f89 (List.map R.flip [253, 450, 456, 448, 460, 464, 452, 468, 458, 474]) [62, 199, 200, 201, 340, 16] = true := by decide
private def f91 : R.F := f90.push [97, 222, 216, 218, 214, 198, 210, 200, 206, 212, 202, 196, 208]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step91 : R.propRun f90 (List.map R.flip [97, 222, 216, 218, 214, 198, 210, 200, 206, 212, 202, 196, 208]) [360, 435, 7] = true := by decide
private def f92 : R.F := f91.push [220, 222, 422, 377, 448, 428, 216, 196, 200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step92 : R.propRun f91 (List.map R.flip [220, 222, 422, 377, 448, 428, 216, 196, 200]) [230, 237, 264, 301, 319, 329, 385, 473, 474, 475, 476, 477, 507, 508, 509, 510, 511, 556, 558, 560, 303, 345, 552] = true := by decide
private def f93 : R.F := f92.push [221, 252, 377]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step93 : R.propRun f92 (List.map R.flip [221, 252, 377]) [190, 210, 299, 305, 306, 307, 321, 322, 323, 324, 325, 326, 331, 333, 335, 336, 337, 342, 372, 566, 9, 194, 197, 198, 341, 343, 344, 11] = true := by decide
private def f94 : R.F := f93.push [223, 440, 424, 420, 422, 430, 432, 446]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step94 : R.propRun f93 (List.map R.flip [223, 440, 424, 420, 422, 430, 432, 446]) [67, 205, 221, 304, 554, 561, 562, 15] = true := by decide
private def f95 : R.F := f94.push [252, 436, 422, 428, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step95 : R.propRun f94 (List.map R.flip [252, 436, 422, 428, 448]) [554, 561, 562, 584, 599, 608, 611, 618, 622, 230, 237, 264, 301, 305, 311, 319, 321, 322, 324, 326, 329, 338, 339, 350, 385, 473, 474, 476, 477, 507, 508, 509, 510, 535, 555, 556, 558, 623, 15, 188, 229, 544, 550, 602, 295] = true := by decide
private def f96 : R.F := f95.push [253, 377, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step96 : R.propRun f95 (List.map R.flip [253, 377, 448]) [230, 237, 264, 319, 327, 329, 338, 339, 619] = true := by decide
private def f97 : R.F := f96.push [377]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step97 : R.propRun f96 (List.map R.flip [377]) [33, 230, 237, 264, 301, 305, 311, 319, 321, 322, 323, 324, 326, 328, 329, 348, 349, 350, 351, 352, 385, 473, 474, 475, 476, 477, 507, 508, 509, 510, 511, 555, 556, 558, 623, 625, 536, 540, 622, 624, 300, 345, 552] = true := by decide
private def f98 : R.F := f97.push [448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step98 : R.propRun f97 (List.map R.flip [448]) [17, 29, 31, 32, 34, 36, 38, 39, 531, 626, 608, 616, 62, 88, 187, 200, 534, 564, 610, 613, 13, 585] = true := by decide
private def f99 : R.F := f98.push []
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step99 : R.propRun f98 (List.map R.flip []) [618, 627, 41, 428, 429, 430, 431, 432, 433, 530, 532, 495, 496, 497, 499, 504, 505, 580] = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem trustedCover30730 (b : Nat → Bool) (h : ER.all (fun r => r.any b) = true) :
  TS.any (fun t => t.all b) = true := by
  by_contra ht
  have m0 : R.Model b baseF := initial b h ht
  have m1 : R.Model b f1 := R.add b baseF m0 [367, 2, 6, 10, 14, 18, 20, 22] (R.rup b baseF m0 [367, 2, 6, 10, 14, 18, 20, 22] _ step1)
  have m2 : R.Model b f2 := R.add b f1 m1 [371] (R.rup b f1 m1 [371] _ step2)
  have m3 : R.Model b f3 := R.add b f2 m2 [449, 384, 366] (R.rup b f2 m2 [449, 384, 366] _ step3)
  have m4 : R.Model b f4 := R.add b f3 m3 [395, 387] (R.rup b f3 m3 [395, 387] _ step4)
  have m5 : R.Model b f5 := R.add b f4 m4 [253, 387, 448] (R.rup b f4 m4 [253, 387, 448] _ step5)
  have m6 : R.Model b f6 := R.add b f5 m5 [445, 220, 202, 198, 206, 208, 210, 218, 214] (R.rup b f5 m5 [445, 220, 202, 198, 206, 208, 210, 218, 214] _ step6)
  have m7 : R.Model b f7 := R.add b f6 m6 [213, 446, 426, 422, 430, 432, 434, 424, 438, 440, 420] (R.rup b f6 m6 [213, 446, 426, 422, 430, 432, 434, 424, 438, 440, 420] _ step7)
  have m8 : R.Model b f8 := R.add b f7 m7 [93, 156, 146, 142, 150, 140, 154, 144, 158, 162] (R.rup b f7 m7 [93, 156, 146, 142, 150, 140, 154, 144, 158, 162] _ step8)
  have m9 : R.Model b f9 := R.add b f8 m8 [217, 100, 84, 88, 92] (R.rup b f8 m8 [217, 100, 84, 88, 92] _ step9)
  have m10 : R.Model b f10 := R.add b f9 m9 [109, 222, 258, 252, 262, 264, 266, 272, 254, 198, 202, 200, 206, 208, 210, 196, 214, 212, 218] (R.rup b f9 m9 [109, 222, 258, 252, 262, 264, 266, 272, 254, 198, 202, 200, 206, 208, 210, 196, 214, 212, 218] _ step10)
  have m11 : R.Model b f11 := R.add b f10 m10 [429, 198, 202, 254, 206, 208, 272, 266, 214, 264, 262, 252, 258] (R.rup b f10 m10 [429, 198, 202, 254, 206, 208, 272, 266, 214, 264, 262, 252, 258] _ step11)
  have m12 : R.Model b f12 := R.add b f11 m11 [413, 387] (R.rup b f11 m11 [413, 387] _ step12)
  have m13 : R.Model b f13 := R.add b f12 m12 [421, 387, 448] (R.rup b f12 m12 [421, 387, 448] _ step13)
  have m14 : R.Model b f14 := R.add b f13 m13 [447, 387] (R.rup b f13 m13 [447, 387] _ step14)
  have m15 : R.Model b f15 := R.add b f14 m14 [218, 222, 202, 206, 208, 210, 220, 214, 198, 216, 424, 426, 422, 430, 432, 434, 436, 438, 440, 428, 420, 446] (R.rup b f14 m14 [218, 222, 202, 206, 208, 210, 220, 214, 198, 216, 424, 426, 422, 430, 432, 434, 436, 438, 440, 428, 420, 446] _ step15)
  have m16 : R.Model b f16 := R.add b f15 m15 [219, 92, 108, 448, 398, 424, 387] (R.rup b f15 m15 [219, 92, 108, 448, 398, 424, 387] _ step16)
  have m17 : R.Model b f17 := R.add b f16 m16 [279, 387] (R.rup b f16 m16 [279, 387] _ step17)
  have m18 : R.Model b f18 := R.add b f17 m17 [218, 445, 252, 387, 212, 398] (R.rup b f17 m17 [218, 445, 252, 387, 212, 398] _ step18)
  have m19 : R.Model b f19 := R.add b f18 m18 [219, 398, 448, 424, 387] (R.rup b f18 m18 [219, 398, 448, 424, 387] _ step19)
  have m20 : R.Model b f20 := R.add b f19 m19 [84, 96, 387, 218, 222, 424, 420, 100, 88, 92, 108, 252] (R.rup b f19 m19 [84, 96, 387, 218, 222, 424, 420, 100, 88, 92, 108, 252] _ step20)
  have m21 : R.Model b f21 := R.add b f20 m20 [85, 452, 448, 456, 458, 460, 462, 464, 466, 468, 474] (R.rup b f20 m20 [85, 452, 448, 456, 458, 460, 462, 464, 466, 468, 474] _ step21)
  have m22 : R.Model b f22 := R.add b f21 m21 [387, 424, 55] (R.rup b f21 m21 [387, 424, 55] _ step22)
  have m23 : R.Model b f23 := R.add b f22 m22 [437, 208, 220, 218, 206, 198, 210, 204, 214, 212, 202, 222, 216] (R.rup b f22 m22 [437, 208, 220, 218, 206, 198, 210, 204, 214, 212, 202, 222, 216] _ step23)
  have m24 : R.Model b f24 := R.add b f23 m23 [423, 384, 366] (R.rup b f23 m23 [423, 384, 366] _ step24)
  have m25 : R.Model b f25 := R.add b f24 m24 [439] (R.rup b f24 m24 [439] _ step25)
  have m26 : R.Model b f26 := R.add b f25 m25 [421, 377, 448] (R.rup b f25 m25 [421, 377, 448] _ step26)
  have m27 : R.Model b f27 := R.add b f26 m26 [447, 377] (R.rup b f26 m26 [447, 377] _ step27)
  have m28 : R.Model b f28 := R.add b f27 m27 [455, 434, 220, 422, 218, 214, 210, 206, 198, 202, 208, 436, 222, 216, 426, 430, 440, 432, 420, 446, 272, 266, 264, 262, 254, 258] (R.rup b f27 m27 [455, 434, 220, 422, 218, 214, 210, 206, 198, 202, 208, 436, 222, 216, 426, 430, 440, 432, 420, 446, 272, 266, 264, 262, 254, 258] _ step28)
  have m29 : R.Model b f29 := R.add b f28 m28 [425, 24, 4, 0, 12, 8, 448, 474, 452, 456, 460, 464] (R.rup b f28 m28 [425, 24, 4, 0, 12, 8, 448, 474, 452, 456, 460, 464] _ step29)
  have m30 : R.Model b f30 := R.add b f29 m29 [429, 198, 92, 216, 220, 218, 206, 108, 210, 214, 212, 202, 222, 208] (R.rup b f29 m29 [429, 198, 92, 216, 220, 218, 206, 108, 210, 214, 212, 202, 222, 208] _ step30)
  have m31 : R.Model b f31 := R.add b f30 m30 [377, 448, 220, 422, 218, 214, 210, 206, 198, 202, 208, 436, 222, 428, 424, 446, 216] (R.rup b f30 m30 [377, 448, 220, 422, 218, 214, 210, 206, 198, 202, 208, 436, 222, 428, 424, 446, 216] _ step31)
  have m32 : R.Model b f32 := R.add b f31 m31 [427] (R.rup b f31 m31 [427] _ step32)
  have m33 : R.Model b f33 := R.add b f32 m32 [435] (R.rup b f32 m32 [435] _ step33)
  have m34 : R.Model b f34 := R.add b f33 m33 [447, 381] (R.rup b f33 m33 [447, 381] _ step34)
  have m35 : R.Model b f35 := R.add b f34 m34 [253, 458, 381, 448, 468] (R.rup b f34 m34 [253, 458, 381, 448, 468] _ step35)
  have m36 : R.Model b f36 := R.add b f35 m35 [317, 392, 381, 443] (R.rup b f35 m35 [317, 392, 381, 443] _ step36)
  have m37 : R.Model b f37 := R.add b f36 m36 [331, 252, 258, 262, 264, 266, 254, 256, 272, 221] (R.rup b f36 m36 [331, 252, 258, 262, 264, 266, 254, 256, 272, 221] _ step37)
  have m38 : R.Model b f38 := R.add b f37 m37 [420, 448, 381, 428, 422] (R.rup b f37 m37 [420, 448, 381, 428, 422] _ step38)
  have m39 : R.Model b f39 := R.add b f38 m38 [384, 366, 376, 428, 386] (R.rup b f38 m38 [384, 366, 376, 428, 386] _ step39)
  have m40 : R.Model b f40 := R.add b f39 m39 [381, 472, 428, 458, 468, 462, 466] (R.rup b f39 m39 [381, 472, 428, 458, 468, 462, 466] _ step40)
  have m41 : R.Model b f41 := R.add b f40 m40 [451, 24, 26, 4, 16, 0, 12, 8] (R.rup b f40 m40 [451, 24, 26, 4, 16, 0, 12, 8] _ step41)
  have m42 : R.Model b f42 := R.add b f41 m41 [421, 448, 450, 474, 452, 456, 460, 464] (R.rup b f41 m41 [421, 448, 450, 474, 452, 456, 460, 464] _ step42)
  have m43 : R.Model b f43 := R.add b f42 m42 [317, 92, 108, 96, 88, 84, 254, 258, 260, 262, 264, 266, 252, 270, 272, 274, 268, 276, 444, 428, 420, 432, 430, 440, 436, 422, 424] (R.rup b f42 m42 [317, 92, 108, 96, 88, 84, 254, 258, 260, 262, 264, 266, 252, 270, 272, 274, 268, 276, 444, 428, 420, 432, 430, 440, 436, 422, 424] _ step43)
  have m44 : R.Model b f44 := R.add b f43 m43 [311, 14, 26, 4, 16, 0, 24, 12, 18, 10, 22, 6, 8] (R.rup b f43 m43 [311, 14, 26, 4, 16, 0, 24, 12, 18, 10, 22, 6, 8] _ step44)
  have m45 : R.Model b f45 := R.add b f44 m44 [446, 316, 314, 310, 318, 322, 326, 334, 258, 262, 264, 266, 254, 252, 272, 88, 108, 92, 84, 432, 214, 218, 206, 198, 202, 208, 436, 210, 428, 424, 422, 440, 430, 420, 444] (R.rup b f44 m44 [446, 316, 314, 310, 318, 322, 326, 334, 258, 262, 264, 266, 254, 252, 272, 88, 108, 92, 84, 432, 214, 218, 206, 198, 202, 208, 436, 210, 428, 424, 422, 440, 430, 420, 444] _ step45)
  have m46 : R.Model b f46 := R.add b f45 m45 [111, 316, 314, 310, 318, 320, 322, 324, 326, 328, 330, 332, 334] (R.rup b f45 m45 [111, 316, 314, 310, 318, 320, 322, 324, 326, 328, 330, 332, 334] _ step46)
  have m47 : R.Model b f47 := R.add b f46 m46 [316, 92, 200, 218, 206, 198, 210, 214, 202, 208, 88, 108, 196, 84, 314, 310, 318, 322, 326, 334, 258, 262, 264, 266, 254, 252, 272, 432, 436, 428, 424, 422, 440, 430, 420, 444] (R.rup b f46 m46 [316, 92, 200, 218, 206, 198, 210, 214, 202, 208, 88, 108, 196, 84, 314, 310, 318, 322, 326, 334, 258, 262, 264, 266, 254, 252, 272, 432, 436, 428, 424, 422, 440, 430, 420, 444] _ step47)
  have m48 : R.Model b f48 := R.add b f47 m47 [92, 108, 84, 258, 262, 264, 266, 268, 276, 444, 428, 420, 432, 430, 436, 424, 471, 202, 208, 314, 310, 318, 322, 326, 334] (R.rup b f47 m47 [92, 108, 84, 258, 262, 264, 266, 268, 276, 444, 428, 420, 432, 430, 436, 424, 471, 202, 208, 314, 310, 318, 322, 326, 334] _ step48)
  have m49 : R.Model b f49 := R.add b f48 m48 [157, 471, 444, 420, 432, 430, 436, 424] (R.rup b f48 m48 [157, 471, 444, 420, 432, 430, 436, 424] _ step49)
  have m50 : R.Model b f50 := R.add b f49 m49 [471, 258, 262, 264, 266, 268, 276, 8, 444, 428, 12, 432, 430, 436, 24, 202, 208, 314, 318, 322, 326, 334, 26, 4, 16, 0] (R.rup b f49 m49 [471, 258, 262, 264, 266, 268, 276, 8, 444, 428, 12, 432, 430, 436, 24, 202, 208, 314, 318, 322, 326, 334, 26, 4, 16, 0] _ step50)
  have m51 : R.Model b f51 := R.add b f50 m50 [449, 24, 26, 4, 16, 0, 12, 8] (R.rup b f50 m50 [449, 24, 26, 4, 16, 0, 12, 8] _ step51)
  have m52 : R.Model b f52 := R.add b f51 m51 [109, 272, 258, 254, 262, 264, 266, 252, 268, 276] (R.rup b f51 m51 [109, 272, 258, 254, 262, 264, 266, 252, 268, 276] _ step52)
  have m53 : R.Model b f53 := R.add b f52 m52 [92, 84, 258, 262, 264, 266, 268, 276, 444, 428, 420, 432, 430, 436, 424, 455, 202, 208, 314, 310, 318, 322, 326, 334] (R.rup b f52 m52 [92, 84, 258, 262, 264, 266, 268, 276, 444, 428, 420, 432, 430, 436, 424, 455, 202, 208, 314, 310, 318, 322, 326, 334] _ step53)
  have m54 : R.Model b f54 := R.add b f53 m53 [385, 428] (R.rup b f53 m53 [385, 428] _ step54)
  have m55 : R.Model b f55 := R.add b f54 m54 [441, 428] (R.rup b f54 m54 [441, 428] _ step55)
  have m56 : R.Model b f56 := R.add b f55 m55 [367, 454, 470, 448, 450] (R.rup b f55 m55 [367, 454, 470, 448, 450] _ step56)
  have m57 : R.Model b f57 := R.add b f56 m56 [454, 444, 470, 448, 428, 420, 432, 430, 450, 436, 424, 376] (R.rup b f56 m56 [454, 444, 470, 448, 428, 420, 432, 430, 450, 436, 424, 376] _ step57)
  have m58 : R.Model b f58 := R.add b f57 m57 [444, 432, 420, 428, 430, 436, 424, 93, 470, 448, 450, 376] (R.rup b f57 m57 [444, 432, 420, 428, 430, 436, 424, 93, 470, 448, 450, 376] _ step58)
  have m59 : R.Model b f59 := R.add b f58 m58 [399, 54, 387] (R.rup b f58 m58 [399, 54, 387] _ step59)
  have m60 : R.Model b f60 := R.add b f59 m59 [445, 448, 424, 376, 428] (R.rup b f59 m59 [445, 448, 424, 376, 428] _ step60)
  have m61 : R.Model b f61 := R.add b f60 m60 [387, 448, 428, 424, 93, 470, 420, 450, 376] (R.rup b f60 m60 [387, 448, 428, 424, 93, 470, 420, 450, 376] _ step61)
  have m62 : R.Model b f62 := R.add b f61 m61 [24, 4, 428, 424, 93, 470, 376, 26, 420, 16, 0, 12, 8] (R.rup b f61 m61 [24, 4, 428, 424, 93, 470, 376, 26, 420, 16, 0, 12, 8] _ step62)
  have m63 : R.Model b f63 := R.add b f62 m62 [443, 93] (R.rup b f62 m62 [443, 93] _ step63)
  have m64 : R.Model b f64 := R.add b f63 m63 [387, 442, 420, 428, 424, 376] (R.rup b f63 m63 [387, 442, 420, 428, 424, 376] _ step64)
  have m65 : R.Model b f65 := R.add b f64 m64 [93, 470, 424, 428, 376, 420] (R.rup b f64 m64 [93, 470, 424, 428, 376, 420] _ step65)
  have m66 : R.Model b f66 := R.add b f65 m65 [367, 470, 84, 262, 258, 266, 264, 92, 428, 420, 424, 310] (R.rup b f65 m65 [367, 470, 84, 262, 258, 266, 264, 92, 428, 420, 424, 310] _ step66)
  have m67 : R.Model b f67 := R.add b f66 m66 [470, 258, 424, 420, 84, 262, 264, 266, 428, 376, 310] (R.rup b f66 m66 [470, 258, 424, 420, 84, 262, 264, 266, 428, 376, 310] _ step67)
  have m68 : R.Model b f68 := R.add b f67 m67 [387, 196, 200, 218, 206, 198, 210, 214, 84, 424, 420, 88, 252, 258, 262, 264, 266, 272, 254, 422, 428, 376] (R.rup b f67 m67 [387, 196, 200, 218, 206, 198, 210, 214, 84, 424, 420, 88, 252, 258, 262, 264, 266, 272, 254, 422, 428, 376] _ step68)
  have m69 : R.Model b f69 := R.add b f68 m68 [258, 264, 266, 262, 428, 376, 84, 424, 420, 310] (R.rup b f68 m68 [258, 264, 266, 262, 428, 376, 84, 424, 420, 310] _ step69)
  have m70 : R.Model b f70 := R.add b f69 m69 [259, 428] (R.rup b f69 m69 [259, 428] _ step70)
  have m71 : R.Model b f71 := R.add b f70 m70 [367, 428, 376] (R.rup b f70 m70 [367, 428, 376] _ step71)
  have m72 : R.Model b f72 := R.add b f71 m71 [424, 428, 376] (R.rup b f71 m71 [424, 428, 376] _ step72)
  have m73 : R.Model b f73 := R.add b f72 m72 [443, 252, 206, 198, 254, 214, 272, 202, 266, 208, 110, 264, 84, 258, 262] (R.rup b f72 m72 [443, 252, 206, 198, 254, 214, 272, 202, 266, 208, 110, 264, 84, 258, 262] _ step73)
  have m74 : R.Model b f74 := R.add b f73 m73 [399, 387] (R.rup b f73 m73 [399, 387] _ step74)
  have m75 : R.Model b f75 := R.add b f74 m74 [97, 196, 387] (R.rup b f74 m74 [97, 196, 387] _ step75)
  have m76 : R.Model b f76 := R.add b f75 m75 [407, 200, 216, 218, 196, 212, 222, 387] (R.rup b f75 m75 [407, 200, 216, 218, 196, 212, 222, 387] _ step76)
  have m77 : R.Model b f77 := R.add b f76 m76 [200, 218, 100, 84, 216, 110, 196, 212, 222, 387, 258, 252] (R.rup b f76 m76 [200, 218, 100, 84, 216, 110, 196, 212, 222, 387, 258, 252] _ step77)
  have m78 : R.Model b f78 := R.add b f77 m77 [403, 110, 84, 100] (R.rup b f77 m77 [403, 110, 84, 100] _ step78)
  have m79 : R.Model b f79 := R.add b f78 m78 [428, 376] (R.rup b f78 m78 [428, 376] _ step79)
  have m80 : R.Model b f80 := R.add b f79 m79 [387, 100, 84, 216, 110, 196, 212, 222, 218, 200] (R.rup b f79 m79 [387, 100, 84, 216, 110, 196, 212, 222, 218, 200] _ step80)
  have m81 : R.Model b f81 := R.add b f80 m80 [385, 470, 448, 454] (R.rup b f80 m80 [385, 470, 448, 454] _ step81)
  have m82 : R.Model b f82 := R.add b f81 m81 [215, 448] (R.rup b f81 m81 [215, 448] _ step82)
  have m83 : R.Model b f83 := R.add b f82 m82 [381, 252, 429] (R.rup b f82 m82 [381, 252, 429] _ step83)
  have m84 : R.Model b f84 := R.add b f83 m83 [451, 380, 376] (R.rup b f83 m83 [451, 380, 376] _ step84)
  have m85 : R.Model b f85 := R.add b f84 m84 [455, 258, 429, 262, 208, 202, 266, 264] (R.rup b f84 m84 [455, 258, 429, 262, 208, 202, 266, 264] _ step85)
  have m86 : R.Model b f86 := R.add b f85 m85 [385, 252] (R.rup b f85 m85 [385, 252] _ step86)
  have m87 : R.Model b f87 := R.add b f86 m86 [252, 376] (R.rup b f86 m86 [252, 376] _ step87)
  have m88 : R.Model b f88 := R.add b f87 m87 [8, 24, 384, 26, 4, 16, 0, 12, 376] (R.rup b f87 m87 [8, 24, 384, 26, 4, 16, 0, 12, 376] _ step88)
  have m89 : R.Model b f89 := R.add b f88 m88 [9] (R.rup b f88 m88 [9] _ step89)
  have m90 : R.Model b f90 := R.add b f89 m89 [253, 450, 456, 448, 460, 464, 452, 468, 458, 474] (R.rup b f89 m89 [253, 450, 456, 448, 460, 464, 452, 468, 458, 474] _ step90)
  have m91 : R.Model b f91 := R.add b f90 m90 [97, 222, 216, 218, 214, 198, 210, 200, 206, 212, 202, 196, 208] (R.rup b f90 m90 [97, 222, 216, 218, 214, 198, 210, 200, 206, 212, 202, 196, 208] _ step91)
  have m92 : R.Model b f92 := R.add b f91 m91 [220, 222, 422, 377, 448, 428, 216, 196, 200] (R.rup b f91 m91 [220, 222, 422, 377, 448, 428, 216, 196, 200] _ step92)
  have m93 : R.Model b f93 := R.add b f92 m92 [221, 252, 377] (R.rup b f92 m92 [221, 252, 377] _ step93)
  have m94 : R.Model b f94 := R.add b f93 m93 [223, 440, 424, 420, 422, 430, 432, 446] (R.rup b f93 m93 [223, 440, 424, 420, 422, 430, 432, 446] _ step94)
  have m95 : R.Model b f95 := R.add b f94 m94 [252, 436, 422, 428, 448] (R.rup b f94 m94 [252, 436, 422, 428, 448] _ step95)
  have m96 : R.Model b f96 := R.add b f95 m95 [253, 377, 448] (R.rup b f95 m95 [253, 377, 448] _ step96)
  have m97 : R.Model b f97 := R.add b f96 m96 [377] (R.rup b f96 m96 [377] _ step97)
  have m98 : R.Model b f98 := R.add b f97 m97 [448] (R.rup b f97 m97 [448] _ step98)
  have bad := R.rup b f98 m98 [] _ step99
  simp [R.Sat] at bad

namespace K30730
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
end K30730

open K30730
private def baseN : List (List Nat) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 13], [6, 7], [7, 8], [8, 9], [9, 14], [10, 15], [11, 12], [12, 16], [0, 1], [5, 6], [9, 10], [10, 11], [0, 12]]
private def edges : List (Nat × Nat) := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (1, 0), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (2, 0), (2, 1), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (2, 16), (3, 0), (3, 1), (3, 2), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16), (4, 0), (4, 1), (4, 2), (4, 3), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12), (4, 14), (4, 15), (4, 16), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (6, 14), (6, 15), (6, 16), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 10), (7, 11), (7, 12), (7, 13), (7, 14), (7, 15), (7, 16), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (8, 10), (8, 11), (8, 12), (8, 13), (8, 15), (8, 16), (9, 0), (9, 1), (9, 2), (9, 3), (9, 4), (9, 5), (9, 6), (9, 7), (9, 8), (9, 11), (9, 12), (9, 13), (9, 14), (9, 16), (10, 0), (10, 1), (10, 2), (10, 3), (10, 4), (10, 5), (10, 6), (10, 7), (10, 8), (10, 9), (10, 13), (10, 14), (10, 15), (10, 16), (11, 0), (11, 1), (11, 2), (11, 3), (11, 4), (11, 5), (11, 6), (11, 7), (11, 8), (11, 9), (11, 10), (11, 13), (11, 14), (11, 15), (12, 2), (12, 3), (12, 4), (12, 5), (12, 6), (12, 7), (12, 8), (12, 9), (12, 10), (12, 11), (12, 13), (12, 14), (12, 15), (12, 16), (13, 0), (13, 1), (13, 2), (13, 3), (13, 4), (13, 7), (13, 8), (13, 9), (13, 10), (13, 11), (13, 12), (13, 14), (13, 15), (13, 16), (14, 0), (14, 1), (14, 2), (14, 3), (14, 4), (14, 5), (14, 6), (14, 7), (14, 8), (14, 11), (14, 12), (14, 13), (14, 15), (14, 16), (15, 0), (15, 1), (15, 2), (15, 3), (15, 4), (15, 5), (15, 6), (15, 7), (15, 8), (15, 9), (15, 12), (15, 13), (15, 14), (15, 16), (16, 1), (16, 2), (16, 3), (16, 4), (16, 5), (16, 6), (16, 7), (16, 8), (16, 9), (16, 10), (16, 11), (16, 13), (16, 14), (16, 15)]
structure Group30730 where
  v : Nat
  a : Nat
  b : Nat
  indices : List Nat
private def gs : List Group30730 := [⟨0,1,2,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,⟨1,2,3,[14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,⟨2,3,4,[28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]⟩,⟨3,4,5,[42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]⟩,⟨4,5,13,[56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]⟩,⟨5,6,7,[70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83]⟩,⟨6,7,8,[84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97]⟩,⟨7,8,9,[98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]⟩,⟨8,9,14,[112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125]⟩,⟨9,10,15,[126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139]⟩,⟨10,11,12,[140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153]⟩,⟨11,12,16,[154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167]⟩,⟨12,0,1,[168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181]⟩,⟨13,5,6,[182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195]⟩,⟨14,9,10,[196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209]⟩,⟨15,10,11,[210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223]⟩,⟨16,0,12,[224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237]⟩]
structure Cert30730 where
  p : List Nat
  q : List Nat
  inds : List Nat
private def cs : List Cert30730 := [
⟨[2, 4, 13, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[182]⟩,
⟨[2, 4, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[56]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 1],[43]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 4, 13, 6],[170]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 4, 13, 6],[15]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 2],[6, 8, 14, 10, 12, 0, 1, 3, 0],[42, 225]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 6],[45]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 6],[172]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 8],[174]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 10],[176]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 6],[17]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 10, 12, 0, 3, 5, 6],[0, 183]⟩,
⟨[2, 4, 13, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[184]⟩,
⟨[2, 3, 4, 13, 3],[6, 7, 9, 10, 12, 1, 7],[18, 185]⟩,
⟨[2, 4, 13, 4],[6, 7, 9, 10, 12, 1, 3, 5, 6],[186]⟩,
⟨[2, 4, 13, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 5, 6],[187]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 1, 3, 5, 6],[188, 211]⟩,
⟨[2, 4, 13, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 5, 6],[189]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 8, 9, 15, 1, 3, 5, 6],[190, 211]⟩,
⟨[2, 4, 13, 11, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[191]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 0, 2],[6, 8, 9, 15, 1, 3, 5, 6],[193, 211]⟩,
⟨[2, 4, 13, 15, 11, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[194]⟩,
⟨[2, 4, 13, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[195]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 2],[6, 8, 14, 10, 12, 0, 4, 13, 6],[1, 225]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 1, 2],[6, 8, 14, 10, 12, 0, 4, 13, 6],[1, 224]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 16, 3, 5, 6],[183, 226]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 8, 9, 15, 11, 16, 3, 5, 6],[193, 226]⟩,
⟨[2, 3, 5, 7, 9, 15, 12, 1, 2],[6, 8, 14, 10, 11, 16, 4, 13, 6],[220, 227]⟩,
⟨[2, 4, 13, 14, 10, 12, 2],[6, 7, 9, 15, 11, 16, 0, 1, 3, 5, 6],[168, 193]⟩,
⟨[2, 3, 5, 7, 9, 15, 0, 2],[6, 8, 14, 10, 11, 16, 4, 13, 6],[210, 227]⟩,
⟨[2, 4, 13, 14, 1, 2],[6, 7, 9, 10, 11, 12, 11],[177, 193, 197]⟩,
⟨[2, 3, 5, 7, 9, 10, 11, 16, 0, 2],[6, 8, 14, 13, 6],[207]⟩,
⟨[2, 4, 13, 14, 1, 2],[6, 7, 9, 15, 11, 12, 15],[180, 193, 197]⟩,
⟨[2, 3, 4, 13, 14, 1, 2],[6, 7, 9, 10, 12, 9],[175, 193, 197]⟩,
⟨[2, 3, 4, 13, 14, 1, 2],[6, 7, 9, 10, 12, 7],[173, 193, 197]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 13, 6],[178]⟩,
⟨[2, 4, 13, 14, 1, 2],[6, 7, 9, 10, 12, 3, 5, 6],[169, 193, 197]⟩,
⟨[2, 3, 4, 13, 14, 1, 2],[6, 7, 9, 10, 12, 5, 6],[171, 193, 197]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 14],[179]⟩,
⟨[2, 4, 13, 14, 1, 2],[6, 7, 9, 15, 11, 12, 16, 12],[181, 193, 197]⟩,
⟨[2, 4, 13, 14, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[193, 196]⟩,
⟨[2, 4, 13, 14, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[193, 198]⟩,
⟨[2, 3, 5, 7, 9, 10, 11, 16, 0, 2],[6, 8, 14, 4, 13, 6],[200]⟩,
⟨[2, 4, 13, 14, 10, 0, 2],[6, 7, 9, 15, 11, 12, 1, 3, 5, 6],[140, 193]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 13, 6],[150]⟩,
⟨[2, 3, 5, 7, 9, 0, 2],[6, 8, 14, 10, 11, 16, 4, 13, 6],[126, 227]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 8, 9, 15, 11, 16, 15],[193, 237]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 8, 9, 15, 11, 16, 1, 3, 5, 6],[193, 224]⟩,
⟨[2, 3, 5, 7, 0, 2],[6, 8, 9, 15, 14, 9],[98, 222]⟩,
⟨[2, 3, 5, 7, 11, 12, 1, 2],[6, 8, 9, 15, 14, 9],[106, 222]⟩,
⟨[2, 3, 5, 7, 16, 12, 1, 2],[6, 8, 9, 15, 14, 9],[111, 222]⟩,
⟨[2, 3, 5, 7, 13, 5],[6, 8, 9, 15, 14, 9],[108, 222]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 12, 1, 3, 5, 6],[193, 220]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 0, 2],[6, 7, 8, 9, 15, 8],[193, 218]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 2],[6, 8, 9, 15, 0, 1, 3, 5, 6],[193, 210, 225]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 0, 2],[6, 8, 9, 15, 3, 5, 6],[193, 213]⟩,
⟨[2, 4, 5, 7, 4],[6, 8, 9, 15, 14, 9],[102, 222]⟩,
⟨[2, 3, 4, 13, 14, 10, 12, 0, 2],[6, 7, 6],[104, 193]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 0, 2],[6, 8, 9, 15, 9],[193, 219]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 6],[193, 216]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 0, 2],[6, 8, 9, 15, 5, 6],[193, 215]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 0, 2],[6, 7, 8, 9, 15, 7],[193, 217]⟩,
⟨[2, 3, 5, 7, 9, 15, 0, 2],[6, 8, 14, 10, 11, 16, 11],[210, 234]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 8, 9, 15, 11, 16, 5, 6],[193, 228]⟩,
⟨[2, 3, 5, 7, 9, 15, 0, 2],[6, 8, 14, 10, 11, 16, 10],[210, 233]⟩,
⟨[2, 3, 5, 7, 9, 15, 0, 2],[6, 8, 14, 10, 11, 16, 13, 6],[210, 235]⟩,
⟨[2, 3, 5, 7, 9, 15, 0, 2],[6, 8, 14, 10, 11, 16, 8],[210, 231]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 8, 9, 15, 11, 16, 9],[193, 232]⟩,
⟨[2, 3, 5, 7, 9, 15, 0, 2],[6, 8, 14, 10, 11, 16, 6],[210, 229]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 7, 8, 9, 15, 11, 16, 7],[193, 230]⟩,
⟨[2, 3, 5, 7, 9, 15, 0, 2],[6, 8, 14, 10, 11, 16, 14],[210, 236]⟩,
⟨[2, 3, 4, 5, 7, 9, 15, 4],[6, 8, 14, 10, 11, 16, 6],[214, 229]⟩,
⟨[2, 4, 13, 14, 10, 16, 0, 2],[6, 7, 9, 15, 11, 12, 1, 3, 5, 6],[153, 193]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 12, 1, 2],[6, 8, 14, 10, 8],[148]⟩,
⟨[2, 4, 13, 14, 10, 2],[6, 7, 9, 15, 11, 12, 1, 3, 5, 6],[142, 193]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 12, 1, 2],[6, 8, 14, 10, 4, 13, 6],[144]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 0, 2],[6, 7, 9, 12, 1, 3, 5, 6],[136, 193]⟩,
⟨[2, 4, 13, 14, 10, 12, 1, 2],[6, 7, 9, 3, 5, 6],[129, 193]⟩,
⟨[2, 3, 5, 1, 2],[6, 7, 9, 15, 4, 13, 6],[71, 214]⟩,
⟨[2, 3, 5, 11, 16, 0, 2],[6, 7, 9, 15, 4, 13, 6],[78, 214]⟩,
⟨[2, 4, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 5, 6],[61]⟩,
⟨[2, 3, 4, 13, 14, 12, 0, 2],[6, 7, 9, 10, 5, 6],[145, 193, 206]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 14],[151]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 12, 1, 2],[6, 8, 14, 10, 6],[146]⟩,
⟨[2, 3, 5, 7, 9, 10, 11, 16, 0, 2],[6, 8, 14, 8],[204]⟩,
⟨[2, 4, 13, 14, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[193, 209]⟩,
⟨[2, 4, 13, 14, 7, 13],[6, 8, 9, 10, 12, 1, 3, 5, 6],[108, 193, 203]⟩,
⟨[2, 4, 13, 14, 11, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[193, 205]⟩,
⟨[2, 3, 5, 7, 9, 10, 11, 16, 0, 2],[6, 8, 14, 6],[202]⟩,
⟨[2, 4, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[58]⟩,
⟨[2, 4, 15, 11, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[68]⟩,
⟨[2, 4, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 5, 6],[63]⟩,
⟨[2, 4, 11, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[65]⟩,
⟨[2, 4, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[69]⟩,
⟨[2, 4, 13, 14, 12, 0, 2],[6, 7, 9, 10, 1, 3, 5, 6],[141, 193, 206]⟩,
⟨[2, 4, 13, 14, 10, 11, 0, 2],[6, 8, 9, 15, 16, 12, 1, 3, 5, 6],[154, 193, 223]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 8, 9, 15, 11, 15],[167, 193]⟩,
⟨[2, 3, 5, 7, 9, 15, 16, 0, 2],[6, 8, 14, 10, 11, 4, 13, 6],[158, 223]⟩,
⟨[2, 3, 4, 13, 14, 10, 12, 1, 2],[6, 7, 8, 9, 15, 11, 7],[161, 193]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 8, 9, 15, 11, 1, 3, 5, 6],[155, 193]⟩,
⟨[2, 3, 4, 13, 14, 10, 12, 1, 2],[6, 8, 9, 15, 11, 5, 6],[159, 193]⟩,
⟨[2, 4, 13, 14, 10, 11, 2],[6, 8, 9, 15, 16, 0, 1, 3, 5, 6],[156, 193, 223]⟩,
⟨[2, 3, 5, 7, 9, 15, 16, 0, 2],[6, 8, 14, 10, 11, 14],[166, 223]⟩,
⟨[2, 4, 13, 14, 10, 12, 1, 2],[6, 8, 9, 15, 11, 3, 5, 6],[157, 193]⟩,
⟨[2, 3, 5, 7, 9, 15, 16, 0, 2],[6, 8, 14, 10, 11, 8],[162, 223]⟩,
⟨[2, 3, 5, 7, 9, 15, 16, 0, 2],[6, 8, 14, 10, 11, 13, 6],[165, 223]⟩,
⟨[2, 3, 5, 7, 9, 15, 16, 0, 2],[6, 8, 14, 10, 11, 10],[164, 223]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 9],[163, 193]⟩,
⟨[2, 3, 5, 7, 9, 15, 16, 0, 2],[6, 8, 14, 10, 11, 6],[160, 223]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 8],[162, 221]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 6],[160, 193]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 7, 9, 1, 3, 5, 6],[127, 193]⟩,
⟨[2, 4, 5, 9, 15, 11, 16, 0, 2],[6, 7, 8, 14, 10, 12, 1, 3, 7],[46, 76]⟩,
⟨[2, 3, 4, 13, 14, 3],[6, 7, 9, 10, 12, 1, 7],[18, 193, 199]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 14],[25]⟩,
⟨[2, 3, 4, 13, 14, 3],[6, 7, 9, 10, 12, 1, 9],[20, 193, 199]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 10],[21]⟩,
⟨[2, 3, 4, 13, 14, 3],[6, 7, 9, 15, 11, 12, 1, 16, 12],[27, 193, 199]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 12],[23]⟩,
⟨[2, 3, 4, 13, 14, 3],[6, 7, 9, 10, 11, 12, 1, 11],[22, 193, 199]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 10],[49]⟩,
⟨[2, 3, 16, 0, 2],[6, 8, 9, 15, 14, 9],[55, 222]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 8],[47]⟩,
⟨[2, 3, 11, 12, 1, 2],[6, 8, 9, 15, 14, 9],[50, 222]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 13, 6],[52]⟩,
⟨[2, 3, 4, 13, 14, 3],[6, 7, 9, 10, 12, 1, 5, 6],[16, 193, 199]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 13, 6],[24]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 8],[19]⟩,
⟨[2, 3, 4, 13, 14, 3],[6, 7, 9, 15, 11, 12, 1, 15],[26, 193, 199]⟩,
⟨[2, 3, 4, 13, 14, 3],[6, 7, 9, 10, 12, 0, 1, 0],[14, 193, 199]⟩,
⟨[2, 4, 13, 14, 12, 0, 2],[6, 7, 9, 10, 3, 5, 6],[143, 193, 206]⟩,
⟨[2, 3, 4, 13, 14, 12, 0, 2],[6, 7, 9, 10, 9],[149, 193, 206]⟩,
⟨[2, 4, 13, 14, 7, 14],[6, 8, 9, 10, 12, 1, 3, 5, 6],[109, 193, 203]⟩,
⟨[2, 3, 5, 7, 2],[6, 8, 9, 15, 14, 9],[100, 222]⟩,
⟨[2, 4, 13, 14, 7, 15, 11, 16, 0, 2],[6, 8, 9, 10, 12, 1, 3, 5, 6],[110, 193, 203]⟩,
⟨[2, 3, 5, 7, 0, 2],[6, 8, 9, 15, 4, 13, 6],[98, 214]⟩,
⟨[2, 4, 13, 14, 7, 4],[6, 8, 9, 10, 12, 1, 3, 5, 6],[102, 193, 203]⟩,
⟨[2, 3, 5, 7, 0, 2],[6, 8, 9, 15, 13, 6],[98, 221]⟩,
⟨[2, 4, 13, 14, 9, 10, 11, 16, 2],[6, 7, 0, 1, 3, 5, 6],[98, 193, 225]⟩,
⟨[2, 3, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 16, 10],[212, 233]⟩,
⟨[2, 3, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 16, 8],[212, 231]⟩,
⟨[2, 3, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 16, 4, 13, 6],[212, 227]⟩,
⟨[2, 3, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 16, 11],[212, 234]⟩,
⟨[2, 3, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 16, 14],[212, 236]⟩,
⟨[2, 3, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 16, 13, 6],[212, 235]⟩,
⟨[2, 3, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 16, 6],[212, 229]⟩,
⟨[2, 4, 13, 14, 10, 12, 1, 2],[6, 7, 3, 5, 6],[101, 193]⟩,
⟨[2, 4, 13, 14, 9, 15, 2],[6, 7, 16, 0, 1, 3, 5, 6],[111, 193, 212]⟩,
⟨[2, 4, 13, 14, 9, 15, 2],[6, 7, 11, 12, 1, 3, 5, 6],[106, 193, 212]⟩,
⟨[2, 4, 13, 14, 9, 15, 11, 16, 0, 2],[6, 7, 10, 12, 1, 3, 5, 6],[105, 193]⟩,
⟨[2, 4, 13, 14, 7, 2],[6, 8, 9, 10, 12, 1, 3, 5, 6],[100, 193, 203]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 7, 1, 3, 5, 6],[99, 193]⟩,
⟨[2, 4, 13, 14, 9, 15, 11, 16, 0, 2],[6, 7, 12, 1, 3, 5, 6],[107, 193]⟩,
⟨[2, 3, 4, 13, 14, 10, 12, 0, 2],[6, 7, 5, 6],[103, 193]⟩,
⟨[2, 4, 13, 14, 15, 11, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[193, 208]⟩,
⟨[2, 3, 4, 13, 14, 10, 12, 1, 2],[6, 7, 9, 6],[132, 193]⟩,
⟨[2, 3, 4, 13, 14, 10, 12, 1, 2],[6, 7, 9, 5, 6],[131, 193]⟩,
⟨[2, 4, 13, 14, 10, 11, 0, 2],[6, 8, 9, 16, 12, 1, 3, 5, 6],[139, 154, 193]⟩,
⟨[2, 4, 13, 14, 10, 11, 16, 2],[6, 7, 9, 0, 1, 3, 5, 6],[126, 193, 225]⟩,
⟨[2, 3, 4, 13, 14, 10, 12, 1, 2],[6, 7, 9, 7],[133, 193]⟩,
⟨[2, 3, 5, 3],[6, 7, 9, 15, 4, 13, 6],[73, 214]⟩,
⟨[2, 3, 9, 15, 11, 16, 0, 2],[6, 8, 14, 5, 6],[48, 201]⟩,
⟨[2, 3, 16, 0, 2],[6, 7, 9, 15, 4, 5, 6],[55, 214]⟩,
⟨[2, 3, 7, 9, 10, 12, 1, 2],[6, 8, 14, 5, 6],[46, 201]⟩,
⟨[2, 4, 5, 7, 9, 15, 4],[6, 8, 14, 10, 11, 12, 1, 3, 11],[50, 214]⟩,
⟨[2, 3, 2],[6, 7, 9, 15, 4, 5, 6],[44, 214]⟩,
⟨[2, 3, 15, 11, 16, 0, 2],[6, 8, 14, 5, 6],[54, 201]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 12],[51]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 14],[53]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 4],[6, 8, 14, 10, 12, 0, 1, 3, 0],[42, 227]⟩,
⟨[2, 3, 4, 5, 7, 9, 15, 4],[6, 8, 14, 10, 11, 16, 11],[214, 234]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 16, 8],[221, 231]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 7, 8, 9, 15, 11, 16, 8],[193, 231]⟩,
⟨[2, 3, 5, 7, 15, 10, 12, 1, 2],[6, 8, 9, 4, 13, 6],[110, 130]⟩,
⟨[2, 4, 5, 7, 4],[6, 8, 9, 15, 13, 6],[102, 221]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 14],[166, 221]⟩,
⟨[2, 3, 5, 7, 9, 16, 0, 2],[6, 8, 14, 10, 11, 13, 6],[139, 165]⟩,
⟨[2, 3, 5, 7, 9, 16, 0, 2],[6, 8, 14, 10, 11, 4, 13, 6],[139, 158]⟩,
⟨[2, 4, 13, 14, 10, 11, 2],[6, 8, 9, 16, 0, 1, 3, 5, 6],[139, 156, 193]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 10],[164, 221]⟩,
⟨[2, 3, 5, 7, 9, 16, 0, 2],[6, 8, 14, 10, 11, 14],[139, 166]⟩,
⟨[2, 3, 5, 7, 9, 16, 0, 2],[6, 8, 14, 10, 11, 10],[139, 164]⟩,
⟨[2, 3, 5, 7, 9, 0, 2],[6, 8, 14, 10, 11, 16, 14],[126, 236]⟩,
⟨[2, 3, 5, 7, 9, 0, 2],[6, 8, 14, 10, 11, 16, 13, 6],[126, 235]⟩,
⟨[2, 3, 5, 7, 9, 0, 2],[6, 8, 14, 10, 11, 16, 10],[126, 233]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 8, 9, 15, 11, 16, 11],[193, 234]⟩,
⟨[2, 4, 13, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 6],[193, 229]⟩,
⟨[2, 3, 5, 7, 11, 12, 1, 2],[6, 8, 9, 15, 4, 13, 6],[106, 214]⟩,
⟨[2, 3, 5, 7, 16, 12, 1, 2],[6, 8, 9, 15, 4, 13, 6],[111, 214]⟩,
⟨[2, 3, 4, 13, 14, 12, 0, 2],[6, 7, 9, 10, 7],[147, 193, 206]⟩,
⟨[2, 4, 13, 14, 12, 0, 2],[6, 8, 9, 10, 15, 10],[152, 193, 206]⟩,
⟨[2, 3, 5, 7, 11, 12, 1, 2],[6, 8, 9, 15, 13, 6],[106, 221]⟩,
⟨[2, 3, 5, 7, 14, 10, 12, 1, 2],[6, 8, 9, 15, 11, 16, 4, 13, 6],[109, 227]⟩,
⟨[2, 3, 5, 7, 15, 10, 12, 1, 2],[6, 8, 9, 13, 6],[110, 137]⟩,
⟨[2, 3, 5, 7, 15, 10, 12, 1, 2],[6, 8, 9, 11, 16, 4, 13, 6],[110, 135, 227]⟩,
⟨[2, 3, 5, 7, 2],[6, 8, 9, 15, 11, 16, 4, 13, 6],[100, 227]⟩,
⟨[2, 3, 5, 0, 2],[6, 7, 9, 15, 11, 16, 4, 13, 6],[70, 227]⟩,
⟨[2, 3, 5, 14, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 4, 13, 6],[81, 227]⟩,
⟨[2, 3, 5, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 4, 13, 6],[77, 227]⟩,
⟨[2, 3, 5, 3],[6, 7, 8, 14, 10, 11, 16, 4, 13, 6],[73, 227]⟩,
⟨[2, 3, 5, 8, 14, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 4, 13, 6],[75, 227]⟩,
⟨[2, 3, 5, 1, 2],[6, 7, 8, 14, 10, 11, 16, 4, 13, 6],[71, 227]⟩,
⟨[2, 3, 5, 2],[6, 7, 9, 15, 11, 16, 4, 13, 6],[72, 227]⟩,
⟨[2, 3, 5, 12, 0, 2],[6, 7, 9, 15, 11, 16, 4, 13, 6],[79, 227]⟩,
⟨[2, 3, 5, 7, 16, 12, 1, 2],[6, 8, 9, 15, 13, 6],[111, 221]⟩,
⟨[2, 3, 5, 7, 14, 10, 11, 16, 0, 2],[6, 8, 9, 15, 13, 6],[109, 221]⟩,
⟨[2, 4, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 16, 0, 1, 3, 16],[55, 212]⟩,
⟨[2, 4, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 12, 1, 3, 11],[50, 212]⟩,
⟨[2, 3, 2],[6, 7, 8, 14, 5, 6],[44, 201]⟩,
⟨[2, 3, 0, 2],[6, 8, 9, 15, 11, 16, 14, 9],[42, 236]⟩,
⟨[2, 3, 5, 7, 14, 10, 12, 1, 2],[6, 8, 9, 15, 11, 16, 13, 6],[109, 235]⟩,
⟨[2, 3, 5, 7, 14, 5],[6, 8, 9, 10, 11, 16, 10],[109, 201, 233]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 16, 10],[221, 233]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 7],[188, 230]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 7],[190, 230]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 7, 8, 14, 10, 11, 16, 7],[192, 230]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 16, 7],[183, 230]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 8, 14, 10, 11, 16, 15, 10],[192, 237]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 15],[190, 237]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 16, 15, 10],[183, 237]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 15],[188, 237]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 16, 5, 6],[183, 228]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 15, 11, 16, 9],[183, 232]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 15, 5, 6],[183, 215]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 9, 15, 8],[183, 218]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 15, 9],[183, 219]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 15, 7],[183, 217]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 15, 3, 5, 6],[183, 213]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 15, 6],[183, 216]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 8, 9, 8],[134, 183]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 3, 5, 6],[129, 183]⟩,
⟨[2, 4, 5, 7, 9, 2],[6, 8, 14, 10, 12, 0, 1, 3, 0],[42, 128]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 6],[132, 183]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 5, 6],[131, 183]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 7],[133, 183]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 14, 9],[138, 183]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 10, 11, 3, 5, 6],[157, 183]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 10, 11, 9],[163, 183]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 15, 10],[167, 183]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 10, 11, 7],[161, 183]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 10, 11, 5, 6],[159, 183]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 6],[160, 221]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 1, 3, 5, 6],[190, 224]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 5, 6],[190, 228]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 9],[190, 232]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 3, 5, 6],[190, 226]⟩,
⟨[2, 3, 5, 7, 9, 15, 12, 1, 2],[6, 8, 14, 10, 11, 16, 13, 6],[220, 235]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 3, 5, 6],[188, 226]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 8, 14, 10, 11, 16, 3, 5, 6],[192, 226]⟩,
⟨[2, 3, 4, 13, 3],[6, 7, 8, 14, 10, 12, 1, 15, 10],[26, 185]⟩,
⟨[2, 3, 4, 13, 3],[6, 7, 8, 14, 10, 12, 1, 16, 12],[27, 185]⟩,
⟨[2, 3, 4, 13, 3],[6, 7, 9, 10, 12, 1, 9],[20, 185]⟩,
⟨[2, 3, 4, 13, 3],[6, 7, 9, 10, 12, 1, 5, 6],[16, 185]⟩,
⟨[2, 3, 4, 13, 3],[6, 7, 9, 10, 11, 12, 1, 11],[22, 185]⟩,
⟨[2, 3, 5, 7, 15, 10, 12, 1, 2],[6, 8, 9, 11, 16, 13, 6],[110, 135, 235]⟩,
⟨[2, 3, 5, 7, 9, 12, 1, 2],[6, 8, 14, 10, 11, 16, 13, 6],[136, 235]⟩,
⟨[2, 3, 5, 7, 9, 1, 2],[6, 8, 14, 10, 11, 16, 13, 6],[127, 235]⟩,
⟨[2, 3, 5, 12, 0, 2],[6, 7, 9, 10, 11, 16, 13, 6],[79, 235]⟩,
⟨[2, 3, 5, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 13, 6],[77, 235]⟩,
⟨[2, 3, 5, 14, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 13, 6],[81, 235]⟩,
⟨[2, 4, 5, 1, 2],[6, 7, 8, 14, 10, 11, 16, 13, 6],[71, 235]⟩,
⟨[2, 3, 5, 3],[6, 7, 8, 14, 10, 11, 16, 13, 6],[73, 235]⟩,
⟨[2, 4, 5, 2],[6, 7, 9, 15, 11, 16, 13, 6],[72, 235]⟩,
⟨[2, 4, 5, 11, 16, 0, 2],[6, 7, 9, 15, 13, 6],[78, 221]⟩,
⟨[2, 3, 5, 8, 14, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 13, 6],[75, 235]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 16, 13, 5],[6, 8, 14, 10, 12, 0, 1, 3, 0],[42, 235]⟩,
⟨[2, 4, 5, 13, 5],[6, 7, 9, 10, 12, 1, 3, 7],[46, 80]⟩,
⟨[2, 4, 5, 0, 2],[6, 7, 9, 15, 11, 16, 13, 6],[70, 235]⟩,
⟨[2, 3, 5, 7, 5],[6, 8, 9, 15, 11, 16, 13, 6],[103, 235]⟩,
⟨[2, 3, 5, 7, 2],[6, 8, 9, 10, 11, 16, 13, 6],[100, 235]⟩,
⟨[2, 3, 5, 7, 12, 1, 2],[6, 8, 14, 10, 11, 16, 13, 6],[107, 235]⟩,
⟨[2, 4, 5, 7, 1, 2],[6, 8, 14, 10, 11, 16, 13, 6],[99, 235]⟩,
⟨[2, 3, 5, 7, 10, 12, 1, 2],[6, 8, 9, 15, 11, 16, 13, 6],[105, 235]⟩,
⟨[2, 3, 5, 7, 0, 2],[6, 8, 9, 15, 11, 16, 13, 6],[98, 235]⟩,
⟨[2, 4, 5, 7, 9, 11, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 15, 10],[54, 135]⟩,
⟨[2, 4, 5, 7, 13, 5],[6, 8, 9, 10, 12, 1, 3, 9],[48, 108]⟩,
⟨[2, 3, 2],[6, 8, 14, 10, 11, 16, 13, 6],[44, 235]⟩,
⟨[2, 4, 5, 7, 9, 15, 16, 0, 2],[6, 8, 14, 10, 11, 12, 1, 3, 11],[50, 223]⟩,
⟨[2, 3, 16, 0, 2],[6, 7, 13, 5, 6],[55, 108]⟩,
⟨[2, 3, 5, 7, 9, 15, 1, 2],[6, 8, 14, 10, 11, 16, 13, 6],[211, 235]⟩,
⟨[2, 4, 5, 11, 12, 1, 2],[6, 7, 9, 15, 16, 13, 6],[78, 223, 235]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 8, 9, 15, 8],[192, 218]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 1, 3, 5, 6],[155, 188]⟩,
⟨[2, 3, 5, 7, 13, 5],[6, 8, 9, 15, 8],[108, 218]⟩,
⟨[2, 3, 4, 13, 8, 9, 10, 12, 0, 2],[6, 7, 6],[104, 188]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 7, 8, 9, 15, 8],[190, 218]⟩,
⟨[2, 3, 5, 7, 11, 12, 1, 2],[6, 8, 9, 15, 8],[106, 218]⟩,
⟨[2, 3, 5, 7, 16, 12, 1, 2],[6, 8, 9, 15, 8],[111, 218]⟩,
⟨[2, 3, 4, 13, 8, 14, 10, 12, 1, 2],[6, 7, 9, 6],[132, 188]⟩,
⟨[2, 3, 5, 7, 15, 10, 12, 1, 2],[6, 8, 9, 8],[110, 134]⟩,
⟨[2, 3, 5, 7, 15, 10, 12, 1, 2],[6, 8, 9, 14, 9],[110, 138]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 7, 9, 15, 6],[192, 216]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 8, 9, 15, 14, 9],[192, 222]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 7, 9, 15, 6],[190, 216]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 6],[188, 216]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 9, 15, 14, 9],[183, 222]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 7, 9, 15, 14, 9],[190, 222]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 7, 8, 14, 7],[190, 203]⟩,
⟨[2, 3, 4, 13, 10, 12, 0, 2],[6, 7, 8, 9, 15, 11, 7],[161, 190]⟩,
⟨[2, 3, 4, 13, 10, 12, 1, 2],[6, 7, 9, 6],[132, 190]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 16, 6],[221, 229]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 16, 11],[221, 234]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 9],[188, 232]⟩,
⟨[2, 3, 5, 7, 9, 10, 11, 16, 0, 2],[6, 8, 14, 15, 13, 6],[208, 221]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 1, 3, 5, 6],[127, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 12, 1, 3, 5, 6],[136, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 1, 2],[6, 7, 9, 3, 5, 6],[129, 188]⟩,
⟨[2, 3, 4, 13, 8, 14, 10, 12, 1, 2],[6, 7, 9, 5, 6],[131, 188]⟩,
⟨[2, 4, 13, 8, 9, 11, 16, 0, 2],[6, 7, 15, 10, 12, 1, 3, 5, 6],[110, 135, 188]⟩,
⟨[2, 3, 4, 13, 8, 14, 10, 12, 1, 2],[6, 7, 9, 7],[133, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 2],[6, 7, 9, 0, 1, 3, 5, 6],[126, 188, 225]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 1, 3, 5, 6],[188, 224]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 5, 6],[188, 228]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 16, 14],[221, 236]⟩,
⟨[2, 3, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 5, 6],[159, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 2],[6, 7, 9, 15, 16, 0, 1, 3, 5, 6],[156, 188, 223]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 7],[161, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 0, 2],[6, 7, 9, 15, 16, 12, 1, 3, 5, 6],[154, 188, 223]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 9],[163, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 15],[167, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 3, 5, 6],[157, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 11],[188, 234]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 16, 6],[188, 229]⟩,
⟨[2, 3, 5, 7, 9, 0, 2],[6, 8, 14, 10, 11, 16, 8],[126, 231]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 0, 2],[6, 7, 9, 16, 12, 1, 3, 5, 6],[139, 154, 188]⟩,
⟨[2, 3, 4, 13, 8, 14, 10, 12, 0, 2],[6, 7, 9, 15, 11, 6],[160, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 2],[6, 7, 9, 16, 0, 1, 3, 5, 6],[139, 156, 188]⟩,
⟨[2, 3, 5, 7, 9, 16, 0, 2],[6, 8, 14, 10, 11, 8],[139, 162]⟩,
⟨[2, 4, 5, 7, 4],[6, 8, 9, 15, 8],[102, 218]⟩,
⟨[2, 3, 5, 7, 0, 2],[6, 8, 9, 15, 8],[98, 218]⟩,
⟨[2, 3, 5, 7, 2],[6, 8, 9, 15, 8],[100, 218]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 3, 5, 6],[188, 213]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 12, 1, 3, 5, 6],[188, 220]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 5, 6],[188, 215]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 7],[188, 217]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 9],[188, 219]⟩,
⟨[2, 3, 5, 12, 0, 2],[6, 7, 9, 15, 4, 13, 6],[79, 214]⟩,
⟨[2, 4, 5, 4],[6, 7, 9, 10, 12, 1, 3, 7],[46, 74]⟩,
⟨[2, 3, 5, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 4, 13, 6],[75, 214]⟩,
⟨[2, 3, 5, 2],[6, 7, 9, 15, 4, 13, 6],[72, 214]⟩,
⟨[2, 3, 5, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 4, 13, 6],[81, 214]⟩,
⟨[2, 3, 5, 10, 11, 16, 0, 2],[6, 7, 9, 15, 4, 13, 6],[77, 214]⟩,
⟨[2, 3, 5, 0, 2],[6, 7, 9, 15, 4, 13, 6],[70, 214]⟩,
⟨[2, 3, 9, 10, 12, 0, 2],[6, 7, 4, 5, 6],[48, 102]⟩,
⟨[2, 3, 15, 10, 12, 1, 2],[6, 7, 9, 4, 13, 6],[54, 130]⟩,
⟨[2, 4, 5, 7, 9, 2],[6, 8, 14, 10, 12, 1, 3, 15, 10],[54, 128]⟩,
⟨[2, 4, 13, 8, 14, 10, 11, 16, 2],[6, 7, 9, 15, 0, 1, 3, 5, 6],[188, 210, 225]⟩,
⟨[2, 3, 5, 7, 2],[6, 8, 9, 15, 13, 6],[100, 221]⟩,
⟨[2, 3, 5, 7, 10, 12, 0, 2],[6, 8, 9, 15, 13, 6],[105, 221]⟩,
⟨[2, 3, 5, 7, 14, 10, 11, 16, 0, 2],[6, 8, 9, 15, 4, 13, 6],[109, 214]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 8, 14, 10, 11, 16, 5, 6],[192, 228]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 8, 9, 15, 3, 5, 6],[192, 213]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 8, 9, 15, 5, 6],[192, 215]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 7, 8, 9, 15, 7],[192, 217]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 8, 9, 15, 9],[192, 219]⟩,
⟨[2, 4, 13, 8, 9, 2],[6, 7, 15, 10, 12, 1, 3, 5, 6],[110, 128, 188]⟩,
⟨[2, 3, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 4, 6],[60, 158, 221]⟩,
⟨[2, 4, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 13, 5, 6],[62, 221]⟩,
⟨[2, 4, 5, 7, 9, 15, 13, 5],[6, 8, 14, 10, 11, 12, 1, 3, 11],[50, 221]⟩,
⟨[2, 3, 5, 10, 11, 16, 0, 2],[6, 7, 9, 15, 13, 6],[77, 221]⟩,
⟨[2, 4, 5, 1, 2],[6, 7, 9, 15, 13, 6],[71, 221]⟩,
⟨[2, 3, 4, 5, 3],[6, 7, 9, 15, 13, 6],[73, 221]⟩,
⟨[2, 3, 5, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 13, 6],[81, 221]⟩,
⟨[2, 3, 5, 12, 0, 2],[6, 7, 9, 15, 13, 6],[79, 221]⟩,
⟨[2, 4, 5, 2],[6, 7, 9, 15, 13, 6],[72, 221]⟩,
⟨[2, 3, 5, 8, 14, 10, 11, 16, 0, 2],[6, 7, 9, 15, 13, 6],[75, 221]⟩,
⟨[2, 4, 5, 0, 2],[6, 7, 9, 15, 13, 6],[70, 221]⟩,
⟨[2, 3, 2],[6, 8, 9, 15, 13, 6],[44, 221]⟩,
⟨[2, 4, 13, 8, 9, 15, 11, 16, 0, 2],[6, 7, 14, 10, 12, 1, 3, 5, 6],[109, 188]⟩,
⟨[2, 3, 5, 7, 2],[6, 8, 9, 15, 4, 13, 6],[100, 214]⟩,
⟨[2, 3, 5, 7, 10, 12, 0, 2],[6, 8, 9, 15, 4, 13, 6],[105, 214]⟩,
⟨[2, 4, 13, 10, 11, 16, 2],[6, 8, 14, 0, 1, 3, 5, 6],[190, 196, 225]⟩,
⟨[2, 3, 4, 13, 10, 12, 1, 2],[6, 7, 9, 5, 6],[131, 190]⟩,
⟨[2, 3, 4, 13, 10, 12, 1, 2],[6, 7, 9, 7],[133, 190]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 7, 9, 12, 1, 3, 5, 6],[136, 190]⟩,
⟨[2, 4, 13, 10, 12, 1, 2],[6, 7, 9, 3, 5, 6],[129, 190]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 7, 9, 1, 3, 5, 6],[127, 190]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 7, 8, 9, 15, 7],[190, 217]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 8, 9, 15, 9],[190, 219]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 8, 9, 15, 5, 6],[190, 215]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 8, 9, 15, 3, 5, 6],[190, 213]⟩,
⟨[2, 4, 13, 10, 11, 2],[6, 8, 9, 15, 16, 12, 1, 3, 5, 6],[156, 190, 223]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 8, 9, 15, 11, 9],[163, 190]⟩,
⟨[2, 4, 13, 10, 12, 1, 2],[6, 8, 9, 15, 11, 3, 5, 6],[157, 190]⟩,
⟨[2, 4, 13, 10, 11, 0, 2],[6, 8, 9, 15, 16, 12, 1, 3, 5, 6],[154, 190, 223]⟩,
⟨[2, 3, 4, 13, 10, 12, 1, 2],[6, 8, 9, 15, 11, 5, 6],[159, 190]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 8, 9, 15, 11, 1, 3, 5, 6],[155, 190]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 8, 9, 15, 11, 15],[167, 190]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 7, 9, 15, 12, 1, 3, 5, 6],[190, 220]⟩,
⟨[2, 4, 13, 10, 11, 16, 2],[6, 8, 9, 15, 0, 1, 3, 5, 6],[190, 210, 225]⟩,
⟨[2, 4, 1, 2],[6, 7, 9, 15, 13, 5, 6],[57, 221]⟩,
⟨[2, 4, 12, 1, 2],[6, 8, 9, 15, 13, 6],[66, 221]⟩,
⟨[2, 3, 4, 3],[6, 7, 9, 15, 13, 5, 6],[59, 221]⟩,
⟨[2, 4, 10, 11, 16, 0, 2],[6, 8, 9, 15, 13, 5, 6],[64, 221]⟩,
⟨[2, 3, 15, 11, 16, 0, 2],[6, 7, 9, 13, 6],[54, 137]⟩,
⟨[2, 3, 4, 13, 10, 12, 0, 2],[6, 7, 6],[104, 190]⟩,
⟨[2, 3, 4, 13, 12, 0, 2],[6, 7, 6],[104, 192]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 6],[104, 183]⟩,
⟨[2, 4, 5, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 7],[46, 83]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 10, 12, 0, 5, 6],[2, 183]⟩,
⟨[2, 3, 5, 7, 9, 15, 2],[6, 8, 14, 10, 11, 16, 0, 11],[8, 212]⟩,
⟨[2, 3, 5, 7, 9, 15, 2],[6, 8, 14, 10, 12, 0, 16, 0],[13, 212]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 2],[6, 8, 14, 10, 12, 0, 13, 6],[10, 225]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 12, 0, 15, 10],[12, 183]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 10, 12, 0, 9],[6, 183]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 2],[6, 8, 14, 10, 12, 0, 8],[5, 225]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 2],[6, 8, 14, 10, 12, 0, 14],[11, 225]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 10, 12, 0, 7],[4, 183]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 2],[6, 8, 14, 10, 12, 0, 6],[3, 225]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 2],[6, 8, 14, 10, 12, 0, 12],[9, 225]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 2],[6, 8, 14, 10, 12, 0, 10],[7, 225]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 1, 2],[6, 8, 14, 10, 12, 0, 6],[3, 224]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 1, 2],[6, 8, 14, 10, 12, 0, 13, 6],[10, 224]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 1, 2],[6, 8, 14, 10, 12, 0, 14],[11, 224]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 1, 2],[6, 8, 14, 10, 12, 0, 10],[7, 224]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 1, 2],[6, 8, 14, 10, 12, 0, 8],[5, 224]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 1, 2],[6, 8, 14, 10, 12, 0, 12],[9, 224]⟩,
⟨[2, 4, 5, 7, 9, 2],[6, 8, 14, 10, 11, 16, 0, 1, 3, 16],[55, 128]⟩,
⟨[2, 4, 5, 7, 15, 11, 16, 0, 2],[6, 8, 9, 10, 12, 1, 3, 9],[48, 110]⟩,
⟨[2, 3, 4, 13, 3],[6, 7, 9, 10, 12, 0, 1, 0],[14, 185]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 8, 9, 10, 11, 16, 9],[192, 232]⟩,
⟨[2, 3, 4, 13, 12, 0, 2],[6, 7, 8, 9, 8],[134, 192]⟩,
⟨[2, 4, 5, 7, 9, 16, 0, 2],[6, 8, 14, 10, 12, 1, 3, 15, 10],[54, 139]⟩,
⟨[2, 3, 4, 13, 12, 1, 2],[6, 7, 9, 6],[132, 192]⟩,
⟨[2, 4, 5, 7, 16, 0, 2],[6, 8, 9, 10, 12, 1, 3, 9],[48, 111]⟩,
⟨[2, 3, 4, 13, 12, 1, 2],[6, 7, 9, 14, 9],[138, 192]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 0, 2],[6, 8, 14, 10, 12, 1, 3, 16, 12],[55, 154]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 13, 5],[6, 8, 14, 10, 12, 0, 6],[3, 235]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 13, 5],[6, 8, 14, 10, 12, 0, 8],[5, 235]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 13, 5],[6, 8, 14, 10, 12, 0, 14],[11, 235]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 1, 2],[6, 8, 14, 10, 12, 0, 13, 6],[10, 155]⟩,
⟨[2, 4, 5, 7, 9, 15, 11, 2],[6, 8, 14, 10, 12, 0, 1, 3, 16, 0],[55, 156]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 1, 2],[6, 8, 14, 10, 12, 0, 4, 13, 6],[1, 155]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 13, 5],[6, 8, 14, 10, 12, 0, 12],[9, 235]⟩,
⟨[2, 3, 5, 7, 9, 15, 11, 16, 13, 5],[6, 8, 14, 10, 12, 0, 10],[7, 235]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 12, 0, 16, 0],[13, 183]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 16, 14],[183, 236]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 16, 10],[183, 233]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 16, 8],[183, 231]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 16, 11],[183, 234]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 8, 14, 10, 11, 16, 6],[183, 229]⟩,
⟨[2, 3, 4, 5, 7, 9, 15, 11, 16, 4],[6, 8, 14, 10, 12, 0, 6],[3, 227]⟩,
⟨[2, 3, 4, 5, 7, 9, 15, 11, 16, 4],[6, 8, 14, 10, 12, 0, 12],[9, 227]⟩,
⟨[2, 3, 4, 5, 7, 9, 15, 11, 16, 4],[6, 8, 14, 10, 12, 0, 10],[7, 227]⟩,
⟨[2, 3, 4, 5, 7, 9, 15, 11, 16, 4],[6, 8, 14, 10, 12, 0, 8],[5, 227]⟩,
⟨[2, 3, 4, 5, 7, 9, 15, 11, 16, 4],[6, 8, 14, 10, 12, 0, 14],[11, 227]⟩,
⟨[2, 3, 2],[6, 7, 8, 14, 10, 11, 16, 4, 5, 6],[44, 227]⟩,
⟨[2, 3, 5, 7, 0, 2],[6, 8, 9, 15, 11, 16, 4, 13, 6],[98, 227]⟩,
⟨[2, 3, 5, 7, 5],[6, 8, 9, 15, 11, 16, 4, 13, 6],[103, 227]⟩,
⟨[2, 3, 5, 7, 10, 12, 1, 2],[6, 8, 9, 15, 11, 16, 4, 13, 6],[105, 227]⟩,
⟨[2, 3, 5, 7, 12, 1, 2],[6, 8, 14, 10, 11, 16, 4, 13, 6],[107, 227]⟩,
⟨[2, 3, 5, 7, 1, 2],[6, 8, 14, 10, 11, 16, 4, 13, 6],[99, 227]⟩,
⟨[2, 3, 5, 11, 12, 0, 2],[6, 7, 9, 15, 16, 4, 13, 6],[78, 223, 227]⟩,
⟨[2, 3, 5, 7, 9, 12, 1, 2],[6, 8, 14, 10, 11, 16, 4, 13, 6],[136, 227]⟩,
⟨[2, 3, 5, 7, 9, 1, 2],[6, 8, 14, 10, 11, 16, 4, 13, 6],[127, 227]⟩,
⟨[2, 3, 5, 7, 9, 15, 1, 2],[6, 8, 14, 10, 11, 16, 4, 13, 6],[211, 227]⟩,
⟨[2, 4, 13, 8, 9, 15, 11, 16, 0, 2],[6, 7, 10, 12, 1, 3, 5, 6],[105, 188]⟩,
⟨[2, 3, 4, 13, 8, 9, 10, 12, 0, 2],[6, 7, 5, 6],[103, 188]⟩,
⟨[2, 4, 13, 8, 9, 15, 11, 16, 0, 2],[6, 7, 12, 1, 3, 5, 6],[107, 188]⟩,
⟨[2, 4, 13, 8, 9, 10, 12, 0, 2],[6, 7, 1, 3, 5, 6],[99, 188]⟩,
⟨[2, 4, 13, 8, 9, 10, 12, 1, 2],[6, 7, 3, 5, 6],[101, 188]⟩,
⟨[2, 4, 5, 7, 9, 15, 4],[6, 8, 14, 10, 12, 0, 1, 3, 0],[42, 214]⟩,
⟨[2, 3, 15, 11, 16, 0, 2],[6, 7, 13, 6],[54, 108]⟩,
⟨[2, 3, 15, 11, 12, 0, 2],[6, 7, 4, 5, 6],[54, 102]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 7, 9, 3, 5, 6],[129, 192]⟩,
⟨[2, 3, 4, 13, 12, 1, 2],[6, 7, 9, 7],[133, 192]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 7, 3, 5, 6],[101, 192]⟩,
⟨[2, 3, 4, 13, 12, 0, 2],[6, 7, 9, 10, 11, 9],[163, 192]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 8, 14, 10, 11, 15, 10],[167, 192]⟩,
⟨[2, 3, 4, 13, 12, 0, 2],[6, 7, 9, 10, 11, 5, 6],[159, 192]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 7, 9, 10, 11, 3, 5, 6],[157, 192]⟩,
⟨[2, 3, 4, 13, 12, 0, 2],[6, 7, 9, 10, 11, 7],[161, 192]⟩,
⟨[2, 4, 14, 2],[6, 7, 9, 10, 12, 1, 3, 5, 6],[67, 198]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 8, 9, 10, 11, 16, 10],[192, 233]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 7, 8, 9, 15, 11, 16, 8],[192, 231]⟩,
⟨[2, 4, 5, 7, 11, 16, 0, 2],[6, 8, 9, 10, 12, 1, 3, 9],[48, 106]⟩,
⟨[2, 4, 13, 1, 2],[6, 7, 3, 5, 6],[101, 183]⟩,
⟨[2, 3, 4, 13, 1, 2],[6, 7, 9, 10, 11, 12, 0, 11],[8, 183]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 15],[12, 192]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 9],[6, 192]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 5, 6],[2, 192]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 7],[4, 192]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 3, 5, 6],[0, 192]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 8, 14, 3, 5, 6],[190, 199]⟩,
⟨[2, 4, 5, 15, 11, 16, 0, 2],[6, 7, 9, 10, 12, 1, 3, 7],[46, 82]⟩,
⟨[2, 4, 13, 10, 11, 16, 2],[6, 7, 9, 0, 1, 3, 5, 6],[126, 190, 225]⟩,
⟨[2, 3, 4, 13, 12, 1, 2],[6, 7, 9, 5, 6],[131, 192]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 16],[13, 192]⟩,
⟨[2, 4, 13, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 11],[8, 192]⟩,
⟨[2, 4, 13, 14, 9, 11, 16, 0, 2],[6, 7, 15, 10, 12, 1, 3, 5, 6],[110, 135, 193]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 9],[6, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 5, 6],[2, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 3, 5, 6],[0, 188]⟩,
⟨[2, 4, 13, 8, 14, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 15],[12, 188]⟩,
⟨[2, 3, 4, 13, 8, 14, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 7],[4, 188]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 7, 12, 1, 3, 5, 6],[107, 190]⟩,
⟨[2, 3, 4, 13, 10, 12, 0, 2],[6, 7, 5, 6],[103, 190]⟩,
⟨[2, 4, 13, 10, 12, 1, 2],[6, 7, 3, 5, 6],[101, 190]⟩,
⟨[2, 4, 13, 10, 12, 0, 2],[6, 7, 1, 3, 5, 6],[99, 190]⟩,
⟨[2, 4, 13, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 15],[12, 190]⟩,
⟨[2, 3, 4, 13, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 7],[4, 190]⟩,
⟨[2, 4, 13, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 3, 5, 6],[0, 190]⟩,
⟨[2, 4, 13, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 9],[6, 190]⟩,
⟨[2, 4, 13, 10, 12, 1, 2],[6, 7, 9, 15, 11, 16, 0, 5, 6],[2, 190]⟩,
⟨[2, 3, 5, 7, 15, 10, 12, 1, 2],[6, 8, 9, 11, 13, 6],[110, 135, 165]⟩,
⟨[2, 4, 13, 10, 11, 4],[6, 8, 14, 16, 0, 1, 3, 5, 6],[158, 190, 209]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 8, 14, 1, 3, 5, 6],[190, 197]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 8, 14, 12, 1, 3, 5, 6],[190, 206]⟩,
⟨[2, 4, 13, 10, 11, 16, 0, 2],[6, 8, 14, 5, 6],[190, 201]⟩,
⟨[2, 3, 5, 7, 9, 10, 12, 0, 2],[6, 8, 14, 11, 4, 13, 6],[158, 205]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 7, 9, 15, 11, 16, 14, 9],[192, 236]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 8, 14, 10, 11, 16, 11],[192, 234]⟩,
⟨[2, 4, 13, 12, 0, 2],[6, 7, 9, 15, 11, 16, 6],[192, 229]⟩]

private def bits30730 (M : List (List Nat)) (k : Nat) : Bool :=
  let e := edges.getD k (0,0)
  decide (e.2 ∈ M.getD e.1 [])

private theorem bitEq30730 (M : List (List Nat)) (k : Nat) (_hk : k < 238) :
    bits30730 M k = true ↔
      (edges.getD k (0,0)).2 ∈ M.getD (edges.getD k (0,0)).1 [] := by
  simp only [bits30730, decide_eq_true_eq]

private def groupOK (g : Group30730) : Bool :=
  decide (g.v < 17) &&
    (List.range 17).all (fun w => if w ≠ g.v ∧ w ≠ g.a ∧ w ≠ g.b then
      g.indices.any (fun k => decide (k < 238 ∧ edges.getD k (0,0) = (g.v,w)))
    else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem groupsOK : gs.all groupOK = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem groupsER : gs.map Group30730.indices = ER := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rowsHit (M : List (List Nat))
    (hm : ∀ v : Nat, v < 17 →
      (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ER.all (fun r => r.any (bits30730 M)) = true := by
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
  refine List.any_eq_true.mpr ⟨k,hk,(bitEq30730 M k hp.1).mpr ?_⟩
  rw [hp.2]
  exact hw

private def canUse (t : List Nat) (u w : Nat) : Bool :=
  decide (w ∈ baseN.getD u []) ||
    t.any (fun i => decide (i < 238 ∧ edges.getD i (0,0) = (u,w)))

private def succOK (t P : List Nat) : Bool :=
  P.all (fun u => P.any (fun w => canUse t u w))

private def certOK (c : Cert30730) : Bool :=
  decide (2 ∈ c.p) && (decide (6 ∈ c.q) &&
    (succOK c.inds c.p && (succOK c.inds c.q &&
      c.p.all (fun u => decide (u ∉ c.q)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certsOK : cs.all certOK = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certsTS : cs.map Cert30730.inds = TS := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem succ_sound (M : List (List Nat)) (t P : List Nat)
    (base : ∀ u w : Nat, w ∈ baseN.getD u [] → w ∈ M.getD u [])
    (hit : t.all (bits30730 M) = true) (cert : succOK t P = true) :
    ∀ u ∈ P, ∃ w ∈ P, w ∈ M.getD u [] := by
  intro u hu
  obtain ⟨w,hw,huw⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert u hu)
  refine ⟨w,hw,?_⟩
  simp only [canUse, Bool.or_eq_true, decide_eq_true_eq] at huw
  rcases huw with hB | he
  · exact base u w hB
  · obtain ⟨k,hk,hkw⟩ := List.any_eq_true.mp he
    have hg := of_decide_eq_true hkw
    have hp := (bitEq30730 M k hg.1).mp (List.all_eq_true.mp hit k hk)
    rw [hg.2] at hp
    exact hp

end PEqualNP.Outside.L_lib_30730

open PEqualNP.Outside.L_lib_30730 in
open PEqualNP.Outside.L_lib_30730.K30730 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_30730 :
  let N : List (List Nat) :=
    [[1, 2], [2, 3], [3, 4], [4, 5], [5, 13], [6, 7], [7, 8], [8, 9], [9, 14], [10, 15], [11, 12], [12, 16], [0, 1], [5, 6], [9, 10], [10, 11], [0, 12]]
  ∀ M : List (List Nat), M.length = 17 →
    (∀ v : Nat, v < 17 →
      (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 6 ∧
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
  have hh := trustedCover30730 (bits30730 M) (rowsHit M (fun v hv => (hM v hv).2))
  rw [← certsTS] at hh
  obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp hh
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  have good := List.all_eq_true.mp certsOK c hc
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at good
  exact two_of_sink_free M c.p c.q 2 6 good.1 good.2.1
    (succ_sound M c.inds c.p hb hit good.2.2.1)
    (succ_sound M c.inds c.q hb hit good.2.2.2.1)
    (fun u hu => of_decide_eq_true (List.all_eq_true.mp good.2.2.2.2 u hu))



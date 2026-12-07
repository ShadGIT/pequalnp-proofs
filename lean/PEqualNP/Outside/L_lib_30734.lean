import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_30734
private def ER : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71], [72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107], [108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143], [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179], [180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215]]
private def TS : List (List Nat) := [[180], [144], [145], [108], [109], [110], [111], [112], [113], [114], [115], [116], [117], [118], [119], [120], [121], [122], [123], [124], [125], [126], [127], [128], [129], [130], [131], [132], [133], [134], [135], [136], [137], [138], [139], [140], [141], [142], [143]]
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
private def f1 : R.F := baseF.push []
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem step1 : R.propRun baseF (List.map R.flip []) [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 3] = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem trustedCover30734 (b : Nat → Bool) (h : ER.all (fun r => r.any b) = true) :
  TS.any (fun t => t.all b) = true := by
  by_contra ht
  have m0 : R.Model b baseF := initial b h ht
  have bad := R.rup b baseF m0 [] _ step1
  simp [R.Sat] at bad

namespace K30734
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
    (hs : 3 ≤ A.toFinset.card) (hx : ∀ w ∈ A, w < 39 ∧ w ≠ v) :
    ∃ w ∈ A, w < 39 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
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
end K30734

open K30734
private def baseN : List (List Nat) := [[3, 4], [31, 32], [37, 38], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 26, 27], [2, 27, 28], [1, 28, 29], [2, 29, 30], [1, 2, 30], [1, 2], [2, 32, 33], [0, 33, 34], [2, 34, 35], [0, 35, 36], [0, 2, 36], [0, 2], [0, 1, 38], [0, 1]]
private def edges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 19), (0, 20), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (0, 26), (0, 27), (0, 28), (0, 29), (0, 30), (0, 31), (0, 32), (0, 33), (0, 34), (0, 35), (0, 36), (0, 37), (0, 38), (1, 0), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (1, 30), (1, 33), (1, 34), (1, 35), (1, 36), (1, 37), (1, 38), (2, 0), (2, 1), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (2, 16), (2, 17), (2, 18), (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (2, 24), (2, 25), (2, 26), (2, 27), (2, 28), (2, 29), (2, 30), (2, 31), (2, 32), (2, 33), (2, 34), (2, 35), (2, 36), (30, 0), (30, 3), (30, 4), (30, 5), (30, 6), (30, 7), (30, 8), (30, 9), (30, 10), (30, 11), (30, 12), (30, 13), (30, 14), (30, 15), (30, 16), (30, 17), (30, 18), (30, 19), (30, 20), (30, 21), (30, 22), (30, 23), (30, 24), (30, 25), (30, 26), (30, 27), (30, 28), (30, 29), (30, 31), (30, 32), (30, 33), (30, 34), (30, 35), (30, 36), (30, 37), (30, 38), (36, 1), (36, 3), (36, 4), (36, 5), (36, 6), (36, 7), (36, 8), (36, 9), (36, 10), (36, 11), (36, 12), (36, 13), (36, 14), (36, 15), (36, 16), (36, 17), (36, 18), (36, 19), (36, 20), (36, 21), (36, 22), (36, 23), (36, 24), (36, 25), (36, 26), (36, 27), (36, 28), (36, 29), (36, 30), (36, 31), (36, 32), (36, 33), (36, 34), (36, 35), (36, 37), (36, 38), (38, 2), (38, 3), (38, 4), (38, 5), (38, 6), (38, 7), (38, 8), (38, 9), (38, 10), (38, 11), (38, 12), (38, 13), (38, 14), (38, 15), (38, 16), (38, 17), (38, 18), (38, 19), (38, 20), (38, 21), (38, 22), (38, 23), (38, 24), (38, 25), (38, 26), (38, 27), (38, 28), (38, 29), (38, 30), (38, 31), (38, 32), (38, 33), (38, 34), (38, 35), (38, 36), (38, 37)]
structure Group30734 where
  v : Nat
  a : Nat
  b : Nat
  indices : List Nat
private def gs : List Group30734 := [⟨0,3,4,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,⟨1,31,32,[36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]⟩,⟨2,37,38,[72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107]⟩,⟨30,1,2,[108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]⟩,⟨36,0,2,[144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]⟩,⟨38,0,1,[180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215]⟩]
structure Cert30734 where
  p : List Nat
  q : List Nat
  inds : List Nat
private def cs : List Cert30734 := [
⟨[1, 32, 0, 3, 1],[4, 2, 37, 38, 2],[180]⟩,
⟨[1, 31, 32, 34, 36, 1],[4, 2, 38, 0, 4],[144]⟩,
⟨[1, 31, 32, 34, 36, 3, 1],[4, 2, 38, 0, 4],[145]⟩,
⟨[1, 31, 2, 37, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 0, 4],[108]⟩,
⟨[1, 31, 2, 37, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 3, 4],[109]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 4],[110]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 26, 28, 30, 5],[111]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 6],[112]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 26, 28, 30, 7],[113]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 8],[114]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 26, 28, 30, 9],[115]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 7, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 10],[116]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 26, 28, 30, 11],[117]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 12],[118]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 26, 28, 30, 13],[119]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 14],[120]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 26, 28, 30, 15],[121]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 16],[122]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 17, 19, 21, 23, 25, 26, 28, 30, 17],[123]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 18],[124]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 26, 28, 30, 19],[125]⟩,
⟨[1, 31, 33, 34, 0, 3, 1],[4, 6, 8, 10, 11, 13, 15, 17, 19, 20, 22, 24, 26, 28, 30, 20],[126]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 26, 28, 30, 21],[127]⟩,
⟨[1, 31, 33, 34, 0, 3, 1],[4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 22, 24, 26, 28, 30, 22],[128]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 11, 13, 15, 17, 18, 20, 22, 23, 25, 26, 28, 30, 23],[129]⟩,
⟨[1, 31, 33, 34, 0, 3, 1],[4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 22, 24, 26, 28, 30, 24],[130]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 25],[131]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 26],[132]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 27, 29, 30, 27],[133]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 28],[134]⟩,
⟨[1, 31, 32, 0, 3, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 29, 30, 29],[135]⟩,
⟨[1, 32, 34, 36, 2, 38, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 31, 33, 35, 0, 4],[136]⟩,
⟨[1, 31, 2, 38, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 32, 0, 4],[137]⟩,
⟨[1, 31, 2, 38, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 33, 34, 0, 4],[138]⟩,
⟨[1, 31, 2, 38, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 34, 0, 4],[139]⟩,
⟨[1, 31, 2, 38, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 35, 0, 4],[140]⟩,
⟨[1, 31, 2, 37, 1],[4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 25, 26, 28, 30, 36, 0, 4],[141]⟩,
⟨[1, 31, 2, 38, 1],[4, 6, 8, 10, 12, 14, 16, 17, 19, 21, 23, 25, 27, 28, 30, 37, 0, 4],[142]⟩,
⟨[1, 31, 2, 37, 1],[4, 6, 8, 10, 12, 14, 16, 17, 19, 21, 23, 25, 26, 28, 30, 38, 0, 4],[143]⟩]

private def bits30734 (M : List (List Nat)) (k : Nat) : Bool :=
  let e := edges.getD k (0,0)
  decide (e.2 ∈ M.getD e.1 [])

private theorem bitEq30734 (M : List (List Nat)) (k : Nat) (_hk : k < 216) :
    bits30734 M k = true ↔
      (edges.getD k (0,0)).2 ∈ M.getD (edges.getD k (0,0)).1 [] := by
  simp only [bits30734, decide_eq_true_eq]

private def groupOK (g : Group30734) : Bool :=
  decide (g.v < 39) &&
    (List.range 39).all (fun w => if w ≠ g.v ∧ w ≠ g.a ∧ w ≠ g.b then
      g.indices.any (fun k => decide (k < 216 ∧ edges.getD k (0,0) = (g.v,w)))
    else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem groupsOK : gs.all groupOK = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem groupsER : gs.map Group30734.indices = ER := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rowsHit (M : List (List Nat))
    (hm : ∀ v : Nat, v < 39 →
      (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ER.all (fun r => r.any (bits30734 M)) = true := by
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
  refine List.any_eq_true.mpr ⟨k,hk,(bitEq30734 M k hp.1).mpr ?_⟩
  rw [hp.2]
  exact hw

private def canUse (t : List Nat) (u w : Nat) : Bool :=
  decide (w ∈ baseN.getD u []) ||
    t.any (fun i => decide (i < 216 ∧ edges.getD i (0,0) = (u,w)))

private def succOK (t P : List Nat) : Bool :=
  P.all (fun u => P.any (fun w => canUse t u w))

private def certOK (c : Cert30734) : Bool :=
  decide (1 ∈ c.p) && (decide (4 ∈ c.q) &&
    (succOK c.inds c.p && (succOK c.inds c.q &&
      c.p.all (fun u => decide (u ∉ c.q)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certsOK : cs.all certOK = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certsTS : cs.map Cert30734.inds = TS := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem succ_sound (M : List (List Nat)) (t P : List Nat)
    (base : ∀ u w : Nat, w ∈ baseN.getD u [] → w ∈ M.getD u [])
    (hit : t.all (bits30734 M) = true) (cert : succOK t P = true) :
    ∀ u ∈ P, ∃ w ∈ P, w ∈ M.getD u [] := by
  intro u hu
  obtain ⟨w,hw,huw⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert u hu)
  refine ⟨w,hw,?_⟩
  simp only [canUse, Bool.or_eq_true, decide_eq_true_eq] at huw
  rcases huw with hB | he
  · exact base u w hB
  · obtain ⟨k,hk,hkw⟩ := List.any_eq_true.mp he
    have hg := of_decide_eq_true hkw
    have hp := (bitEq30734 M k hg.1).mp (List.all_eq_true.mp hit k hk)
    rw [hg.2] at hp
    exact hp

end PEqualNP.Outside.L_lib_30734

open PEqualNP.Outside.L_lib_30734 in
open PEqualNP.Outside.L_lib_30734.K30734 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_30734 :
  let N : List (List Nat) :=
    [[3, 4], [31, 32], [37, 38], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 26, 27], [2, 27, 28], [1, 28, 29], [2, 29, 30], [1, 2, 30], [1, 2], [2, 32, 33], [0, 33, 34], [2, 34, 35], [0, 35, 36], [0, 2, 36], [0, 2], [0, 1, 38], [0, 1]]
  ∀ M : List (List Nat), M.length = 39 →
    (∀ v : Nat, v < 39 →
      (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : Nat, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : Nat, p i ≠ q j) := by
  dsimp only
  intro M hlen hM
  have hb : ∀ u w : Nat, w ∈ baseN.getD u [] → w ∈ M.getD u [] := by
    intro u w hw
    by_cases h : u < 39
    · exact (hM u h).1 w hw
    · have h' : baseN[u]? = none := List.getElem?_eq_none (by exact Nat.le_of_not_gt h)
      simp [List.getD_eq_getElem?_getD, h'] at hw
  have hh := trustedCover30734 (bits30734 M) (rowsHit M (fun v hv => (hM v hv).2))
  rw [← certsTS] at hh
  obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp hh
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  have good := List.all_eq_true.mp certsOK c hc
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at good
  exact two_of_sink_free M c.p c.q 1 4 good.1 good.2.1
    (succ_sound M c.inds c.p hb hit good.2.2.1)
    (succ_sound M c.inds c.q hb hit good.2.2.2.1)
    (fun u hu => of_decide_eq_true (List.all_eq_true.mp good.2.2.2.2 u hu))



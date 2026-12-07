import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_30736
private def ER : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61], [62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92], [93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123], [124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154], [155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185]]
private def TS : List (List Nat) := [[155], [124], [125], [93], [94], [95], [96], [97], [98], [99], [100], [101], [102], [103], [104], [105], [106], [107], [108], [109], [110], [111], [112], [113], [114], [115], [116], [117], [118], [119], [120], [121], [122], [123]]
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
private theorem step1 : R.propRun baseF (List.map R.flip []) [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 3] = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem trustedCover30736 (b : Nat → Bool) (h : ER.all (fun r => r.any b) = true) :
  TS.any (fun t => t.all b) = true := by
  by_contra ht
  have m0 : R.Model b baseF := initial b h ht
  have bad := R.rup b baseF m0 [] _ step1
  simp [R.Sat] at bad

namespace K30736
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
    (hs : 3 ≤ A.toFinset.card) (hx : ∀ w ∈ A, w < 34 ∧ w ≠ v) :
    ∃ w ∈ A, w < 34 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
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
end K30736

open K30736
private def baseN : List (List Nat) := [[3, 4], [27, 28], [29, 30], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 2, 26], [1, 2], [0, 2, 28], [0, 2], [0, 30, 31], [1, 31, 32], [0, 32, 33], [0, 1, 33], [0, 1]]
private def edges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 19), (0, 20), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (0, 26), (0, 27), (0, 28), (0, 29), (0, 30), (0, 31), (0, 32), (0, 33), (1, 0), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 29), (1, 30), (1, 31), (1, 32), (1, 33), (2, 0), (2, 1), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (2, 16), (2, 17), (2, 18), (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (2, 24), (2, 25), (2, 26), (2, 27), (2, 28), (2, 31), (2, 32), (2, 33), (26, 0), (26, 3), (26, 4), (26, 5), (26, 6), (26, 7), (26, 8), (26, 9), (26, 10), (26, 11), (26, 12), (26, 13), (26, 14), (26, 15), (26, 16), (26, 17), (26, 18), (26, 19), (26, 20), (26, 21), (26, 22), (26, 23), (26, 24), (26, 25), (26, 27), (26, 28), (26, 29), (26, 30), (26, 31), (26, 32), (26, 33), (28, 1), (28, 3), (28, 4), (28, 5), (28, 6), (28, 7), (28, 8), (28, 9), (28, 10), (28, 11), (28, 12), (28, 13), (28, 14), (28, 15), (28, 16), (28, 17), (28, 18), (28, 19), (28, 20), (28, 21), (28, 22), (28, 23), (28, 24), (28, 25), (28, 26), (28, 27), (28, 29), (28, 30), (28, 31), (28, 32), (28, 33), (33, 2), (33, 3), (33, 4), (33, 5), (33, 6), (33, 7), (33, 8), (33, 9), (33, 10), (33, 11), (33, 12), (33, 13), (33, 14), (33, 15), (33, 16), (33, 17), (33, 18), (33, 19), (33, 20), (33, 21), (33, 22), (33, 23), (33, 24), (33, 25), (33, 26), (33, 27), (33, 28), (33, 29), (33, 30), (33, 31), (33, 32)]
structure Group30736 where
  v : Nat
  a : Nat
  b : Nat
  indices : List Nat
private def gs : List Group30736 := [⟨0,3,4,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,⟨1,27,28,[31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]⟩,⟨2,29,30,[62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,⟨26,1,2,[93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123]⟩,⟨28,0,2,[124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154]⟩,⟨33,0,1,[155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185]⟩]
structure Cert30736 where
  p : List Nat
  q : List Nat
  inds : List Nat
private def cs : List Cert30736 := [
⟨[1, 28, 0, 4, 5, 1],[26, 2, 29, 31, 33, 2],[155]⟩,
⟨[1, 27, 28, 1],[26, 2, 29, 0, 4, 2],[124]⟩,
⟨[1, 27, 28, 3, 1],[26, 2, 29, 0, 4, 2],[125]⟩,
⟨[1, 27, 2, 30, 1],[26, 0, 4, 6, 8, 10, 12, 13, 15, 17, 19, 21, 23, 24, 26],[93]⟩,
⟨[1, 27, 2, 30, 1],[26, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24, 26],[94]⟩,
⟨[1, 27, 0, 3, 1],[26, 4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 24, 26],[95]⟩,
⟨[1, 27, 0, 3, 1],[26, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24, 26],[96]⟩,
⟨[1, 27, 0, 3, 1],[26, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 24, 26],[97]⟩,
⟨[1, 28, 0, 3, 1],[26, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24, 26],[98]⟩,
⟨[1, 27, 0, 3, 1],[26, 8, 10, 12, 14, 16, 18, 20, 21, 23, 24, 26],[99]⟩,
⟨[1, 27, 0, 3, 1],[26, 9, 11, 13, 15, 17, 19, 21, 23, 24, 26],[100]⟩,
⟨[1, 27, 0, 3, 1],[26, 10, 12, 14, 16, 18, 20, 21, 23, 24, 26],[101]⟩,
⟨[1, 28, 0, 3, 1],[26, 11, 13, 15, 17, 19, 21, 23, 24, 26],[102]⟩,
⟨[1, 27, 0, 3, 1],[26, 12, 14, 16, 18, 20, 21, 23, 24, 26],[103]⟩,
⟨[1, 27, 0, 3, 1],[26, 13, 15, 17, 19, 21, 23, 24, 26],[104]⟩,
⟨[1, 27, 0, 3, 1],[26, 14, 16, 18, 20, 21, 23, 24, 26],[105]⟩,
⟨[1, 28, 0, 3, 1],[26, 15, 17, 19, 21, 23, 24, 26],[106]⟩,
⟨[1, 28, 0, 3, 1],[26, 16, 18, 20, 21, 23, 24, 26],[107]⟩,
⟨[1, 28, 0, 4, 5, 1],[26, 17, 19, 21, 23, 24, 26],[108]⟩,
⟨[1, 28, 0, 3, 1],[26, 18, 20, 22, 24, 26],[109]⟩,
⟨[1, 28, 0, 3, 1],[26, 19, 21, 23, 24, 26],[110]⟩,
⟨[1, 27, 0, 4, 5, 1],[26, 20, 22, 24, 26],[111]⟩,
⟨[1, 27, 0, 4, 5, 1],[26, 21, 23, 24, 26],[112]⟩,
⟨[1, 27, 0, 3, 1],[26, 22, 24, 26],[113]⟩,
⟨[1, 27, 0, 3, 1],[26, 23, 24, 26],[114]⟩,
⟨[1, 27, 0, 3, 1],[26, 24, 26],[115]⟩,
⟨[1, 27, 0, 3, 1],[26, 25, 26],[116]⟩,
⟨[1, 28, 2, 30, 1],[26, 27, 0, 4, 6, 8, 10, 12, 13, 15, 17, 19, 21, 23, 24, 26],[117]⟩,
⟨[1, 27, 2, 30, 1],[26, 28, 0, 4, 6, 8, 10, 12, 13, 15, 17, 19, 21, 23, 24, 26],[118]⟩,
⟨[1, 27, 2, 30, 1],[26, 29, 0, 4, 6, 8, 10, 12, 13, 15, 17, 19, 21, 23, 24, 26],[119]⟩,
⟨[1, 28, 2, 29, 31, 33, 1],[26, 30, 32, 0, 4, 6, 8, 10, 12, 13, 15, 17, 19, 21, 23, 25, 26],[120]⟩,
⟨[1, 27, 2, 30, 1],[26, 31, 0, 4, 6, 8, 10, 12, 13, 15, 17, 18, 20, 22, 24, 26],[121]⟩,
⟨[1, 27, 2, 30, 1],[26, 32, 0, 4, 6, 8, 10, 12, 13, 15, 17, 18, 20, 22, 23, 25, 26],[122]⟩,
⟨[1, 27, 2, 30, 1],[26, 33, 0, 4, 6, 8, 10, 12, 13, 15, 17, 19, 21, 23, 25, 26],[123]⟩]

private def bits30736 (M : List (List Nat)) (k : Nat) : Bool :=
  let e := edges.getD k (0,0)
  decide (e.2 ∈ M.getD e.1 [])

private theorem bitEq30736 (M : List (List Nat)) (k : Nat) (_hk : k < 186) :
    bits30736 M k = true ↔
      (edges.getD k (0,0)).2 ∈ M.getD (edges.getD k (0,0)).1 [] := by
  simp only [bits30736, decide_eq_true_eq]

private def groupOK (g : Group30736) : Bool :=
  decide (g.v < 34) &&
    (List.range 34).all (fun w => if w ≠ g.v ∧ w ≠ g.a ∧ w ≠ g.b then
      g.indices.any (fun k => decide (k < 186 ∧ edges.getD k (0,0) = (g.v,w)))
    else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem groupsOK : gs.all groupOK = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem groupsER : gs.map Group30736.indices = ER := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rowsHit (M : List (List Nat))
    (hm : ∀ v : Nat, v < 34 →
      (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ER.all (fun r => r.any (bits30736 M)) = true := by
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
  refine List.any_eq_true.mpr ⟨k,hk,(bitEq30736 M k hp.1).mpr ?_⟩
  rw [hp.2]
  exact hw

private def canUse (t : List Nat) (u w : Nat) : Bool :=
  decide (w ∈ baseN.getD u []) ||
    t.any (fun i => decide (i < 186 ∧ edges.getD i (0,0) = (u,w)))

private def succOK (t P : List Nat) : Bool :=
  P.all (fun u => P.any (fun w => canUse t u w))

private def certOK (c : Cert30736) : Bool :=
  decide (1 ∈ c.p) && (decide (26 ∈ c.q) &&
    (succOK c.inds c.p && (succOK c.inds c.q &&
      c.p.all (fun u => decide (u ∉ c.q)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certsOK : cs.all certOK = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certsTS : cs.map Cert30736.inds = TS := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem succ_sound (M : List (List Nat)) (t P : List Nat)
    (base : ∀ u w : Nat, w ∈ baseN.getD u [] → w ∈ M.getD u [])
    (hit : t.all (bits30736 M) = true) (cert : succOK t P = true) :
    ∀ u ∈ P, ∃ w ∈ P, w ∈ M.getD u [] := by
  intro u hu
  obtain ⟨w,hw,huw⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert u hu)
  refine ⟨w,hw,?_⟩
  simp only [canUse, Bool.or_eq_true, decide_eq_true_eq] at huw
  rcases huw with hB | he
  · exact base u w hB
  · obtain ⟨k,hk,hkw⟩ := List.any_eq_true.mp he
    have hg := of_decide_eq_true hkw
    have hp := (bitEq30736 M k hg.1).mp (List.all_eq_true.mp hit k hk)
    rw [hg.2] at hp
    exact hp

end PEqualNP.Outside.L_lib_30736

open PEqualNP.Outside.L_lib_30736 in
open PEqualNP.Outside.L_lib_30736.K30736 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_30736 :
  let N : List (List Nat) :=
    [[3, 4], [27, 28], [29, 30], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 2, 26], [1, 2], [0, 2, 28], [0, 2], [0, 30, 31], [1, 31, 32], [0, 32, 33], [0, 1, 33], [0, 1]]
  ∀ M : List (List Nat), M.length = 34 →
    (∀ v : Nat, v < 34 →
      (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 26 ∧
      (∀ i : Nat, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : Nat, p i ≠ q j) := by
  dsimp only
  intro M hlen hM
  have hb : ∀ u w : Nat, w ∈ baseN.getD u [] → w ∈ M.getD u [] := by
    intro u w hw
    by_cases h : u < 34
    · exact (hM u h).1 w hw
    · have h' : baseN[u]? = none := List.getElem?_eq_none (by exact Nat.le_of_not_gt h)
      simp [List.getD_eq_getElem?_getD, h'] at hw
  have hh := trustedCover30736 (bits30736 M) (rowsHit M (fun v hv => (hM v hv).2))
  rw [← certsTS] at hh
  obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp hh
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  have good := List.all_eq_true.mp certsOK c hc
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at good
  exact two_of_sink_free M c.p c.q 1 26 good.1 good.2.1
    (succ_sound M c.inds c.p hb hit good.2.2.1)
    (succ_sound M c.inds c.q hb hit good.2.2.2.1)
    (fun u hu => of_decide_eq_true (List.all_eq_true.mp good.2.2.2.2 u hu))



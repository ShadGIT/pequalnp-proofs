import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88639

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 104
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 52 := ((x >>> 52) ^^^ x).setWidth 52
def cuts (ws : List W) : BitVec 52 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 52) ++ (0 : BitVec 52)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 52) (w : W) : Prop :=
  w.getLsbD (52+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 52) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 52+i.val < 104 := by omega
  have hi' : i.val < 104 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 52) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 52)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (v : W) : List W → List W
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertW v xs

def ordered (ws : List W) := ws.foldr insertW []

theorem insertW_perm (v : W) (ws : List W) : (insertW v ws).Perm (v :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insertW]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem ordered_perm (ws : List W) : (ordered ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih => exact (insertW_perm x (ordered xs)).trans (ih.cons x)

def children (k : ℕ) (ws : List W) : List (List W) := (pairs ws).flatMap fun (a,b,r) =>
  (ops a b).flatMap fun z =>
    (keepChoices a b r).filterMap fun kept =>
      if kept.length ≤ k ∧ cuts (z :: kept) = -1 then some (ordered (z :: kept)) else none

def earlier : List W → List W → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: r => if a = b then earlier l r else decide (a.toNat < b.toNat)

def containsKey (q : List W) : BinaryTree (List W) → Bool
  | .nil => false
  | .node a l r => if q = a then true else if earlier q a then containsKey q l else containsKey q r

def everyKey (f : List W → Bool) : BinaryTree (List W) → Bool
  | .nil => true
  | .node a l r => f a && everyKey f l && everyKey f r

theorem every_at {f : List W → Bool} {q : List W} (tr : BinaryTree (List W))
    (ha : everyKey f tr = true) (hm : containsKey q tr = true) : f q = true := by
  induction tr with
  | nil => contradiction
  | node a l r il ir =>
    simp only [everyKey,Bool.and_eq_true] at ha
    simp only [containsKey] at hm
    split at hm
    next e => simpa [e] using ha.1.1
    next e =>
      split at hm
      · exact il ha.1.2 hm
      · exact ir ha.2 hm

def Closed (k : Nat) (tr : BinaryTree (List W)) : Prop :=
  ∀ (g : W), g = goal ∨ g = ~~~goal → ∀ ws : List W,
    ws.Nodup → ws.length ≤ 9 → containsKey ws tr = true → ¬ live basicOps g k ws.toFinset

def doneTest (s : List W) : Bool := s == [goal] || s == [~~~goal]

theorem closed_nil (tr : BinaryTree (List W)) (hc : everyKey (fun q => !doneTest q) tr = true) :
    Closed 0 tr := by
  intro g hg ws hn hl hm h
  have hy := every_at tr hc hm
  have eq := singleton_list hn h
  rcases hg with rfl | rfl <;> simp [eq,doneTest] at hy

def rowOK (k : Nat) (tr : BinaryTree (List W)) (ws : List W) :=
  !doneTest ws && (children k ws).all (fun child => containsKey child tr)

theorem perm_set {u v : List W} (p : u.Perm v) : u.toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (p.mem_iff : a ∈ u ↔ a ∈ v)

theorem closed_next (k : Nat) (hk : k < 9) (tr next : BinaryTree (List W))
    (hnext : Closed k next) (hc : everyKey (rowOK k next) tr = true) :
    Closed (k+1) tr := by
  intro g hg ws hn hl hm h
  have hy := every_at tr hc hm
  simp only [rowOK,Bool.and_eq_true,List.all_eq_true] at hy
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · have eq := singleton_list hn done
    rcases hg with rfl | rfl <;> simp [eq,doneTest] at hy
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (hp : ws.Perm (a :: b :: r)) (hmem : (a,b,r) ∈ pairs ws)
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
      obtain ⟨kept, hkeep, hnk, hfin⟩ := recover_kept hp hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hraw : live basicOps g k (z :: kept).toFinset := by simpa [hfin] using tail
      have hc := live_card hraw
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have hp' := ordered_perm (z :: kept)
      have mem : ordered (z :: kept) ∈ children k ws := by
        apply List.mem_flatMap.mpr
        refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
        exact List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ k by omega,cuts_full hg hraw]⟩
      have sz : (ordered (z :: kept)).length ≤ 9 := by rw [hp'.length_eq]; simp only [List.length_cons]; omega
      apply hnext g hg _ (hp'.nodup_iff.mpr hnd) sz (hy.2 _ mem)
      rwa [perm_set hp']
    rcases hm with direct | swap
    · exact go hp direct hs hz
    · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)

def startOK (n : Nat) (tr : BinaryTree (List W)) (ws : List W) : Bool :=
  !(decide (ws.length ≤ n+1) && (cuts ws == -1)) || containsKey (ordered ws) tr

theorem no_build (n : Nat) (tr : BinaryTree (List W)) (ins : List W) (nd : ins.Nodup)
    (small : ins.length ≤ 9) (hc : Closed n tr) (hi : ins.sublists.all (startOK n tr) = true)
    (g : W) (hg : g = goal ∨ g = ~~~goal) : ¬ build basicOps g n ins.toFinset := by
  intro hb
  classical
  obtain ⟨s,hs,hl⟩ := compress hb
  let ws := ins.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd := nd.filter (fun u => decide (u ∈ s))
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have size := live_card hl'
  rw [List.toFinset_card_of_nodup (show ws.Nodup from hnd)] at size
  have sub : ws.Sublist ins := List.filter_sublist ..
  have key := List.all_eq_true.mp hi ws (List.mem_sublists.mpr sub)
  have perm := ordered_perm ws
  apply hc g hg (ordered ws) (perm.nodup_iff.mpr hnd) (by rw [perm.length_eq]; exact sub.length_le.trans small) ?_
  · rwa [perm_set perm]
  · simpa [startOK,size,cuts_full hg hl'] using key

open PEqualNP.CircuitLowerBounds

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 104 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 104)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 104) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 104) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem evalAnd (xs : List Bool) : GateOp.and.eval xs = xs.all id := rfl
theorem evalOr (xs : List Bool) : GateOp.or.eval xs = xs.any id := rfl
theorem evalNot (xs : List Bool) : GateOp.not.eval xs = !(xs.headD false) := rfl

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 104) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#104)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, evalAnd, evalOr, evalNot, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      BitVec.getElem_zero,bit0,Bool.not_false] <;> rfl

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by rw [eq, BitVec.not_not]), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩
theorem bound_from_search (T n : ℕ) (ins : List W) (nd : ins.Nodup)
    (row : ∀ j : Fin 104, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
    (width : ins.length = 6) (rejection : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z n ins.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0)) : n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ ins, holds ins.toFinset u := fun u hu =>
    .inr (.inr ⟨u,List.mem_toFinset.mpr hu,.inl rfl⟩)
  have evaluate (k : Fin 104) :
      (gs.foldl step (ins.map (bit k))).getD o false = bit k goal := by
    let x (i : Fin 6) : Bool := bit k (ins.getD i.val 0)
    have same : List.ofFn x = ins.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < ins.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (ins.map (bit k)) = bit k goal
    rw [← same, he]
    exact row k
  obtain ⟨t,ht,run⟩ := compile gs o hg ins ins.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a ins.toFinset) : build basicOps t b ins.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact rejection t ht (lift low run)

theorem replace (T m : ℕ) (ins : List W) (nd : ins.Nodup)
    (row : ∀ j : Fin 104, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
    (width : ins.length = 6) (rejection : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z (m-2) ins.toFinset)
    (upper : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
      ∧ gs.length = m ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
        Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0))
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0)) :
    ∃ (ds : List Gate) (p : ℕ), (∀ g ∈ ds, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
      ∧ ds.length ≤ gs.length ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨ds,p⟩ (List.ofFn x) =
        Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  by_cases present : ∃ g ∈ gs, g.op = .not
  · obtain ⟨g,hm,hn⟩ := present
    have cut : binaryCost gs < gs.length := (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g,hm,by simp [isBinary, hn]⟩
    have b := bound_from_search T (m-2) ins nd row width rejection gs o hg he
    obtain ⟨ds,p,ok,size,ev⟩ := upper
    exact ⟨ds,p,ok,by omega,ev⟩
  · refine ⟨gs,o,?_,le_rfl,he⟩
    intro g hm
    obtain ⟨hop,cap⟩ := hg g hm
    exact ⟨hop.elim Or.inl (fun h => h.elim Or.inr (fun eq => (present ⟨g,hm,eq⟩).elim)),cap⟩

def v0 : W := 0x3fc7c7e03ffff2b4746e02dbb6
def v1 : W := 0xcc7ff8ffce3f88c36f0db8e378
def v2 : W := 0xf0787ffff03ff70682db7702ed
def v3 : W := 0xff807f03ffc3fde807b02db41b
def v4 : W := 0xffff8003fffc0f5fd8001f6dc0
def v5 : W := 0xfffffffc00000ffdbdf6c00000
def v6 : W := 0x3fc780003ffc02145000024980
def v7 : W := 0xffffffffffc3fde92d248db412
def v8 : W := 0x3f87fffc3fc3ff5ddadb6f6fad
def v9 : W := 0xcc7ff8fc000008c12d04800000
def v10 : W := 0x3ffff800242093feff8
def v11 : W := 0x338078fc31c3879cb70da78eb8
def v12 : W := 0x3ce3f8002420938e378
def v13 : W := 0xff804703ffc3fde804200db412
def v14 : W := 0xf87fffc0fc3f8595adb686f2d
def v15 : W := 0x7fff00003ff2b7dfb032d9db
def v16 : W := 0xff800fc0ffc0aee856b5ab6f6
def v17 : W := 0x3c0787003e007fc5edd6cfe195
def v18 : W := 0x33ff87fc31fc752b68bd955763
def v19 : W := 0x3f8047003fc3f0a00420009012
def v20 : W := 0xffc78003fffc0f5c50000f6d80
def v21 : W := 0xcfbfb81fcfc005b2f6b575d95b
def v22 : W := 0xc03847e3c003fdebac6e1db676
def v23 : W := 0x3fc7c7003ffff2b4542002d992
def v24 : W := 0xff800003ffc00d4800000d2400
def v25 : W := 0xc047b8e3c03c0f5c73de2f6fad
def v26 : W := 0x3fe3ff00242093fe3fd
def v27 : W := 0xf3b83f1ff1c07a771b63ba38ce
def v28 : W := 0x7ffc0003f0a026ff60923f
def v29 : W := 0x3fffff00242093f6fed
def v30 : W := 0x3fffff00242093afbfe
def v31 : W := 0x3fffff002420937dbff
def v32 : W := 0x3fffff00242093df77b
def v33 : W := 0x7ffc0003f00002db60022d
def v34 : W := 0x3f8780003fc00f5dd8000f6d80
def v35 : W := 0x7fe00003f0a027fe20923f
def v36 : W := 0x7ffffffc00a265f6df6dc0
def v37 : W := 0xcc7ff8ffce3c08c36d04986140
def v38 : W := 0x7ffc0003f0a027bda0923b
def v39 : W := 0x7ffc0003f0a0276fa0923e
def v40 : W := 0x3380070031c0073c90f2470c80
def v41 : W := 0x7f80e0003c0217f84e124be4
def v42 : W := 0xc47c0e00e3f8080640c00c330
def v43 : W := 0xff807f03ffc3f8e0072028b01a
def v44 : W := 0xfffffffc00000af53d66800000
def v45 : W := 0x7fb8fc00000215b9d6c00000
def v46 : W := 0x7f80fc003c0217d84b524be4
def v47 : W := 0x7f80fc003c0217784f924be4
def v48 : W := 0x7f80ffffc3f215ba46edb41b
def v49 : W := 0x7ffffc000002b5bdf6c00000
def v50 : W := 0xc0383803c0000d4b8b903d2449
def v51 : W := 0xffffffffffc00ffdbdf6cd2400
def v52 : W := 0xf0787ffff03ff206024b3202ec
def v53 : W := 0xffff8003fffc0a5758001a69c0
def v54 : W := 0xf878003f03ff8fb3f2db702ed
def v55 : W := 0xcc7ff8ffc03f88c32f0db00268
def v56 : W := 0xf878003cffc085b5800186d40
def v57 : W := 0xf8780000fc008e96d2488f512
def v58 : W := 0xf8780000fc008595800086d00
def v59 : W := 0x30007ffc3003f70482db6702ad
def v60 : W := 0xf8780000fc008f17d2488f912
def v61 : W := 0x338007003000773c90f2470085
def v62 : W := 0xf878003fffc085b58001f6dc0
def v63 : W := 0x3fc7c7e03ffff214504a024ba4
def v64 : W := 0xfffffffffffc0f5fd8d25f6dc0
def v65 : W := 0x3380070031c0771c90d2470c85
def v66 : W := 0xcc7ff8ffce3f88434a09386368
def v67 : W := 0x7f80fc003c0216f04f524be4
def v68 : W := 0x3380070031c0773490f2471887
def v69 : W := 0xfffffffc0fc00ffdbdf6c8b412
def v70 : W := 0xc07ff8ffc03f80036a0db04368
def v71 : W := 0xfffffffc00000f5d98d2400000
def v72 : W := 0xc038381fc0000d4b8a917d2449
def v73 : W := 0xf07ffffc00000715b8d6c00000
def v74 : W := 0x304047e0303ff204004a0202a4
def v75 : W := 0xcc7ff8ffce3f8082660d30c378
def v76 : W := 0xffff8003fffc0716d0001749c0
def v77 : W := 0x30000703f03ff70682db7702ed
def v78 : W := 0xc07878ffc03f80020209300268
def v79 : W := 0xffffffffffc3fde92fb4adb41b
def v80 : W := 0xcffff8ffcfff88eb6f2db8f77a
def v81 : W := 0xff807f03ffc3f5a006b025901b
def v82 : W := 0xfffffffc000007b4b4f6400000
def v83 : W := 0x33800703fffff71ed2db7f6fed
def v84 : W := 0xcc7f8003ce3c08434800186140
def v85 : W := 0x33800703ffc3f52802b02db41b
def v86 : W := 0xc0787fffc03ff00202db70026d
def v87 : W := 0x33800703ce3f873ed2fb78e378
def v88 : W := 0xcfff8003cffc085b5800186d40
def v89 : W := 0xfffff8fc00000fddbd04800000
def v90 : W := 0xcc7ffffc000008e12df6c00000
def v91 : W := 0xfffffffc31c00ffdbdf6c70c80
def v92 : W := 0xcffff8fc000008f93d24800000
def v93 : W := 0xfffffffc00000de92db4800000
def v94 : W := 0xcc7ff8fc00000ad5bd46c00000
def v95 : W := 0x3fc7c7e03ffff0a0642c00d332
def v96 : W := 0x338078fffffc079ef5049f6dc0
def v97 : W := 0xffff8003fffc0d4b48001d6540
def v98 : W := 0xf0787ffff03ff5020299350269
def v99 : W := 0x33ff87ffffc3f5292ab4adb41b
def v100 : W := 0xfffffffc31c07ffdbdf6c51403
def v101 : W := 0xc038381fc0000d4b0b91bd2449
def v102 : W := 0x3fc78003fffc021450000f6d80
def v103 : W := 0xffff8703fffc7f5fd8d25f6dc5
def v104 : W := 0xfc7ffffc00000fc5add6c00000
def v105 : W := 0xfffffffc30007ffdbdf6c70085
def v106 : W := 0x3c078703f03fffc7afdff702ed
def v107 : W := 0xc07fb8ffc03c08436b0db86368
def v108 : W := 0xc07fb8fc00000f5db9d6c00000
def v109 : W := 0xcc47f8e3ce3f88c0670c28e338
def v110 : W := 0xffc78003fffc0a5450000a6980
def v111 : W := 0xffc78003fffc07145000074980
def v112 : W := 0xf3f87ffff1fff71e92db770eed
def v113 : W := 0xff807f03ffc3fd4802902d2409
def v114 : W := 0xffffffffffc3fffdbdf6cdb412
def v115 : W := 0x3fb847003fc3f0a38c20109052
def v116 : W := 0xfffffffffffff8e36f2db8f37a
def v117 : W := 0xfffffffc3fc3fffdbdf6c09012
def v118 : W := 0xffc78003fffc0f5cd0000f6d80
def v119 : W := 0x3f804703ffc3f0a006202db41b
def v120 : W := 0xc038381c3ffffd49c998c2dbb6
def v121 : W := 0x3f804703ffc3f0a004200db412
def v122 : W := 0xff804703ffc3f8e0042008b012
def v123 : W := 0x3fb8471c3fc3f0a30c21909052
def v124 : W := 0xff804703ffc3f5a00420059012
def v125 : W := 0xff804703ffc3fd4800000d2400
def v126 : W := 0x3fc7b81c3ffc02145291624989
def v127 : W := 0x3fc78003fffc021650001f6dc0
def v128 : W := 0xff804703ffc3fde805200db412
def v129 : W := 0x3fc7b8003ffc02145390224989
def v130 : W := 0x3fc7c7003ffff2145000024980
def v131 : W := 0x3fc7c7003ffff0a0442000d112
def v132 : W := 0xcc007803ce0388c0070028a018
def v133 : W := 0xcc7ff8ffce0388c12f04a8a018
def v134 : W := 0xc0787fffc03ff002024b30026c
def v135 : W := 0xf0787ffff03c070680d25700c0
def v136 : W := 0xf0780003f03c070680001700c0
def v137 : W := 0xc0780003c03c00020000100040
def v138 : W := 0xffffffffffffff5fdadb7f6fed
def v139 : W := 0xfc7ffffc30007fc5add6c70085
def v140 : W := 0xcffff8fc0fc008e92d2488b412
def v141 : W := 0xc3f878ffc1ff80321229301a6a
def v142 : W := 0xc0787fffc03ff0020299300269
def v143 : W := 0xcfff8003cffc084b4800186540
def v144 : W := 0xfffff8ffffc00dc92d048d2400
def v145 : W := 0xfffff8fc31c00fddbd04870c80
def v146 : W := 0xfffff8fffffc0fdffd049f6dc0
def v147 : W := 0xcfff8003cffc08535800186940
def v148 : W := 0xf0787ffff03ff0020209300268
def v149 : W := 0xff807f0031fc7dea45b9155763
def v150 : W := 0xffff800031c00f5d9800070c80
def v151 : W := 0xffff8003fffc08434800186140
def v152 : W := 0xf0787fffc03ff70682db70026d
def v153 : W := 0xffff8003cffc0f5fd800186d40
def v154 : W := 0xcc7ff8fc31c008c12d04870c80
def v155 : W := 0xcc7ff8fc300078c12d04870085
def v156 : W := 0xf0787ffc3000770480d2470085
def v157 : W := 0xffff8003ffc00f5d98000d2400
def v158 : W := 0xff8000e3ffc00d48204e0d2624
def v159 : W := 0xf0787ffc3e007704c0d24fe195
def v160 : W := 0xcffff8fc000008e92d24800000
def v161 : W := 0xffffb81ffffc0f5fd990df6dc0
def v162 : W := 0xffff800031c38f5d9a09278eb8
def v163 : W := 0xffffb81ffffc0f5fd9009f6dc0
def v164 : W := 0xfffff8fffffc0f5fd8001f6dc0
def v165 : W := 0x3fc7c7e3f1c072b636673a38ce
def v166 : W := 0xfffffffc000008e12d24800000
def v167 : W := 0x3fc7fffc3ffff2b4756e82dbb6
def v168 : W := 0xcc7ff8fc00000dc9ad94c00000
def v169 : W := 0xffb87f1fffc3fde98fb0edb41b
def v170 : W := 0xfffffffc3ffff2b4746e02dbb6
def v171 : W := 0xf3b83f1c3ffffa75596a82dbb6
def v172 : W := 0xfffffffc31c07ffdbdf6c21886
def v173 : W := 0xffc78003fffc0d4840000d6500
def v174 : W := 0x3ce038000020028a018
def v175 : W := 0xff807f03fffffdea47b93df77b
def v176 : W := 0x3ffff000400802dbb6
def v177 : W := 0xc038381c00000d498990c00000
def v178 : W := 0x300070000000070085
def v179 : W := 0x3f8002420930c378
def v180 : W := 0x3c00024009104360
def v181 : W := 0xff807f0031c07de805b0051403
def v182 : W := 0x380000209208238
def v183 : W := 0xe3f8000400800c330
def v184 : W := 0x3fc7c7e3fffff2b6766f3afbfe
def v185 : W := 0xe000000400008e110
def v186 : W := 0x31c000000000070c80
def v187 : W := 0x3fc7c7e3fffff2b6766f37dbff
def v188 : W := 0x3c03c00024209386368
def v189 : W := 0x3c00000020201382048
def v190 : W := 0x3fc7c7e031c072b43466021886
def v191 : W := 0x3c03f80020209300268
def v192 : W := 0xf0787ffffe3ff706c2db7fe3fd
def v193 : W := 0x3c03f80024209304368
def v194 : W := 0x3ce3f80024209386368
def v195 : W := 0x3ce3c00024000186140
def v196 : W := 0xffff8003ffff8f5fda093feff8
def v197 : W := 0x3ce3f8002420930c378
def v198 : W := 0x47e00003f0a0266f20923e
def v199 : W := 0x47e00003f0a0246e009236
def v200 : W := 0xc0380003c0000d4b88001d2440
def v201 : W := 0x7f000003f0a007b020901b
def v202 : W := 0x7f8000003c0217d8001249c0
def v203 : W := 0x78fc00038080270da08238
def v204 : W := 0x3380000031c0071c9000070c80
def v205 : W := 0x4780e0003c0216704f124be4
def v206 : W := 0x4780e0003c0214704e024ba4
def v207 : W := 0xc0003803c0000d4803902d2409
def v208 : W := 0x7f80fc003c0003680d904360
def v209 : W := 0x3380070031c0752800b0051403
def v210 : W := 0x7800fc003c0206804b5202e4
def v211 : W := 0xf8000000fc008e8052008b412
def v212 : W := 0xffffc7e3fffffffffc6e1ffff6
def v213 : W := 0xfffffffffffffaf77f6fbafbfe
def v214 : W := 0xc0780000e0008c16d0488e110
def v215 : W := 0x300007003000770480d2470085
def v216 : W := 0xf8780000fc000b0742400d912
def v217 : W := 0xc038381fc00005028291750049
def v218 : W := 0xfffffffffffff7b6f6ff77dbff
def v219 : W := 0x338007000000073c90f2400000
def v220 : W := 0x3380070031c072341062021886
def v221 : W := 0xc038381fc00008430b01b82048
def v222 : W := 0x3380070031c0773c90f2451403
def v223 : W := 0x3380070031c0773c90f2421886
def v224 : W := 0xffc7ffe3fffffffc77fe2fffbf
def v225 : W := 0x3f804703ffc3f0a0062028b01a
def v226 : W := 0xfc7ffffffe3fffc7efdfffe3fd
def v227 : W := 0x3fc78003fffc021650001a69c0
def v228 : W := 0xfffff8ffffff8fdfff0dbfeff8
def v229 : W := 0xfffffffffffffdeb6fbdbdf77b
def v230 : W := 0xcc7ff8ffc00008c32f05b82048
def v231 : W := 0xcc7ff8fc003c08c36d0d904360
def v232 : W := 0xcc7ff8fc000388c12f0da08238
def v233 : W := 0xcc7ff8fc0e3f88c16d0c80c330
def v234 : W := 0xcc7ff8fc0e0008c16d0488e110
def v235 : W := 0xcc7ff8ffffff88c36f0dbfeff8
def v236 : W := 0xffffff03ffffffffdfb03ffddb
def v237 : W := 0xf0007f03f003f5000290250009
def v238 : W := 0xfff87fffffffffee87fb7fb6ff
def v239 : W := 0xfffffffffffc7f5fd8d25f6dc5
def v240 : W := 0xcc7ff8fffe3ff8c36f0dbfe3fd
def v241 : W := 0x3ce3f800242093de778
def v242 : W := 0xcc7ff8fffffff8c36f0dbdf77b
def v243 : W := 0xcc7ff8fffffff8c36f0dbafbfe
def v244 : W := 0x3ce3f800242093aebf8
def v245 : W := 0x3ce3f800242093ae3fc
def v246 : W := 0x3ce3f800242093de379
def v247 : W := 0x3ce3f800242093aebfc
def v248 : W := 0x3ce3ff002420938f37e
def v249 : W := 0x3ce3f88434b09b8e378
def v250 : W := 0x3ce3f8082670db8e378
def v251 : W := 0x3ce3f800242093de779
def v252 : W := 0x3ce3ff002420938f37b
def v253 : W := 0x3ce3ff002420938e37d
def v254 : W := 0x3cfff8002420938f77a
def v255 : W := 0x3cfff8002420938ef78
def v256 : W := 0x3cfff8002420938fb7a
def v257 : W := 0x3ffc3f00002002db41b
def v258 : W := 0x3fe3ff00242093ae3fc
def v259 : W := 0x3f03ff00202093702ed
def v260 : W := 0xf0787ffffffff706c2db77dbff
def v261 : W := 0xf8780000fc008f93d2488b412
def v262 : W := 0x3f03ff0024209374bed
def v263 : W := 0x3f03ff00242093743ed
def v264 : W := 0xf0787ffffffff706c2db7f6fed
def v265 : W := 0x3fe3ff002420937c3fd
def v266 : W := 0x3fe3f800242093fe3f8
def v267 : W := 0x3fe3ff00242093f63ed
def v268 : W := 0x3fe3ff00242093de379
def v269 : W := 0x7f80fc00000215b846c00000
def v270 : W := 0x3ffff800242093aebf8
def v271 : W := 0x3fffc000240001f6dc0
def v272 : W := 0x7ffc000000a025f6c00000
def v273 : W := 0xc0387ffc00000de9adf6c00000
def v274 : W := 0xffff8003ffffff5fda093f6fed
def v275 : W := 0xf0787ffc000007a4a5f6c00000
def v276 : W := 0x3fffff0024209374bed
def v277 : W := 0x3ffff800242093f6fe8
def v278 : W := 0x3ffff800242093de778
def v279 : W := 0x3fffff002420932dbfe
def v280 : W := 0xf878000000008f93d24800000
def v281 : W := 0x3fffff002420938f37a
def v282 : W := 0xe000000000204e000224
def v283 : W := 0x3fffff00242093feffd
def v284 : W := 0x3fffff00242093ffffb
def v285 : W := 0x3fffff00242093ffbff
def v286 : W := 0x3fffff00242093ff7ff
def v287 : W := 0x3fffff00242093fffff
def v288 : W := 0x3fffff00242093ffffe
def v289 : W := 0x381c000000000291600009
def v290 : W := 0x3800000000000390200009
def v291 : W := 0x3fc7fffc3ffff2b4776fa2dbbe
def v292 : W := 0x3fc7fffc3ffff2b476ff62dbbf
def v293 : W := 0x3fc7ffe03ffff2b477fe22dbbf
def v294 : W := 0x78fc000000802504800000
def v295 : W := 0x33800003fffc071ed0001f6dc0
def v296 : W := 0x47e00003f0a0266e20923f
def v297 : W := 0xc038381fc0000d4b8990dd2440
def v298 : W := 0x47e00003f0a0266f20923f
def v299 : W := 0x78fc000380a0272da0923a
def v300 : W := 0xcc7fffffce3ff8e36fbdb8f37b
def v301 : W := 0xcc7fffffce3ff8e36f6fb8f37e
def v302 : W := 0x78ffce3f8082670db8e378
def v303 : W := 0xff807fffffc3fde827bdadb63b
def v304 : W := 0xff807fe3ffc3fde827fe2db63f
def v305 : W := 0x7fe00003f0a027bc20923b
def v306 : W := 0x7fe00003f0a0276e20923e
def v307 : W := 0x7fe00003f0a026fe20923f
def v308 : W := 0xff800003fffc0d4a40001f6dc0
def v309 : W := 0x7ffc0003f0a0266f20923e
def v310 : W := 0x7ffc0003f0a0272da0923a
def v311 : W := 0x7ffc0003f0a027ffa0923f
def v312 : W := 0x7ffc0003f0a027ff60923f
def v313 : W := 0x7ffc0003f0a027fee0923f
def v314 : W := 0x7ffc0003f0a027ffe0923f
def v315 : W := 0x7ffc0003f0a027ffe0923e
def v316 : W := 0x7ffc0003f0a027ffe0923b
def v317 : W := 0xffff800000000f5d9800000000
def v318 : W := 0x380000000000038800100040
def v319 : W := 0xfffffffffffc0ffffdf6df6dc0
def v320 : W := 0x38001c000000030801900040
def v321 : W := 0x3fffc7fc3ffff2b77c6f92dbf6
def v322 : W := 0x3fffc7fc3ffff2b6f46f52dbf6
def v323 : W := 0x3fffc7e03ffff2b7fc6e12dbf6
def v324 : W := 0x7f80fc000000012804800000
def v325 : W := 0xf07ffffff03ff716f2df774bed
def v326 : W := 0x4780e0003c0216704e124be4
def v327 : W := 0xc038381fc0000d498b90ed2409
def v328 : W := 0x7f80e0003c0216f04e124be4
def v329 : W := 0xf07ffffff03ff717dadb774bed
def v330 : W := 0xffff80fffffc0f5fd84b5f6fe4
def v331 : W := 0xffff80e3fffc0f5ff84e1f6fe4
def v332 : W := 0x7f80e0003c0217d84a124be4
def v333 : W := 0x7f80e0003c0217784e124be4
def v334 : W := 0xff800003ffc3fd4802002db41b
def v335 : W := 0xf800003ffc3f8e807202db41b
def v336 : W := 0xcc7ff8ffce3f8ad77f4fbaebfc
def v337 : W := 0x3f8007003fc07de805b00db413
def v338 : W := 0x3f8047003fc3f5a804b0059413
def v339 : W := 0x7f80fc003c0216704f124be4
def v340 : W := 0xf0787ffff03ff7a6a6ff7792ff
def v341 : W := 0x7f80fc003c0217f84f524be4
def v342 : W := 0x7f80fc003c0217f84ed24be4
def v343 : W := 0x7ff8fc00000295bd46c00000
def v344 : W := 0x7f80ffce3f80036a0db8e378
def v345 : W := 0x7f80fc003c0217f84fd24be4
def v346 : W := 0x7f80fc003c0217f84f924be4
def v347 : W := 0xff807f0000000de805b0000000
def v348 : W := 0xffffffffffc3fffdbff6edb41b
def v349 : W := 0x7ff8fc000000812d04800000
def v350 : W := 0x7ffffc000000a12df6c00000
def v351 : W := 0x7ffffc00000215b8d6c00000
def v352 : W := 0x380000001c000301020001802
def v353 : W := 0xc078000000008c12d04800000
def v354 : W := 0xc004003ce3f8082460938e378
def v355 : W := 0xc07f8fc0e0388c16f0da8e338
def v356 : W := 0xcffff8ffcfff88f37f2db8fb7a
def v357 : W := 0xc078003ce3f88c36f0db8e378
def v358 : W := 0xc0780000e0008e16d2488f112
def v359 : W := 0xc47c0e0000000802404000000
def v360 : W := 0xfffffffc3ffffaf57d6e82dbb6
def v361 : W := 0xf800003cfff88ea472938f77a
def v362 : W := 0xfffffffffffff2b6766f32dbfe
def v363 : W := 0xc47c0e3ce3f8082660d38e378
def v364 : W := 0xff87ff03ffc3fde96fb4adf51b
def v365 : W := 0x3fc7c7e03ffffaf57d6e8afbb6
def v366 : W := 0xc000003ce3f88c2470938e378
def v367 : W := 0xf0787ffc0000070480d2400000
def v368 : W := 0xf8780000fc008e16d2488f112
def v369 : W := 0xf0787ffc0003f70482db60022d
def v370 : W := 0xf8780000fc008f97d2488f912
def v371 : W := 0xf8780000fc008f97d2488f512
def v372 : W := 0xf8780000fc008f97d2488fd12
def v373 : W := 0xf878003fffc001250001f6dc0
def v374 : W := 0xfffffffff03fffffbffff702ed
def v375 : W := 0x30000000300007048000070080
def v376 : W := 0xffffffc00000afdbdf6c00000
def v377 : W := 0xfff8003fffc0a5fd8001f6dc0
def v378 : W := 0x300007003000771490d2470885
def v379 : W := 0xf3f87ffff03ff73e92fb7702ed
def v380 : W := 0x300007003000771490d2470085
def v381 : W := 0xf3f87ffff1fff73692fb771aef
def v382 : W := 0x30000703fe3ff706c2db7fe3fd
def v383 : W := 0xfffffffffffff716d2db774bed
def v384 : W := 0xffff8703fffc0f7fd8f25f6dc0
def v385 : W := 0x33800003ffff871ed2093feff8
def v386 : W := 0x338007003000771c90d2470085
def v387 : W := 0x338007003000073c90f2470080
def v388 : W := 0x338007003000773490f2470085
def v389 : W := 0x3380070031c0071c90d2470c80
def v390 : W := 0x3fc7c7e03ffff7b4f4fe47dbb7
def v391 : W := 0x3380070031c0771490d2470885
def v392 : W := 0xcc7ff8fc000008e12d24800000
def v393 : W := 0xfffffffc31c07ffdbdf6c70c85
def v394 : W := 0x3380070031c0772c80f2471487
def v395 : W := 0xcc7ff8fc000008c92d04800000
def v396 : W := 0x3380070031c0773c90f2471c86
def v397 : W := 0x3380070031c0773c9062071c86
def v398 : W := 0x3380070031c0773c10f2071c87
def v399 : W := 0xfffffffc31c07ffdbdf6c71887
def v400 : W := 0x3380070031c0773c90f2471487
def v401 : W := 0x3380070031c0773c90f2470c85
def v402 : W := 0x3380070031c0773c90b0071c83
def v403 : W := 0x3380070031c0773c90f2471c83
def v404 : W := 0x3380070031c0773c90f2471887
def v405 : W := 0x338007003ffff234506a02dbb6
def v406 : W := 0xc038381c000008410900800000
def v407 : W := 0x3380070031c0773c90f2471c87
def v408 : W := 0x33800703ffc3f02002202db41b
def v409 : W := 0xffffffffce3f8ffffffff8e378
def v410 : W := 0x33800703fffff52a42b93df77b
def v411 : W := 0x33800703fffff236526b3afbfe
def v412 : W := 0x33800703fffff736d2fb77dbff
def v413 : W := 0x33807f03ffc3f5a807b02db41b
def v414 : W := 0xffc7ffe3fffff7b476fe27dbbf
def v415 : W := 0x3fc7c7e3fffff2b4766e2fffbf
def v416 : W := 0x3c47c7e03e3ff284644e02c3b4
def v417 : W := 0x3f800703ffc3fde807b02db41b
def v418 : W := 0xffc7ff03fffffffc57b02ffd9b
def v419 : W := 0xffc7c7e3fffffffc746e0fffb6
def v420 : W := 0x3f8047003fc3f2b41462029896
def v421 : W := 0xffc7ffe3fffffde867bc2df73b
def v422 : W := 0xffc7ffe3fffffaf4776e2afbbe
def v423 : W := 0x3f804703ffc3f0a0062025901b
def v424 : W := 0x3f8047003ffff0a0442802dbb6
def v425 : W := 0x3f804703ffc3f5a806b02db41b
def v426 : W := 0x3f807f03ffc3f0a007b02db41b
def v427 : W := 0x3f804703fffff0a2462938f37a
def v428 : W := 0x3f804703ffc3f8e807202db41b
def v429 : W := 0x3fc78003fffc021650001749c0
def v430 : W := 0xf07847e3f03ff706804a1702e4
def v431 : W := 0x3f8787003ffff2b4746e02dbb6
def v432 : W := 0x3f878003fffc0f5fd8001f6dc0
def v433 : W := 0x3f87c7003ffff0b0742c02dbb6
def v434 : W := 0x3fc7c7e3fffff2b6746e1ffff6
def v435 : W := 0xffffc703ffffffffdc201ffdd2
def v436 : W := 0xffffc7e3ffffff5fd84a1f6fe4
def v437 : W := 0xffffc7e3fffffaf77c6e1afbf6
def v438 : W := 0xffffc7e3fffff7b6f46e17dbf6
def v439 : W := 0x3fc78003fffc071ed0001f6dc0
def v440 : W := 0x3fc787003ffff234506a02dbb6
def v441 : W := 0x3fc78003fffc0a5f58001f6dc0
def v442 : W := 0x3fc7c7003ffff2b4742402d992
def v443 : W := 0x3fc7c7003ffff2b4546202d996
def v444 : W := 0x3fc7c7003ffff2b4542802dbb6
def v445 : W := 0x3fc7c7e0000002b43466000000
def v446 : W := 0x33fffffc000007bdbdf6c00000
def v447 : W := 0x7f80fc003c0216d04b524be4
def v448 : W := 0xfffffffc3ffffffdfdfec2dbb6
def v449 : W := 0x3fc7c7e03fc3f2b43466009012
def v450 : W := 0x3fc7c7e03ffff0a0646e00d336
def v451 : W := 0x3fc7c7e03ffff0a0642c02dbb6
def v452 : W := 0x3fc7c7e03ffff0b0742c00db32
def v453 : W := 0x3fc7c7e03ffff2b4546a02dbb6
def v454 : W := 0x3fc7c7e03ffff214504a02dbb6
def v455 : W := 0x3fc7c7e03ffff294744e02cbb4
def v456 : W := 0x3fc7c7e03ffff234506a025ba6
def v457 : W := 0x3fc7c7e03ffff214704e024ba4
def v458 : W := 0x3fc7c7e03ffff2b4346e0292b6
def v459 : W := 0x3fc7c7e03ffff2a4646e02d3b6
def v460 : W := 0x3ffffffc000002b5bdf6c00000
def v461 : W := 0x3fc7c7e03ffff2b4746e00d332
def v462 : W := 0x3fc7c7e03ffff2b4746602d992
def v463 : W := 0x3fc7c7e03ffff2b4742c02dbb2
def v464 : W := 0x3fff8003fffc0217d8001f6dc0
def v465 : W := 0x3fc7c7e03ffff2b4746e024ba4
def v466 : W := 0xc038381fce3f88434b09b8e378
def v467 : W := 0xf07ffffff03ff707eadff743ed
def v468 : W := 0xc07878fc000000000000000000
def v469 : W := 0xfc7ffffff03fffc7afdff702ed
def v470 : W := 0xc0387ffff03ff50282db7702ed
def v471 : W := 0xcc7fffffce3ff8c36fdff8e37d
def v472 : W := 0xfc7ffffffe3ffdc36f9dbde379
def v473 : W := 0xfc7ffffffe3ffac76f4fbae3fc
def v474 : W := 0xfc7ffffffe3ff786e6df77c3fd
def v475 : W := 0xc07878ffc03f8082270db08278
def v476 : W := 0xfc7ffffffe3fff47cadb7f63ed
def v477 : W := 0xc07878ffce3f8002420938e378
def v478 : W := 0xc07878ffc03f88430b09b82268
def v479 : W := 0xc0787fffc03ff20682db7202ed
def v480 : W := 0xc0787fffc03ff50282db75026d
def v481 : W := 0xc07fb8fc00000d49a994c00000
def v482 : W := 0xc07fb8fc000008412904800000
def v483 : W := 0xc07fb8fc00000715b8d6c00000
def v484 : W := 0xc0787ffff03ff00202db7702ed
def v485 : W := 0xc07fb8fc00000a55b946c00000
def v486 : W := 0xc07fb8ffc03c00036a0db04368
def v487 : W := 0xc07ff8fc00000215b846c00000
def v488 : W := 0xc07fb8ffce3f88436b0db8e378
def v489 : W := 0xc07ff8fc000000012804800000
def v490 : W := 0xc07ff8ffc03f80034a09304368
def v491 : W := 0xc07ff8ffc03f80032a0db00268
def v492 : W := 0xc07ff8ffc03f8002620d304368
def v493 : W := 0xc07ffffc00000ffdbdf6c00000
def v494 : W := 0xc07ff8ffc03f88436b0db86368
def v495 : W := 0xc07ff8ffc03f80836f0db0c378
def v496 : W := 0xc07ff8ffce3f80036a0db8e378
def v497 : W := 0xc07ff8ffc03f88c36f0db8e378
def v498 : W := 0xcc007800000008c00500000000
def v499 : W := 0xcc000003ce3f8842420938e378
def v500 : W := 0xcc7f8000000008410800000000
def v501 : W := 0xcc007803ce3f88c2470938e378
def v502 : W := 0xcc7878ffce3f88c2070938a278
def v503 : W := 0xcc7ff8fc000008410800000000
def v504 : W := 0xfffff8ffffff8f5fda093f6fe8
def v505 : W := 0xcffff8ffcfff88db7f0db8ef78
def v506 : W := 0xfffff8ffffff8dcb6f0dbde778
def v507 : W := 0xfffff8ffffff8ad77f0dbaebf8
def v508 : W := 0xcc7fb8ffce3c08436b0db86368
def v509 : W := 0xcc7f8003ce3f88434a0938e378
def v510 : W := 0xcc7f8003ce3c08c36d0498e150
def v511 : W := 0xcc7fb81fce3c08434b01b86148
def v512 : W := 0xcc7f80ffce3c0843680d986360
def v513 : W := 0xcc7ff803ce3f88c34f0038e158
def v514 : W := 0xcc7fc0e3ce3f88c36c0c18e370
def v515 : W := 0xcc7fb8ffce3c08c36f0db8e378
def v516 : W := 0xcc7ff8fc000000802404000000
def v517 : W := 0xf3807f03ffc3f52802b02db41b
def v518 : W := 0xf3803f03ffc3fd6803b02db41b
def v519 : W := 0xff800703ffc3fd6802b02db41b
def v520 : W := 0xc0787fffc03ff70682db7702ed
def v521 : W := 0xcffff8ffce3f88fb7f2db8e378
def v522 : W := 0xffffff03ffc3fde90fb02db41b
def v523 : W := 0xff807fffffc3fde827b4adb41b
def v524 : W := 0xffb87f1fffc3fde90fb0adb41b
def v525 : W := 0xff87ff03ffc3fde92fb4adb41b
def v526 : W := 0xfff87fffffc3fde807b02db41b
def v527 : W := 0xffc7ffe3ffc3fde827b42db41b
def v528 : W := 0xcc7ff8ffce3f8ad7ff4ff8e378
def v529 : W := 0xcc7fffffce3f88e36ffff8e378
def v530 : W := 0xcc7ff8ffce3f8dcbef9df8e378
def v531 : W := 0xf0787fffc03f870682db700268
def v532 : W := 0xffff8003ce3c0f5fd800186140
def v533 : W := 0xfc7fffffce3f8fc7efdff8e378
def v534 : W := 0xfffff8ffce3f8fdfff0db8e378
def v535 : W := 0xffffffffce3c0ffffdf6d86140
def v536 : W := 0xffffffffc03f8fffbffff00268
def v537 : W := 0xffffffffce3f8deb6fbdb8e378
def v538 : W := 0xffffffffce3f8af77f6fb8e378
def v539 : W := 0xcc7ff8fc000008c12d04808010
def v540 : W := 0xcc7ff8fc000008c12d04882000
def v541 : W := 0xcc7ff8fc00000dc92d94800000
def v542 : W := 0xcc7ff8fc00000ac5ad46c00000
def v543 : W := 0xcc7ff8fc000008c1ad04c00000
def v544 : W := 0xcc7ff8fc000008c12d94c00000
def v545 : W := 0xcc7ff8fc000008d13d04800000
def v546 : W := 0xcc7ff8fc00000ad5bd04800000
def v547 : W := 0xcc7ff8fc00000ad53d46800000
def v548 : W := 0xcc7ff8fc00000dc1ad94c00000
def v549 : W := 0xcc7ff8fc0e0388c12d04808010
def v550 : W := 0xffffffffffc3fde9afb4edb41b
def v551 : W := 0xcc7ff8fc00000dc9ad04800000
def v552 : W := 0xcc7ff8fc0e0008c12d0488a010
def v553 : W := 0xcc7ff8fc00000fddbdd6c00000
def v554 : W := 0xcc7ff8ffc03f8082260d300268
def v555 : W := 0xcc7ff8ffc03c08c36f0db86368
def v556 : W := 0xcc7ff8ffc03c08c32d04900040
def v557 : W := 0xcc7ff8ffc03f88430a09300268
def v558 : W := 0xcc7ff8ffc03f88c32f0db82268
def v559 : W := 0xcc7ff8ffc03f88c32f0db08278
def v560 : W := 0xcc7ff8ffce0008c12d04882000
def v561 : W := 0xcc7ff8ffc03f88c36f0db04368
def v562 : W := 0xcc7ff8ffce3c08434800186140
def v563 : W := 0xcc7ff8ffce3c08c36d0d986360
def v564 : W := 0xcc7ff8ffce3c08c36d0498e150
def v565 : W := 0xcc7ff8ffce3f80024209304368
def v566 : W := 0xcc7ff8ffce3c08c36f05b86148
def v567 : W := 0xcc7ff8ffce3f8082660d38e378
def v568 : W := 0xcc7ff8fc000008c12d46c00000
def v569 : W := 0xcc7ffffc00000de9adf6c00000
def v570 : W := 0xcc7ff8ffce3f88c34f0938e378
def v571 : W := 0xcc7ff8ffce3f88434a0938e378
def v572 : W := 0xcc7ff8ffce3f80836e0db0c378
def v573 : W := 0xcc7ff8ffce3f88c16f0ca8e338
def v574 : W := 0xcc7ff8ffce3f88436a0db86368
def v575 : W := 0xcc7ff8ffce3f88434b09b86368
def v576 : W := 0xcc7ff8ffce3f88c32f0db8a278
def v577 : W := 0xcc7ff8ffce3f88c2670d38e378
def v578 : W := 0xcc7ffffc000008c12dd6c00000
def v579 : W := 0xcc7ff8ffce3f88c36f04b8e158
def v580 : W := 0xcc7ff8ffce3f88c36e0d38e378
def v581 : W := 0xcc7ff8ffce3f88c36d0c98e370
def v582 : W := 0xcc7ff8ffce3f88c36f0db86368
def v583 : W := 0xcc7ff8ffce3f88c36f0db0c378
def v584 : W := 0xcc7ffffc000008e12db4800000
def v585 : W := 0xcc7ffffc000008e12d66800000
def v586 : W := 0xcc7ffffc00000af5bdf6c00000
def v587 : W := 0xcfff8003fffc085b58001f6dc0
def v588 : W := 0xcfbffffc00000df9bdf6c00000
def v589 : W := 0xcfbf8003fffc0d5bd8001f6dc0
def v590 : W := 0xcfff8003cffc0a5fd8001a6dc0
def v591 : W := 0xcfff8003cffc0f5fd8001f6dc0
def v592 : W := 0xcfff8003cffc0d5bd8001d6d40
def v593 : W := 0xcffff8fc000008d93d04800000
def v594 : W := 0xcfffb8fc00000ffdbdf6c00000
def v595 : W := 0xcffff8fc000008f13d24800000
def v596 : W := 0xcffff8fc00000df9bdb4c00000
def v597 : W := 0xcffff8fc00000afdbd66c00000
def v598 : W := 0xcffffffc000008f93df6c00000
def v599 : W := 0xf0787ffff03ff206024b3702ed
def v600 : W := 0xfffffffff03ff7b6b6ff7702ed
def v601 : W := 0xfff87fffffffff4e82db7f26ed
def v602 : W := 0xfff87ffffffffdea07b93db67b
def v603 : W := 0xf0780703f03c770680d25700c5
def v604 : W := 0xf07ffffff03ff717badff702ed
def v605 : W := 0xfffffffff03fff5f9adb7702ed
def v606 : W := 0xf0787ffff03ff706824b3702ec
def v607 : W := 0xf0787ffff03ff50202993702ed
def v608 : W := 0xf0787ffff03ff206824b7202ec
def v609 : W := 0xf0787ffff03ff20602db7202ed
def v610 : W := 0xf0787ffff03ff70482da6702ad
def v611 : W := 0xf0787ffff03ff5028299750269
def v612 : W := 0xf0787ffff03ff50202db75026d
def v613 : W := 0xf0787ffff03ff70680da5702e4
def v614 : W := 0xf0787ffff03ff70602db3702ed
def v615 : W := 0xf07ffffc00000714b0d6400000
def v616 : W := 0xf0787ffff03ff70682db7202ec
def v617 : W := 0xf0787ffff03ff70682d27700c9
def v618 : W := 0xf0787ffff03ff70682993702e9
def v619 : W := 0xf07ffffc00000705a8d6c00000
def v620 : W := 0xf0787ffff03ff70682db750269
def v621 : W := 0xf07ffffc000007b5bdf6c00000
def v622 : W := 0xf07ffffc0000071598d2400000
def v623 : W := 0xf07ffffc00000f5db9d6c00000
def v624 : W := 0xfff87ffffffff7a686fb7792ff
def v625 : W := 0xcc7ff8ffce3f8082670db0c378
def v626 : W := 0xfc7ffffc00000fe5adf6c00000
def v627 : W := 0xfc7ffffc00000ac52d46800000
def v628 : W := 0xf3fffffc0000073db8f6c00000
def v629 : W := 0xf3ffbffc00000f7db9f6c00000
def v630 : W := 0xfc7ffffc00000784a4d6400000
def v631 : W := 0xfc7ff8fc00000fc5ad04800000
def v632 : W := 0xfc7ffffc00000f4588d2400000
def v633 : W := 0xfc7ffffc00000dc12d94800000
def v634 : W := 0xfc7ffffc00000fd5bdd6c00000
def v635 : W := 0xfc7ffffc00000fcdadd6c00000
def v636 : W := 0xffffff03ffffff5fda903f6dc9
def v637 : W := 0xffffff03fffffdeb4fb03df55b
def v638 : W := 0xff800003ffff8d4a42093de778
def v639 : W := 0xff807f03ffc3f0a0062020901a
def v640 : W := 0xff804703ffc3fde804b00db413
def v641 : W := 0xff804703ffc3fde806202db41b
def v642 : W := 0xff807f000fc00de805b008b412
def v643 : W := 0xff807f03ffc00de805b00d2400
def v644 : W := 0xff807f003fc3fde805b0009012
def v645 : W := 0xff807f03ffc3f5a007b025901b
def v646 : W := 0xff807f03ffc3f5000290250009
def v647 : W := 0xff807f03ffc3f5a006b02db41b
def v648 : W := 0xff807f03ffc3f5a806b025941b
def v649 : W := 0xff807f03ffc3fde807202db41a
def v650 : W := 0xff807f03ffc3fd4803902d2409
def v651 : W := 0xff807f03ffc3f8e8072028b41a
def v652 : W := 0xff807f03ffc3f8e007b028b01b
def v653 : W := 0xff807f03ffc3fd4802902db41b
def v654 : W := 0xff807f03ffc3fde007b02db01b
def v655 : W := 0xff807f03ffc3fdc807902da419
def v656 : W := 0xff807f03ffc3fd6802b02d340b
def v657 : W := 0xff807f03ffc3fde806b02db41b
def v658 : W := 0xff807f03ffc3fde805b00db412
def v659 : W := 0xff807f03ffc3fde807b02d2409
def v660 : W := 0xff807f03ffc3fde807b028b01a
def v661 : W := 0xff807f03ffc3fde807b025901b
def v662 : W := 0xff878003fffc0d5b58001f6dc0
def v663 : W := 0xffc78003fffc0f5e50001f6dc0
def v664 : W := 0xffc78003fffc0f5d58000f6d80
def v665 : W := 0xffff8003fffc021650001249c0
def v666 : W := 0xffff8003fffc0716d0001f6dc0
def v667 : W := 0xffff8003fffc071ed000174dc0
def v668 : W := 0xffff8003fffc0717d8001749c0
def v669 : W := 0xffff8003fffc0a5758001f6dc0
def v670 : W := 0xffff8003fffc0a5f58001a6dc0
def v671 : W := 0xffff8003fffc0a57d8001a69c0
def v672 : W := 0xffff8003fffc0d4bc8001d6540
def v673 : W := 0xffff8003fffc0d4b48001f6dc0
def v674 : W := 0xffff8003fffc0d5b58001d6d40
def v675 : W := 0xff807f03ffc3f8e007202db41b
def v676 : W := 0xfffffffc000007bcb4f6400000
def v677 : W := 0xfffff8fc00000f5d9800000000
def v678 : W := 0xffff8003fffc0f5fd8001749c0
def v679 : W := 0xffff8003fffc0f5ed0001f6dc0
def v680 : W := 0xffff8003fffc0f5dd8000f6d80
def v681 : W := 0xffff8003fffc0f57d8001f69c0
def v682 : W := 0xffff8003fffc0f5f98001f24c0
def v683 : W := 0xffff8003fffc0f5f58001f6dc0
def v684 : W := 0xffffb8fc00000f5db9d6c00000
def v685 : W := 0xffff8003fffc0f5fd8001d6540
def v686 : W := 0xffff8003fffc0f5fd8001a69c0
def v687 : W := 0xfffff8fc00000dc92d04800000
def v688 : W := 0xfffff8fc00000ad53d04800000
def v689 : W := 0xfffff8fc00000fddbd94c00000
def v690 : W := 0xfffff8fc00000fddbd46c00000
def v691 : W := 0xfffff8fc00000ffdbd24800000
def v692 : W := 0xfffffffc0000071490d2400000
def v693 : W := 0xfffffffc000002b43466000000
def v694 : W := 0xfffffffc000007b5bcf6c00000
def v695 : W := 0xfffffffc000007b4b5f6c00000
def v696 : W := 0xfffffffc00000f5db8d6c00000
def v697 : W := 0xfffffffc00000af53df6c00000
def v698 : W := 0xfffffffc00000afd3d66800000
def v699 : W := 0xfffffffc00000af5bd66c00000
def v700 : W := 0xfffffffc00000df93db4800000
def v701 : W := 0xfffffffc00000de9adb4c00000
def v702 : W := 0xfffffffc00000de92df6c00000
def v703 : W := 0xfffffffc00000f5d99d2c00000
def v704 : W := 0xfffffffc00000ffd3df6800000
def v705 : W := 0xfffffffc00000fedadf6c00000
def v706 : W := 0xfffffffc00000fddbdd6c00000
def v707 : W := 0xfffffffc00000f7d98f2400000
def v708 : W := 0xfffffffc00000ffcb5f6400000
def v709 : W := 0xfffffffc00000ff5bdf6c00000
def v710 : W := 0xfffffffc00000ffdbd66800000
def v711 : W := 0xfffffffc00000ffdbcf6400000
def v712 : W := 0xfffffffc00000ffd9df2400000
def v713 : W := 0xfffffffc00000ffdbdb4800000
def v714 : W := 0xfffffffc30007ffdbdf6c20084
def v715 : W := 0xfffffffc00007ffdbdf6c01003
def v716 : W := 0xfffffffc00000ffdbdf6c50001
def v717 : W := 0xfffffffc00000ffdbdf6c20084
def v718 : W := 0xfffffffc00000ffdbdf6c09012
def v719 : W := 0xfffffffc00000ffdbdf6c08010
def v720 : W := 0xfffffffc00000ffdbdf6c20884
def v721 : W := 0xfffffffc00000ffdbdf6c20880
def v722 : W := 0xfffffffc00000ffdbdf6c82000
def v723 : W := 0xfffffffc00000ffdbdf6c50401
def v724 : W := 0xfffffffc00000ffdbdf6c50400
def v725 : W := 0xfffffffc00007ffdbdf6c00005
def v726 : W := 0xfffffffc00000ffdbdf6c82400
def v727 : W := 0xfffffffc0e000ffdbdf6c8a010
def v728 : W := 0xfffffffc01c00ffdbdf6c00c00
def v729 : W := 0xfffffffc0003fffdbdf6c09012
def v730 : W := 0xfffffffc00007ffdbdf6c01006
def v731 : W := 0xfffffffc01c00ffdbdf6c01802
def v732 : W := 0xfffffffc01c00ffdbdf6c01402
def v733 : W := 0xfffffffc0fc00ffdbdf6c82400
def v734 : W := 0xfffffffc0fc00ffdbdf6c09012
def v735 : W := 0xfffffffc0e038ffdbdf6c08010
def v736 : W := 0xfffffffc30000ffdbdf6c70080
def v737 : W := 0xfffffffc31c07ffdbdf6c01002
def v738 : W := 0xfffffffc31c00ffdbdf6c50400
def v739 : W := 0xfffffffc3003fffdbdf6c00000
def v740 : W := 0xfffffffc30007ffdbdf6c50001
def v741 : W := 0xfffffffc31c00ffdbdf6c20880
def v742 : W := 0xfffffffc303c0ffdbdf6c20080
def v743 : W := 0xfffffffc31c07af53d66821886
def v744 : W := 0xfffffffc31c077b4b4f6471887
def v745 : W := 0xfffffffc31c07f5d98d2470c85
def v746 : W := 0xfffffffc31c07de92db4851403
def v747 : W := 0xfffffffc31c07ffdbdf6c71c83
def v748 : W := 0xfffffffc31c07ffdbdf6c71487
def v749 : W := 0xfffffffc3fc00ffdbdf6c00000
def v750 : W := 0xfffffffc31c07ffdbdf6c71c87
def v751 : W := 0xfffffffc31c07ffdbdf6c71c86
def v752 : W := 0xfffffffc3fc07ffdbdf6cdb413
def v753 : W := 0xffff8003fffc0f4fc8001f65c0
def v754 : W := 0xffff801ffffc0f5fd8019f6dc0
def v755 : W := 0xffffffffce000ffdbdf6c82000
def v756 : W := 0xfffffffc3fc3fffdbdf6c59413
def v757 : W := 0xfffffffc3fc3fffdbdf6c29896
def v758 : W := 0xffffffffc0000ffdbdf6cd2400
def v759 : W := 0xfffffffc3fc3fffdbdf6c8b412
def v760 : W := 0xffffffffffc00ffdbdf6cdb412
def v761 : W := 0xfffffffff0000ffdbdf6c50000
def v762 : W := 0xffffffffffc07ffdbdf6cd3403
def v763 : W := 0xffffffffffc00ffdbdf6cf2c80
def v764 : W := 0xffff8003fffc0f5fd8905f6dc1
def v765 : W := 0xffff8003fffc0f5fd8425f6dc4
def v766 : W := 0xffff8003fffc0f5fd8425f6dc0
def v767 : W := 0xffff8003fffc0f5fd8421f6dc4
def v768 : W := 0xffff8003fffc0f5fd8905f6dc0
def v769 : W := 0xffff8003fffc0f5fd8901f6dc1
def v770 : W := 0xffff8003fffc7f5fd8001f6dc5
def v771 : W := 0xffff8003fffc0f5fd9009f6dc0
def v772 : W := 0xffff8003fffc0f5fd9001f6dc0
def v773 : W := 0xffff801ffffc0f5fd8015f6dc0
def v774 : W := 0xffff801ffffc0f5fd800df6dc0
def v775 : W := 0xffff8703fffc7f5fd8421f6dc4
def v776 : W := 0xffff8703fffc0f5fd8d25f6dc0
def v777 : W := 0xffff80fffffc0f5fd8425f6dc0
def v778 : W := 0xffff8703fffc7f5fd8901f6dc1
def v779 : W := 0xffffb81ffffc0f5fd8905f6dc0
def v780 : W := 0xffffb81c00000f5d9990c00000
def v781 : W := 0xffffb803fffc0f5fd9901f6dc0
def v782 : W := 0xffffc7e3fffc0f5fd8421f6dc0
def v783 : W := 0xffffc703ffffff5fd8001f6dc0
def v784 : W := 0xffffff03fffc0f5fd8901f6dc0
def v785 : W := 0xfffffffffffc0f5fd9d2df6dc0
def v786 : W := 0xffb87f1c00000de98db0c00000
def v787 : W := 0xff807f1fffc3fde807b0edb41b
def v788 : W := 0xff807f03ffc3fde887b06db41b
def v789 : W := 0xff807f03ffc3fde887b02db41b
def v790 : W := 0xff807f03ffc3fde827b4adb41b
def v791 : W := 0xff807f03ffc3fde90fb0adb41b
def v792 : W := 0xff807f03ffc3fde90fb02db41b
def v793 : W := 0xff807f1fffc3fde807b1adb41b
def v794 : W := 0xff807f1fffc3fde807b16db41b
def v795 : W := 0xffb87f03ffc3fde98fb02db41b
def v796 : W := 0xffb87f1fffc3fde887b06db41b
def v797 : W := 0xf3f87ffff1fff71692db770aed
def v798 : W := 0xf0787ffff03ff71692db7702ed
def v799 : W := 0xf0787ffff03ff70e82db7706ed
def v800 : W := 0xf0787ffff03ff70e82db7702ed
def v801 : W := 0xf3f80003f1fc071e9000170cc0
def v802 : W := 0xf0787ffff1fff70682db770eed
def v803 : W := 0xf0787ffff03ff71692db770aed
def v804 : W := 0xf3f87ffff1fff70e82db7706ed
def v805 : W := 0xf3f87ffff03ff71e92db7702ed
def v806 : W := 0xcc7ff8ffce3f88cb6f0db8e778
def v807 : W := 0xfff87ffffffff70682db7702ed
def v808 : W := 0xcc7ff8ffce3f88cb6f0db8e378
def v809 : W := 0xfffffffff03ff71692db7702ed
def v810 : W := 0xcc7ff8ffce3ff8c36f0db8e37d
def v811 : W := 0xcc7ff8ffce3f88e36f2db8f37a
def v812 : W := 0xcc7ff8ffce3f88e36f2db8e378
def v813 : W := 0xcc7ff8ffce3ff8c36f0db8f37b
def v814 : W := 0xff807f03ffc3fde827b42db41b
def v815 : W := 0xffffffffce3f88e36f2db8e378
def v816 : W := 0xcf807803cfc388e8072028b41a
def v817 : W := 0xcc7ff8ffcfff88c36f0db8fb7a
def v818 : W := 0xcc7ff8ffcfff88c36f0db8f77a
def v819 : W := 0xcc7ff8ffcfff88c36f0db8ef78
def v820 : W := 0xcc7fffffce3ff8e36f2db8f37a
def v821 : W := 0xcc7ff8fffffff8c36f0db8f37a
def v822 : W := 0xcffff8ffce3f88eb6f2db8e378
def v823 : W := 0xcffff8ffcfff88e36f2db8f37a
def v824 : W := 0xcffff8ffcfff88cb6f0db8e778
def v825 : W := 0xfc7ffffffe3ff8c36f0db8e378
def v826 : W := 0xfffff8ffffff88c36f0db8e378
def v827 : W := 0x3fc7c7e03ffff2b4756e82dbb6
def v828 : W := 0xfffffffffffff8eb6f2db8f77a
def v829 : W := 0x3fc7c7e03ffff2b4756e02dbb6
def v830 : W := 0x3fc7c7fc3ffff2b4746ec2dbb6
def v831 : W := 0x3fc7c7e03ffff2b4f46e42dbb6
def v832 : W := 0x3fc7c7e03ffff2b4f46e02dbb6
def v833 : W := 0x3fc7c7fc3ffff2b4746f82dbb6
def v834 : W := 0x3fc7c7fc3ffff2b4746f42dbb6
def v835 : W := 0xffb87f1fffc3fdeb0fb1bdb45b
def v836 : W := 0x3fffc7fc3ffff2b4f46e42dbb6
def v837 : W := 0xffb87f03ffc3fdeb8fb03db45b
def v838 : W := 0xffffb803fffc0f5fdb903f6dc9
def v839 : W := 0xffffb81ffffc0f5fda917f6dc9
def v840 : W := 0xc0383803c0000d4b8a903d2449
def v841 : W := 0xf0787ffff03fff4f8adb7f26ed
def v842 : W := 0xcc7ff8ffce3f8dcb6f9dbde779
def v843 : W := 0xc038381fc0000d4b8b917d2449
def v844 : W := 0xc038381fc0000d4b8b90fd2449
def v845 : W := 0xc038381fc0000d4b8b91fd2449
def v846 : W := 0xc038381fc0000d4b8b91bd2449
def v847 : W := 0xc0383803c0000d4b0b903d2449
def v848 : W := 0xcc7ff8ffce3ff8c36f0db8f37e
def v849 : W := 0xfffffffc3fc3f8e12d24809012
def v850 : W := 0xfffffffc3ffff7b4f4fe42dbb6
def v851 : W := 0x2149042400000
def v852 : W := 0xa02424009012
def v853 : W := 0x0
def v854 : W := 0xa00520009012
def v855 : W := 0x802504808010
def v856 : W := 0x2141042020884
def v857 : W := 0x2048042420084
def v858 : W := 0xa02524800000
def v859 : W := 0x2149000020880
def v860 : W := 0x8410900882000
def v861 : W := 0x5088000050400
def v862 : W := 0x5080090050401
def v863 : W := 0x5008090450001
def v864 : W := 0x5088090400000
def v865 : W := 0x8490900800000
def v866 : W := 0x8490800082400
def v867 : W := 0x8480100082400
def v868 : W := 0x3c000200091202e4
def v869 : W := 0x3f000020920022d
def v870 : W := 0x3f000020020901b
def v871 : W := 0x3f0000008009236
def v872 : W := 0x3c00004008024ba4
def v873 : W := 0x3c000240001249c0
def v874 : W := 0xfc000004000086d00
def v875 : W := 0xfc00000000008b412
def v876 : W := 0xfc00000400000d912
def v877 : W := 0x303ff00000080202a4
def v878 : W := 0x31c070000000021886
def v879 : W := 0x3ffc00004000024980
def v880 : W := 0x3fc3f0000000009012
def v881 : W := 0x3c00000020201350049
def v882 : W := 0x3c000000002002d2409
def v883 : W := 0x3c000000200001d2440
def v884 : W := 0x31c070000000051403
def v885 : W := 0x3f03c000200001700c0
def v886 : W := 0x3f003f0000200250009
def v887 : W := 0x3ffc0000000000d2400
def v888 : W := 0x3fffff00042082fffbf
def v889 : W := 0x3fffff00242003ffddb
def v890 : W := 0x3fffff00240081ffff6
def v891 : W := 0x3fffff00202093fb6ff
def v892 : W := 0xfc00000000200d800220
def v893 : W := 0xfc00000000004b400224
def v894 : W := 0xfc000000002046c00000
def v895 : W := 0x47e0000000a02466000000
def v896 : W := 0x381c000000000190c00000
def v897 : W := 0x7000000702000b0001003
def v898 : W := 0x700000070200062001006
def v899 : W := 0x7000000700000d2400005
def v900 : W := 0x40e000038080240c008230
def v901 : W := 0x381c000000000301a00008
def v902 : W := 0x47000003f0a00420009012
def v903 : W := 0x47e00003f000004a000224
def v904 : W := 0x78fc000380000209200228
def v905 : W := 0x7800000380800700208018
def v906 : W := 0x47e03ffff0a0646e02dbb6
def v907 : W := 0x7000000002000f2400000
def v908 : W := 0x7f000003f0000290200009
def v909 : W := 0x7f00000000a005b0000000
def v910 : W := 0x7f03ffc3f0a007b02db41b
def v911 : W := 0x7ffc0000000000d2400000
def v912 : W := 0x7ffc000380a027ffe08238
def v913 : W := 0x7ffc0003f0a007fb60923f
def v914 : W := 0x7ffc0003f08027dfe0823d
def v915 : W := 0x7ffc0003f0a025fec09236
def v916 : W := 0x4000e0003c0204004a0202a4
def v917 : W := 0x7ffc0003f0a027ffe0022d
def v918 : W := 0x7ffc0003f0a027f6e0901b
def v919 : W := 0x78000000000115800004900
def v920 : W := 0x78000000000107004004900
def v921 : W := 0x78000000000016804804100
def v922 : W := 0x7ffff03ff00202db7702ed
def v923 : W := 0x78000000000113804800000
def v924 : W := 0x38001c000000028001500040
def v925 : W := 0x38001c000000018800c00000
def v926 : W := 0x4780e0000002143046000000
def v927 : W := 0x478000003c02145000024980
def v928 : W := 0x4040e0003f80000008000220
def v929 : W := 0x4780e0003c0000600c004320
def v930 : W := 0x4780e03ffff214704e02dbb6
def v931 : W := 0x7800fc003c00020009100260
def v932 : W := 0x7800fc000002048042400000
def v933 : W := 0x780000003c020680001200c0
def v934 : W := 0x7f8000000002159800000000
def v935 : W := 0x7800fff03ff206824b7702ed
def v936 : W := 0x787ffc003ff20682db7202ed
def v937 : W := 0x7f8000003c00034800104140
def v938 : W := 0x7f8003fffc0217d8001f6dc0
def v939 : W := 0x7f80fc003c0215f84ec24ba4
def v940 : W := 0x7f80fc003c0207e84fd243e4
def v941 : W := 0x7f80fc003c0217b84fd202e4
def v942 : W := 0x380000001c000181000000c00
def v943 : W := 0x7ff8fc003f80836f0db0c378
def v944 : W := 0x7f80fc003c0217f84fd04360
def v945 : W := 0x7f80fc003c0217f846d249c0
def v946 : W := 0x7f80fc003c0217f80d924be0
def v947 : W := 0x3800000000000381020000000
def v948 : W := 0xc0000000e0008c0050008a010
def v949 : W := 0x380000001c000280020001402
def v950 : W := 0xc0040000e0380800400008010
def v951 : W := 0xc0780000e0008414800086100
def v952 : W := 0xc0780000e000080640400c110
def v953 : W := 0xc4780000e3c00004000004100
def v954 : W := 0xc47c7e00e3ff0a0646e00d336
def v955 : W := 0xc47c0e03ffff080640c02dbb6
def v956 : W := 0xc47c0e00e3f88c16d0c88e330
def v957 : W := 0xc47c0e00e3f8294744e02cbb4
def v958 : W := 0xf8000000fc000a00420009012
def v959 : W := 0xc7fc0fc0e3f80836c0d90c370
def v960 : W := 0xc7f80fc0e3c08c36d0d98e370
def v961 : W := 0xc47f8fc0e3f8080670da0c338
def v962 : W := 0xf800000000008e80520000000
def v963 : W := 0xf8000000fc008480000082400
def v964 : W := 0xf878000000000b03424000000
def v965 : W := 0xf807f000fc3f8e807b028b41b
def v966 : W := 0xf878000000008591800000000
def v967 : W := 0xf8780000fc000105000004900
def v968 : W := 0xf8780000e0008f97d2488e110
def v969 : W := 0xf8780000fc008d97d0488ed10
def v970 : W := 0xf8780000fc008f8752408fd12
def v971 : W := 0xf8780000fc008f95d2008fd12
def v972 : W := 0xfff80000ffc0a5fd8001a6dc0
def v973 : W := 0xf8780003ffff0b0742c02dbb6
def v974 : W := 0xf8780000fc008f97d24886d00
def v975 : W := 0xf8780000fc008f97d2480d912
def v976 : W := 0xfc780e00ffc02b4746e02dbb6
def v977 : W := 0xf87fffc000008f93df6c00000
def v978 : W := 0xf87c7e00fc3f0b0746e00db36
def v979 : W := 0xfc7c0e00fff80b0742c00db32
def v980 : W := 0x30000700300075000090050001
def v981 : W := 0x300007000000070480d2400000
def v982 : W := 0xfff80fc00000afdbd66c00000
def v983 : W := 0x30000700300072040042020084
def v984 : W := 0x30400000303c02040000020080
def v985 : W := 0x300047003003f0000000000000
def v986 : W := 0x304047e0000002040042000000
def v987 : W := 0x30407ffc303ff20402db6202ad
def v988 : W := 0x304047e03ffff204404a02dbb6
def v989 : W := 0x304047e0303ff70480da4702a5
def v990 : W := 0x304047e0303ff2a4246e0292b6
def v991 : W := 0x304047e3f03ff206024b3702ed
def v992 : W := 0x3380000031c002141000020880
def v993 : W := 0x307847fc303ff206804b5202e4
def v994 : W := 0x307807fc303c770680db5702e5
def v995 : W := 0x3047c7e0303ff214704e024ba4
def v996 : W := 0x338000000000071c9000000000
def v997 : W := 0x3380000031c005080000050400
def v998 : W := 0x338007000000052800b0000000
def v999 : W := 0x33800700000002341062000000
def v1000 : W := 0x3380070031c070200020001002
def v1001 : W := 0x3f804700000000a00420000000
def v1002 : W := 0x33ff800031fc071fd800174dc0
def v1003 : W := 0x33c047e031fff234106a021aa6
def v1004 : W := 0x33807ffc000007bcb5f6c00000
def v1005 : W := 0x33807f0031c3f5a807b025941b
def v1006 : W := 0x33c787e031fc7234706e025ba6
def v1007 : W := 0x3f8000003fc000000000000000
def v1008 : W := 0x33ff87fc0000073db8f6c00000
def v1009 : W := 0x3f8047003fc3f8e8052008b412
def v1010 : W := 0x3f8047e03fc3f0a0246e009236
def v1011 : W := 0x3f87870000000ffdbdf6c00000
def v1012 : W := 0x3f807f003fc3f0a007b020901b
def v1013 : W := 0x3f8787003fc072b4746602d996
def v1014 : W := 0x338047e031c3f2b4346e029ab6
def v1015 : W := 0xf8780000fc008f97c2408fd12
def v1016 : W := 0x47c7e0003ff2b4746e02dbb6
def v1017 : W := 0x3fc78000000002141000000000
def v1018 : W := 0x3fc047e03ffff2a4046a0292b6
def v1019 : W := 0x3fc780003ffc071cd000074d80
def v1020 : W := 0x3fc780003ffc02b4742402d992
def v1021 : W := 0x3fc780003ffff214500802dbb6
def v1022 : W := 0x3fc780003ffc0a5d58000a6d80
def v1023 : W := 0x3fc7c0e03fff8294740c02cbb0
def v1024 : W := 0x3fc787003ffc72345062025986
def v1025 : W := 0x3fc780e03ffc0214704e024ba4
def v1026 : W := 0x3fc7c7e000000afd3d66800000
def v1027 : W := 0x3fc7c7e0000007bcb4f6400000
def v1028 : W := 0x3fc7c7e00e3f82b4746e00c330
def v1029 : W := 0x3fc7c7e0003c02b4746e024ba4
def v1030 : W := 0x3fc7c7e00003f2b4346e009236
def v1031 : W := 0x3fc7c7e00fc002b4746600d912
def v1032 : W := 0x3fc7c7e03ffc02b47466024980
def v1033 : W := 0x3fc7c7e03ffff7bcf46e07dfb6
def v1034 : W := 0x3fc7c7e03ffff7bc74fe07dfb7
def v1035 : W := 0x3fc7c7e03ffff7bcf4fe42dbb6
def v1036 : W := 0x3fc7c7e03ffffafd7d6e82dbb6
def v1037 : W := 0x3fc7c7e03ffffafd7c6e0affb6
def v1038 : W := 0x3fc7c7e03ffffafc756e0affb6
def v1039 : W := 0x3fffc7fc000002b5bc66c00000
def v1040 : W := 0x3fc7fffc3ffff2b475fec2dbb6
def v1041 : W := 0x3fc7fffc000002b435f6c00000
def v1042 : W := 0x3fff80003ffc0217d8001249c0
def v1043 : W := 0xc000380000000d480190000000
def v1044 : W := 0x3fffc7fc3ffff2b5fc6ec2dbb6
def v1045 : W := 0xc0000003c0000d4800000d2400
def v1046 : W := 0xc0003803c00008400300282008
def v1047 : W := 0xc0003803c00005000290250009
def v1048 : W := 0x3fc7c7e0303ff2b4346e0202a4
def v1049 : W := 0xc038000000000d498800000000
def v1050 : W := 0xc0007f03c003fde807b02db41b
def v1051 : W := 0xc0007803c00380000200200008
def v1052 : W := 0xc0380003c00008430800182040
def v1053 : W := 0xc0380003c00005028000150040
def v1054 : W := 0xc0380003fffc0d4bc8001f6dc0
def v1055 : W := 0xc038381c000005008090400000
def v1056 : W := 0xc038381fc00000020201300048
def v1057 : W := 0xc038381fc0000d4b8b91f50049
def v1058 : W := 0xc038381fc0000d4a83917d2449
def v1059 : W := 0xc038381fc0000d438b91fd2049
def v1060 : W := 0xc038381fc0000d4b8b01bd2448
def v1061 : W := 0xc038381ff03ff50282997702ed
def v1062 : W := 0xc038381fc0000d4b8b91f82048
def v1063 : W := 0xc03878ffc00388c32f0db8a278
def v1064 : W := 0xc07838ffc03c070682db7702ed
def v1065 : W := 0xc0387fffc003f50282db75026d
def v1066 : W := 0xc07f8003c03c0f5fd8001f6dc0
def v1067 : W := 0xc07878ffc03f8206824b7202ec
def v1068 : W := 0xc07878ffc03f85028299750269
def v1069 : W := 0xc07878fff03ff00202093702ed
def v1070 : W := 0xcc000003ce0008400000082000
def v1071 : W := 0xcc007803ce038dc807902da419
def v1072 : W := 0xcc0078ffce0388c0270da8a238
def v1073 : W := 0xcc007803ffc3f8c007002db41b
def v1074 : W := 0xcc007f03ce03f8e007b028b01b
def v1075 : W := 0xc0003803ffc3fd4803902db41b
def v1076 : W := 0xcc3fb81fce0008c36f05b8e158
def v1077 : W := 0xcc38781fce0388c30f01b8a058
def v1078 : W := 0xcc7f8003ce3c0d4bc8001d6540
def v1079 : W := 0xcc7f8003ce3c0a57d8001a69c0
def v1080 : W := 0xcc7f8003fffc084348001f6dc0
def v1081 : W := 0xcfbf8003cfc00d5bd8001d6d40
def v1082 : W := 0xcc7ff8ffce3f8ad7ff0dbaebf8
def v1083 : W := 0xcc7ff8ffce3f8dc3ef9dfde379
def v1084 : W := 0xcc7ff8ffce3f8dcbef0dbde778
def v1085 : W := 0xcf803803cfc00de807b02db41b
def v1086 : W := 0xf0000003f00005000000050000
def v1087 : W := 0xcfbfb81c00000df9bdb4c00000
def v1088 : W := 0xf0007f00000005000090000000
def v1089 : W := 0xf0007f03f003f70482d267008d
def v1090 : W := 0xf0007f03f003f5a007b025901b
def v1091 : W := 0xf0007f03f003fd4803902d2409
def v1092 : W := 0xf0407fe3f03ff70402da2702ad
def v1093 : W := 0xf0383f1ff000770682d37700cd
def v1094 : W := 0xf0007ffff003f50002db65022d
def v1095 : W := 0xf0007f03ffc3f50002902db41b
def v1096 : W := 0xf0387f1ff003f5028291750049
def v1097 : W := 0xf0780000000007048000000000
def v1098 : W := 0xf0780003fffc0706c0001f6dc0
def v1099 : W := 0xf0780003f03ff70682093702ed
def v1100 : W := 0xf0780003f03c0f4f88001f24c0
def v1101 : W := 0xf07800fff03c0706804b5702e4
def v1102 : W := 0xf07878fff03f870682093702e8
def v1103 : W := 0xf078381ff03c070682917700c9
def v1104 : W := 0xf0787f03f03ff70682903700c9
def v1105 : W := 0xf0787ffc003c070680db5202e4
def v1106 : W := 0xf0787ffc00000f4d89d2c00000
def v1107 : W := 0xf0787ffff003f70482d2650009
def v1108 : W := 0xf0787fffc000070682d3750049
def v1109 : W := 0xf0787ffc303ff70480da4202a4
def v1110 : W := 0xf0007f03f03ff50202993702ed
def v1111 : W := 0xcc7ff8ffce3f8ac7ef4ffae3fc
def v1112 : W := 0xcc07f803ce0388c16f04a8e118
def v1113 : W := 0xf0787ffff03fff4f8bdbf702ed
def v1114 : W := 0xf0787ffff03ff7a687fb7792ff
def v1115 : W := 0xf0787ffff03ff786a7dff782fd
def v1116 : W := 0xf0787ffff03fff4e83db7f26ed
def v1117 : W := 0xf0787ffff03fff478bdbff22ed
def v1118 : W := 0xf0787ffff03ff7a6a7fff702ed
def v1119 : W := 0xf07f8003f03c0717d8001749c0
def v1120 : W := 0xf0787ffffffff70682db7fb6ff
def v1121 : W := 0xf3f87ffff1fff72e82fb7716ef
def v1122 : W := 0xf3b83f1c00000f7d99f2c00000
def v1123 : W := 0xf3807f03f1c3f52802b025140b
def v1124 : W := 0xf3803f03f1c07d6803b02d340b
def v1125 : W := 0xf3b80003f1c00f5f98001f2cc0
def v1126 : W := 0xf3f87ffc0000073c90f2400000
def v1127 : W := 0xfc7ff8fffe3f8fc7ef0dbfe3f8
def v1128 : W := 0xfc787ffffe3fffc687db7fa2fd
def v1129 : W := 0xfc007f03fe03fdc007902da019
def v1130 : W := 0xfc7f8003fe3c0f47c8001f61c0
def v1131 : W := 0xff80000000000d480000000000
def v1132 : W := 0xff800003ffc00f5c90000f2c80
def v1133 : W := 0xff800003ffc00de805200db412
def v1134 : W := 0xff803803ffc00d4803902d2409
def v1135 : W := 0xff800703ffc07d6800b00d3403
def v1136 : W := 0xff807803ffc38dc807002da418
def v1137 : W := 0xff807f000003fde807b020901b
def v1138 : W := 0xff807f0000000ffc95f2400000
def v1139 : W := 0xff807f03f003fde807b0250009
def v1140 : W := 0xff807f03ce038de807b028a018
def v1141 : W := 0xff807f03c0000de807b02d2409
def v1142 : W := 0xff807f03fffffdea07b93fb6ff
def v1143 : W := 0xff807f03ffc3ffec87f26fb49f
def v1144 : W := 0xff807f03ffc3fffc97f26db41b
def v1145 : W := 0xff807f03ffc3fffc97b02fbc9b
def v1146 : W := 0xff807f03ffc3fffc17f22fbc9f
def v1147 : W := 0xff807f03fffffde847b82fffbf
def v1148 : W := 0xff807fffffc3fde807fb6db63f
def v1149 : W := 0xff807f03fffffdea47b03ffddb
def v1150 : W := 0xff807ffc00000de825f6c00000
def v1151 : W := 0xff878003ffc00d5958000d6d00
def v1152 : W := 0xff807fffffc3fde827f6edb41b
def v1153 : W := 0xff87ff0000000df93db4800000
def v1154 : W := 0xffc07fe3ffffffec07fa2fb6bf
def v1155 : W := 0xff87ff03ffc3fdf95fb02dfd1b
def v1156 : W := 0xff87ff03ffc3fdf93fb4adb41b
def v1157 : W := 0xff87ff03ffc3fdf877b42dfd1b
def v1158 : W := 0xffb80003ffc00d4b88001d2440
def v1159 : W := 0xffb87f1fffc3fdea87b17db45b
def v1160 : W := 0xffc7ffe3ffc3fffc37f62db41b
def v1161 : W := 0xffc7ffe03ffffffc75fe02dbb6
def v1162 : W := 0xffc7ffe000000ffc35f6000000
def v1163 : W := 0xffff80003ffc0f5dd800024980
def v1164 : W := 0xfff87ffc00000fec85f2400000
def v1165 : W := 0xfff80003fffc0f4e80001f24c0
def v1166 : W := 0xfff87f03ffffffee87b03fb4db
def v1167 : W := 0xfff87fffffc3ffec87f26db41b
def v1168 : W := 0xfff87ffff03fffee87fb7702ed
def v1169 : W := 0xffff80000fc00f5dd800086d00
def v1170 : W := 0xffff8000003c0f5fd8001249c0
def v1171 : W := 0xffff800000000ffdbd24800000
def v1172 : W := 0xffff8003f03c0f5f98001700c0
def v1173 : W := 0xffff8003c0000f5f98001d2440
def v1174 : W := 0xffff8003fffc0fdffd049fedd0
def v1175 : W := 0xffff8003fffc0ffffd249f6dc0
def v1176 : W := 0xffff8003fffc0ffffc241ffdd2
def v1177 : W := 0xffff8003fffc0fffdd201ffdd2
def v1178 : W := 0xffffc7e03ffffffdfc6e02dbb6
def v1179 : W := 0xffff8703fffc7f7fd8621f7dc6
def v1180 : W := 0xffff80fffffc0f5ff80d9f6fe0
def v1181 : W := 0xffff8003ffffff5fda003ffddb
def v1182 : W := 0xffff80fc00000f5db846c00000
def v1183 : W := 0xffff870000000f7d98f2400000
def v1184 : W := 0xffff80fffffc0f5ff846df6dc0
def v1185 : W := 0xffff8703fffc7f7fd8b01f7dc3
def v1186 : W := 0xffffc0e3ffff8fdffc0c1feff0
def v1187 : W := 0xffffb81ffffc0f5fdb01bf6dc8
def v1188 : W := 0xffffc7e000000ffdbc66000000
def v1189 : W := 0xffffc7e3fffc0ffffc661f6dc0
def v1190 : W := 0xfffff803ffff8fdfdf003fedd8
def v1191 : W := 0xffffff03fffc0fffddb01f6dc0
def v1192 : W := 0xffffff03ffc3fffd9fb02db41b
def v1193 : W := 0xffffff0000000ffd9db0000000
def v1194 : W := 0xfffffffc0003fffdbfffe0022d
def v1195 : W := 0xffffffe3fffffffffffe3fffff
def v1196 : W := 0xfffffffc0003fffdbdfec09236
def v1197 : W := 0xfffffffc00038ffdbfffe08238
def v1198 : W := 0xfffffffc0003fffdbff6e0901b
def v1199 : W := 0xfffffffc0e000ffdfdf6c8e110
def v1200 : W := 0xfffffffc003c0ffffdf6d249c0
def v1201 : W := 0xfffffffc003c0fffbdffd202e4
def v1202 : W := 0xfffffffc003c0ffdfdfec24ba4
def v1203 : W := 0xfffffffc003c0ffffdffd04360
def v1204 : W := 0xfffffffc0fc00ffdfdf6c0d912
def v1205 : W := 0xfffffffc0e3f8ffdfdfec0c330
def v1206 : W := 0xfffffffc0fc00ffdfdf6c86d00
def v1207 : W := 0xfffffffc303ffffdbdfec202a4
def v1208 : W := 0xfffffffc3ffc0ffdfdf6c24980
def v1209 : W := 0xfffffffff003fffdbff6e50009
def v1210 : W := 0xffffffffce038ffdbff6e8a018
def v1211 : W := 0xffffffffc0000fffbff7f82048
def v1212 : W := 0xffffffffc0000fffbff7f50049
def v1213 : W := 0xffffffffc0000fffbdf6dd2440
def v1214 : W := 0xfffffffffe3fffffffffffe3fd
def v1215 : W := 0xfffffffff03c0fffbdf6d700c0
def v1216 : W := 0xffffffffffffffefeffffff7ff
def v1217 : W := 0xffffffffffff8fffffffffeff8
def v1218 : W := 0xffffffffffffffdfffdfffeffd
def v1219 : W := 0xffffffffffffffffbfffffb6ff
def v1220 : W := 0xfffffffffffffffef7ff7fffff
def v1221 : W := 0xfffffffffffffffdfffeefffbf
def v1222 : W := 0xfffffffffffffff7fffffffbff
def v1223 : W := 0xffffffffffffffff7fffbfffff
def v1224 : W := 0xfffffffffffffffffeff7fffff
def v1225 : W := 0xfffffffffffffffffdfedffff6
def v1226 : W := 0xffffffffffffffffdffb7fffff
def v1227 : W := 0xffffffffffffffffff6fbffffe
def v1228 : W := 0xffffffffffffffffffffff6fed
def v1229 : W := 0xfffffffffffffffffffffafbfe
def v1230 : W := 0xfffffffffffffffffffff7dbff
def v1231 : W := 0xfffffffffffffffffff6fffddb
def v1232 : W := 0xfffffffffffffffffffffdf77b
def v1233 : W := 0xffffffffffffffffffbdbffffb
def v1234 : W := 0xffffffffc0000ffdbff6ed2409
def v1235 : W := 0xffff8003ffffff5fd8081ffff6
def v1236 : W := 0x3f87c7003fc3f0b0742400d912

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 104, Nat.testBit (3939033280 * 2 ^ 32 + 3934298112) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
def tree_0 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_0 : everyKey (fun q => !doneTest q) tree_0 = true := by decide +kernel
theorem closed_0 : Closed 0 tree_0 := closed_nil tree_0 ok_tree_0
def tree_1 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_1 : everyKey (rowOK 0 tree_0) tree_1 = true := by decide +kernel
theorem closed_1 : Closed 1 tree_1 := closed_next 0 (by decide) tree_1 tree_0 closed_0 ok_tree_1
def tree_2 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_2 : everyKey (rowOK 1 tree_1) tree_2 = true := by decide +kernel
theorem closed_2 : Closed 2 tree_2 := closed_next 1 (by decide) tree_2 tree_1 closed_1 ok_tree_2
def tree_3 : BinaryTree (List W) := (.node [v6,v1,v2,v7] (.node [v8,v0,v9,v3] .nil .nil) .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4lll : BinaryTree (List W) := (.node [v10,v11,v0,v2,v3] (.node [v12,v6,v1,v2,v13] (.node [v12,v11,v0,v2,v3] (.node [v12,v14,v0,v1,v3] (.node [v12,v15,v0,v1,v2] .nil .nil) (.node [v12,v16,v0,v1,v4] .nil .nil)) (.node [v12,v17,v0,v3,v4] (.node [v12,v18,v0,v2,v4] .nil .nil) (.node [v12,v19,v1,v2,v20] .nil .nil))) (.node [v12,v1,v21,v3,v4] (.node [v12,v22,v1,v2,v3] (.node [v12,v23,v1,v2,v24] .nil .nil) (.node [v12,v25,v1,v2,v4] .nil .nil)) (.node [v26,v17,v0,v3,v4] (.node [v12,v2,v27,v3,v4] .nil .nil) .nil))) (.node [v28,v1,v21,v3,v5] (.node [v29,v14,v0,v1,v3] (.node [v30,v2,v27,v3,v4] (.node [v31,v1,v21,v3,v4] .nil .nil) (.node [v32,v18,v0,v2,v4] .nil .nil)) (.node [v33,v34,v0,v9,v3] (.node [v35,v25,v1,v2,v5] .nil .nil) .nil)) (.node [v36,v0,v37,v2,v3] (.node [v38,v18,v0,v2,v5] (.node [v39,v2,v27,v3,v5] .nil .nil) (.node [v36,v40,v0,v2,v3] .nil .nil)) (.node [v41,v22,v1,v2,v5] (.node [v36,v0,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := (.node [v42,v2,v43,v4,v44] (.node [v15,v0,v1,v2,v5] (.node [v45,v6,v1,v2,v13] (.node [v46,v14,v0,v1,v5] (.node [v47,v2,v27,v4,v5] .nil .nil) (.node [v48,v0,v1,v2,v4] .nil .nil)) (.node [v15,v23,v1,v2,v5] (.node [v15,v49,v0,v1,v2] .nil .nil) (.node [v15,v0,v9,v1,v2] .nil .nil))) (.node [v42,v9,v2,v43,v4] (.node [v15,v50,v1,v2,v5] (.node [v15,v0,v1,v2,v51] .nil .nil) (.node [v49,v23,v1,v2,v24] .nil .nil)) (.node [v42,v52,v3,v53,v5] (.node [v42,v52,v43,v4,v5] .nil .nil) .nil))) (.node [v54,v0,v55,v3,v4] (.node [v56,v0,v9,v2,v3] (.node [v57,v18,v0,v4,v5] (.node [v58,v59,v0,v9,v3] .nil .nil) (.node [v60,v27,v3,v4,v5] .nil .nil)) (.node [v54,v61,v0,v3,v4] (.node [v54,v62,v0,v1,v3] .nil .nil) .nil)) (.node [v14,v63,v1,v3,v5] (.node [v54,v0,v1,v3,v64] (.node [v54,v0,v1,v3,v4] .nil .nil) (.node [v14,v65,v0,v3,v5] .nil .nil)) (.node [v14,v0,v66,v3,v5] (.node [v14,v0,v9,v1,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v67,v1,v21,v4,v5] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrl : BinaryTree (List W) := (.node [v68,v21,v3,v4,v5] (.node [v16,v0,v1,v4,v69] (.node [v16,v0,v70,v4,v5] (.node [v14,v0,v1,v3,v5] (.node [v14,v0,v1,v3,v71] .nil .nil) (.node [v14,v72,v1,v3,v5] .nil .nil)) (.node [v16,v0,v1,v73,v4] (.node [v16,v0,v9,v1,v4] .nil .nil) (.node [v16,v0,v1,v4,v5] .nil .nil))) (.node [v74,v75,v3,v76,v5] (.node [v77,v0,v78,v4,v79] (.node [v16,v0,v80,v4,v5] .nil .nil) (.node [v74,v75,v81,v4,v5] .nil .nil)) (.node [v74,v1,v3,v76,v82] (.node [v74,v1,v81,v4,v82] .nil .nil) .nil))) (.node [v83,v0,v84,v2,v3] (.node [v85,v0,v86,v9,v4] (.node [v87,v0,v2,v3,v4] (.node [v87,v85,v0,v2,v4] .nil .nil) (.node [v87,v0,v2,v4,v79] .nil .nil)) (.node [v83,v0,v78,v3,v4] (.node [v85,v0,v9,v88,v2] .nil .nil) .nil)) (.node [v11,v0,v2,v3,v89] (.node [v11,v0,v9,v2,v3] (.node [v11,v0,v86,v3,v5] .nil .nil) (.node [v11,v0,v90,v2,v3] .nil .nil)) (.node [v11,v0,v2,v3,v91] (.node [v11,v0,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := (.node [v17,v0,v92,v3,v4] (.node [v18,v0,v2,v4,v93] (.node [v18,v0,v94,v2,v4] (.node [v18,v95,v2,v4,v5] (.node [v96,v0,v1,v2,v3] .nil .nil) (.node [v18,v0,v9,v2,v4] .nil .nil)) (.node [v18,v0,v2,v97,v5] (.node [v18,v0,v98,v4,v5] .nil .nil) .nil)) (.node [v99,v0,v1,v2,v4] (.node [v18,v0,v2,v4,v100] (.node [v18,v0,v2,v4,v5] .nil .nil) (.node [v18,v101,v2,v4,v5] .nil .nil)) (.node [v17,v0,v88,v3,v5] (.node [v17,v0,v9,v3,v4] .nil .nil) .nil))) (.node [v19,v102,v1,v2,v5] (.node [v17,v0,v3,v103,v5] (.node [v17,v0,v3,v4,v5] (.node [v17,v0,v104,v3,v4] .nil .nil) (.node [v17,v0,v3,v4,v105] .nil .nil)) (.node [v19,v6,v1,v2,v51] (.node [v106,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v19,v9,v1,v2,v20] (.node [v19,v107,v2,v20,v5] (.node [v19,v108,v1,v2,v20] .nil .nil) (.node [v19,v109,v9,v2,v4] .nil .nil)) (.node [v19,v1,v2,v110,v5] (.node [v19,v1,v2,v111,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v11,v0,v112,v3,v5] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v14,v0,v1,v113,v5] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rll : BinaryTree (List W) := (.node [v6,v1,v2,v13,v114] (.node [v115,v1,v2,v4,v5] (.node [v19,v2,v20,v5,v116] (.node [v19,v1,v2,v20,v117] (.node [v19,v1,v2,v20,v5] .nil .nil) (.node [v19,v1,v2,v118,v5] .nil .nil)) (.node [v119,v120,v1,v2,v4] (.node [v121,v6,v1,v2,v5] .nil .nil) (.node [v8,v0,v1,v3,v5] .nil .nil))) (.node [v6,v1,v2,v122,v5] (.node [v6,v9,v1,v2,v13] (.node [v123,v1,v2,v4,v5] .nil .nil) (.node [v6,v1,v2,v124,v5] .nil .nil)) (.node [v6,v1,v2,v13,v5] (.node [v6,v1,v2,v125,v5] .nil .nil) .nil))) (.node [v23,v9,v1,v2,v24] (.node [v126,v1,v2,v3,v5] (.node [v127,v120,v1,v2,v3] (.node [v6,v1,v2,v128,v5] .nil .nil) (.node [v129,v1,v2,v3,v5] .nil .nil)) (.node [v130,v1,v2,v24,v5] (.node [v131,v1,v2,v24,v5] .nil .nil) .nil)) (.node [v95,v132,v98,v4,v5] (.node [v23,v1,v2,v24,v51] (.node [v23,v1,v2,v24,v5] .nil .nil) (.node [v95,v132,v9,v2,v4] .nil .nil)) (.node [v95,v133,v2,v4,v5] (.node [v95,v132,v2,v4,v93] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := (.node [v0,v134,v9,v3,v4] (.node [v63,v1,v135,v3,v5] (.node [v63,v84,v9,v2,v3] (.node [v63,v78,v84,v3,v5] (.node [v95,v52,v3,v4,v5] .nil .nil) (.node [v63,v78,v9,v3,v4] .nil .nil)) (.node [v63,v66,v136,v3,v5] (.node [v63,v37,v2,v3,v5] .nil .nil) (.node [v63,v1,v136,v3,v71] .nil .nil))) (.node [v0,v78,v9,v3,v103] (.node [v0,v78,v84,v113,v5] (.node [v0,v137,v9,v3,v138] .nil .nil) (.node [v0,v78,v9,v113,v4] .nil .nil)) (.node [v0,v78,v139,v3,v4] (.node [v0,v78,v140,v3,v4] .nil .nil) .nil))) (.node [v0,v84,v9,v112,v3] (.node [v0,v141,v3,v4,v5] (.node [v0,v86,v9,v3,v4] (.node [v0,v142,v9,v3,v4] .nil .nil) (.node [v0,v86,v9,v4,v79] .nil .nil)) (.node [v0,v84,v9,v2,v113] (.node [v0,v132,v98,v97,v5] .nil .nil) .nil)) (.node [v0,v9,v143,v2,v3] (.node [v0,v84,v2,v3,v144] (.node [v0,v84,v2,v3,v145] .nil .nil) (.node [v0,v84,v2,v146,v79] .nil .nil)) (.node [v0,v9,v88,v2,v3] (.node [v0,v9,v147,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v95,v148,v3,v4,v5] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrl : BinaryTree (List W) := (.node [v0,v1,v2,v149,v4] (.node [v0,v37,v2,v3,v150] (.node [v0,v9,v2,v3,v151] (.node [v0,v9,v148,v3,v4] (.node [v0,v9,v152,v3,v4] .nil .nil) (.node [v0,v9,v2,v3,v153] .nil .nil)) (.node [v0,v154,v2,v3,v4] (.node [v0,v155,v2,v3,v4] .nil .nil) (.node [v0,v55,v156,v3,v4] .nil .nil))) (.node [v0,v1,v136,v113,v71] (.node [v0,v37,v2,v4,v79] (.node [v0,v37,v2,v3,v157] .nil .nil) (.node [v0,v66,v136,v113,v5] .nil .nil)) (.node [v0,v1,v2,v158,v5] (.node [v0,v1,v159,v3,v4] .nil .nil) .nil))) (.node [v0,v143,v160,v2,v3] (.node [v0,v1,v2,v161,v79] (.node [v0,v1,v2,v4,v7] (.node [v0,v1,v2,v3,v162] .nil .nil) (.node [v0,v1,v2,v163,v79] .nil .nil)) (.node [v0,v1,v2,v79,v64] (.node [v0,v1,v2,v164,v79] .nil .nil) .nil)) (.node [v165,v1,v2,v3,v4] (.node [v0,v148,v3,v4,v166] (.node [v0,v148,v3,v151,v5] .nil .nil) (.node [v0,v2,v3,v151,v166] .nil .nil)) (.node [v120,v1,v2,v3,v4] (.node [v167,v1,v2,v4,v79] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := (.node [v168,v2,v27,v3,v4] (.node [v25,v9,v1,v2,v4] (.node [v22,v1,v2,v3,v5] (.node [v22,v9,v1,v2,v3] (.node [v120,v1,v2,v169,v4] .nil .nil) (.node [v22,v1,v2,v13,v5] .nil .nil)) (.node [v25,v107,v2,v4,v5] (.node [v25,v108,v1,v2,v4] .nil .nil) .nil)) (.node [v25,v2,v4,v5,v116] (.node [v25,v1,v2,v4,v5] (.node [v25,v1,v2,v20,v5] .nil .nil) (.node [v25,v1,v2,v4,v117] .nil .nil)) (.node [v9,v2,v27,v3,v4] (.node [v9,v1,v21,v3,v4] .nil .nil) .nil))) (.node [v1,v2,v4,v170,v79] (.node [v1,v21,v3,v4,v82] (.node [v1,v21,v81,v4,v5] (.node [v75,v21,v3,v4,v5] .nil .nil) (.node [v1,v21,v3,v76,v5] .nil .nil)) (.node [v1,v2,v171,v3,v4] (.node [v1,v21,v3,v4,v5] .nil .nil) .nil)) (.node [v2,v27,v3,v4,v44] (.node [v2,v27,v43,v4,v5] (.node [v52,v27,v3,v4,v5] .nil .nil) (.node [v2,v27,v3,v53,v5] .nil .nil)) (.node [v2,v27,v3,v4,v172] (.node [v2,v27,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v120,v1,v2,v3,v161] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v9,v88,v2,v79] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v19,v1,v2,v173,v5] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lllll : BinaryTree (List W) := (.node [v174,v0,v1,v2,v175,v4] (.node [v176,v177,v1,v2,v3,v4] (.node [v178,v0,v9,v2,v3,v4] (.node [v179,v0,v1,v2,v3,v4] (.node [v180,v0,v1,v2,v181,v4] (.node [v182,v0,v1,v2,v3,v150] .nil .nil) .nil) (.node [v183,v184,v1,v2,v3,v4] (.node [v185,v0,v1,v156,v3,v4] .nil .nil) .nil)) (.node [v176,v127,v177,v1,v2,v3] (.node [v176,v119,v177,v1,v2,v4] (.node [v186,v0,v9,v2,v3,v4] .nil .nil) .nil) (.node [v176,v184,v1,v2,v3,v4] (.node [v176,v187,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v188,v0,v1,v2,v3,v4] (.node [v176,v120,v1,v2,v3,v4] (.node [v176,v177,v1,v2,v169,v4] (.node [v176,v177,v1,v2,v3,v161] .nil .nil) .nil) (.node [v188,v0,v107,v2,v3,v4] (.node [v189,v190,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v191,v0,v1,v192,v3,v4] (.node [v191,v0,v55,v2,v3,v4] (.node [v191,v0,v9,v2,v3,v4] .nil .nil) .nil) (.node [v193,v0,v1,v2,v3,v4] (.node [v193,v0,v70,v2,v3,v4] .nil .nil) .nil)))) (.node [v12,v35,v0,v1,v2,v3] (.node [v194,v0,v66,v2,v3,v4] (.node [v195,v0,v1,v2,v3,v196] (.node [v195,v0,v37,v2,v3,v4] (.node [v195,v0,v9,v2,v3,v4] .nil .nil) .nil) (.node [v197,v0,v1,v2,v3,v4] (.node [v197,v0,v75,v2,v3,v4] .nil .nil) .nil)) (.node [v12,v198,v0,v1,v2,v3] (.node [v12,v199,v200,v1,v2,v3] (.node [v194,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v201,v202,v0,v1,v2] (.node [v12,v203,v204,v0,v2,v3] .nil .nil) .nil))) (.node [v12,v205,v0,v1,v2,v4] (.node [v12,v39,v0,v1,v2,v3] (.node [v12,v28,v0,v1,v2,v3] (.node [v12,v33,v58,v0,v1,v3] .nil .nil) .nil) (.node [v12,v206,v207,v1,v2,v4] (.node [v12,v38,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v12,v208,v209,v0,v2,v4] (.node [v12,v41,v0,v1,v2,v4] (.node [v12,v210,v211,v0,v1,v4] .nil .nil) .nil) (.node [v12,v67,v0,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := (.node [v12,v6,v1,v2,v3,v212] (.node [v12,v40,v0,v2,v3,v4] (.node [v12,v60,v0,v1,v3,v4] (.node [v12,v42,v2,v3,v4,v213] (.node [v12,v214,v215,v0,v3,v4] (.node [v12,v46,v0,v1,v2,v4] .nil .nil) .nil) (.node [v12,v57,v0,v1,v3,v4] (.node [v12,v216,v217,v1,v3,v4] .nil .nil) .nil)) (.node [v12,v74,v1,v3,v4,v218] (.node [v12,v62,v0,v1,v2,v3] (.node [v12,v56,v0,v1,v2,v3] .nil .nil) .nil) (.node [v12,v61,v0,v2,v3,v4] (.node [v12,v219,v0,v2,v3,v4] .nil .nil) .nil))) (.node [v12,v87,v0,v2,v3,v4] (.node [v12,v68,v0,v2,v3,v4] (.node [v12,v65,v0,v2,v3,v4] (.node [v12,v220,v221,v2,v3,v4] .nil .nil) .nil) (.node [v12,v222,v0,v2,v3,v4] (.node [v12,v223,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v12,v19,v1,v2,v224,v4] (.node [v12,v85,v0,v1,v2,v4] (.node [v12,v85,v0,v9,v2,v4] .nil .nil) .nil) (.node [v12,v119,v0,v1,v2,v4] (.node [v12,v225,v0,v1,v2,v4] .nil .nil) .nil)))) (.node [v12,v0,v9,v2,v3,v4] (.node [v12,v0,v78,v226,v3,v4] (.node [v12,v23,v1,v2,v3,v4] (.node [v12,v127,v0,v1,v2,v3] (.node [v12,v227,v0,v1,v2,v3] .nil .nil) .nil) (.node [v12,v63,v1,v2,v3,v4] (.node [v12,v95,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v12,v0,v70,v2,v3,v4] (.node [v12,v0,v107,v2,v3,v4] (.node [v12,v0,v86,v1,v3,v4] .nil .nil) .nil) (.node [v12,v0,v84,v2,v3,v228] (.node [v12,v0,v132,v2,v4,v229] .nil .nil) .nil))) (.node [v12,v0,v230,v2,v3,v4] (.node [v12,v0,v231,v2,v3,v4] (.node [v12,v0,v232,v2,v3,v4] (.node [v12,v0,v9,v2,v4,v79] .nil .nil) .nil) (.node [v12,v0,v233,v2,v3,v4] (.node [v12,v0,v234,v2,v3,v4] .nil .nil) .nil)) (.node [v12,v0,v37,v2,v3,v4] (.node [v12,v0,v133,v2,v3,v4] (.node [v12,v0,v55,v2,v3,v4] .nil .nil) .nil) (.node [v12,v0,v75,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v12,v47,v0,v1,v2,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrl : BinaryTree (List W) := (.node [v12,v0,v235,v2,v3,v4] (.node [v12,v0,v1,v2,v3,v76] (.node [v12,v0,v1,v2,v24,v236] (.node [v12,v0,v1,v136,v3,v138] (.node [v12,v0,v1,v237,v238,v4] (.node [v12,v0,v1,v88,v2,v3] .nil .nil) .nil) (.node [v12,v0,v1,v98,v3,v4] (.node [v12,v0,v1,v52,v3,v4] .nil .nil) .nil)) (.node [v12,v0,v1,v2,v43,v4] (.node [v12,v0,v1,v2,v81,v4] (.node [v12,v0,v1,v2,v13,v4] .nil .nil) .nil) (.node [v12,v0,v1,v2,v3,v20] (.node [v12,v0,v1,v2,v113,v4] .nil .nil) .nil))) (.node [v12,v0,v1,v2,v3,v64] (.node [v12,v0,v1,v2,v3,v4] (.node [v12,v0,v1,v2,v3,v97] (.node [v12,v0,v1,v2,v3,v53] .nil .nil) .nil) (.node [v12,v0,v1,v2,v3,v161] (.node [v12,v0,v1,v2,v3,v103] .nil .nil) .nil)) (.node [v12,v0,v1,v2,v4,v79] (.node [v12,v0,v1,v2,v169,v4] (.node [v12,v0,v1,v2,v3,v239] .nil .nil) .nil) (.node [v12,v0,v240,v2,v3,v4] (.node [v12,v0,v1,v112,v3,v4] .nil .nil) .nil)))) (.node [v241,v0,v1,v2,v3,v4] (.node [v12,v101,v1,v2,v3,v4] (.node [v12,v0,v80,v2,v3,v4] (.node [v12,v0,v242,v2,v3,v4] (.node [v12,v0,v243,v2,v3,v4] .nil .nil) .nil) (.node [v12,v50,v1,v2,v3,v4] (.node [v12,v0,v2,v3,v4,v116] .nil .nil) .nil)) (.node [v244,v0,v1,v2,v3,v4] (.node [v245,v0,v1,v2,v3,v4] (.node [v12,v72,v1,v2,v3,v4] .nil .nil) .nil) (.node [v246,v0,v1,v2,v3,v4] (.node [v247,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v248,v0,v1,v2,v3,v4] (.node [v249,v0,v1,v2,v3,v4] (.node [v250,v0,v1,v2,v3,v4] (.node [v251,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v252,v0,v1,v2,v3,v4] (.node [v253,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v254,v0,v80,v2,v3,v4] (.node [v254,v0,v1,v2,v3,v4] (.node [v255,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v256,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := (.node [v257,v0,v1,v2,v4,v79] (.node [v258,v0,v1,v2,v3,v4] (.node [v259,v0,v1,v260,v3,v4] (.node [v259,v0,v55,v2,v3,v4] (.node [v259,v54,v0,v1,v3,v4] (.node [v259,v261,v0,v1,v3,v4] .nil .nil) .nil) (.node [v259,v0,v1,v192,v3,v4] (.node [v259,v0,v1,v2,v4,v79] .nil .nil) .nil)) (.node [v262,v0,v1,v2,v3,v4] (.node [v263,v0,v1,v2,v3,v4] (.node [v259,v0,v1,v264,v3,v4] .nil .nil) .nil) (.node [v265,v0,v1,v2,v3,v4] (.node [v266,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v257,v48,v0,v1,v2,v4] (.node [v26,v0,v78,v226,v3,v4] (.node [v267,v0,v1,v2,v3,v4] (.node [v268,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v257,v269,v0,v1,v2,v4] (.node [v26,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v257,v0,v94,v1,v2,v4] (.node [v257,v0,v108,v1,v2,v4] (.node [v257,v95,v1,v2,v4,v5] .nil .nil) .nil) (.node [v257,v0,v1,v2,v4,v93] (.node [v257,v0,v1,v2,v175,v4] .nil .nil) .nil)))) (.node [v270,v0,v1,v2,v3,v4] (.node [v271,v0,v37,v2,v3,v4] (.node [v271,v36,v0,v1,v2,v3] (.node [v271,v272,v0,v1,v2,v3] (.node [v257,v0,v2,v4,v5,v116] .nil .nil) .nil) (.node [v271,v0,v273,v1,v2,v3] (.node [v271,v63,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v271,v0,v1,v2,v3,v274] (.node [v271,v0,v1,v2,v3,v196] (.node [v271,v0,v1,v275,v2,v3] .nil .nil) .nil) (.node [v271,v0,v1,v2,v3,v64] (.node [v271,v0,v1,v2,v3,v71] .nil .nil) .nil))) (.node [v276,v0,v1,v2,v3,v4] (.node [v10,v0,v84,v2,v3,v228] (.node [v277,v0,v1,v2,v3,v4] (.node [v278,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v279,v0,v1,v2,v3,v4] (.node [v10,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v31,v74,v1,v3,v4,v218] (.node [v31,v67,v0,v1,v2,v4] (.node [v31,v28,v0,v1,v2,v3] .nil .nil) .nil) (.node [v31,v68,v0,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v259,v280,v0,v1,v3,v4] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v12,v0,v66,v2,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrll : BinaryTree (List W) := (.node [v29,v63,v1,v2,v3,v4] (.node [v30,v0,v1,v2,v3,v53] (.node [v30,v39,v0,v1,v2,v3] (.node [v31,v0,v1,v2,v3,v4] (.node [v31,v0,v1,v2,v3,v76] (.node [v31,v0,v1,v2,v81,v4] .nil .nil) .nil) (.node [v281,v0,v2,v3,v4,v116] (.node [v281,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v30,v60,v0,v1,v3,v4] (.node [v30,v42,v2,v3,v4,v213] (.node [v30,v47,v0,v1,v2,v4] .nil .nil) .nil) (.node [v30,v0,v1,v2,v43,v4] (.node [v30,v0,v1,v52,v3,v4] .nil .nil) .nil))) (.node [v32,v0,v1,v98,v3,v4] (.node [v32,v57,v0,v1,v3,v4] (.node [v32,v38,v0,v1,v2,v3] (.node [v30,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v32,v0,v132,v2,v4,v229] (.node [v32,v95,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v32,v101,v1,v2,v3,v4] (.node [v32,v0,v1,v2,v3,v4] (.node [v32,v0,v1,v2,v3,v97] .nil .nil) .nil) (.node [v29,v65,v0,v2,v3,v4] (.node [v29,v46,v0,v1,v2,v4] .nil .nil) .nil)))) (.node [v282,v0,v1,v2,v24,v5] (.node [v283,v0,v1,v2,v3,v4] (.node [v29,v0,v1,v2,v113,v4] (.node [v29,v0,v1,v136,v3,v138] (.node [v29,v0,v66,v2,v3,v4] .nil .nil) .nil) (.node [v29,v72,v1,v2,v3,v4] (.node [v29,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v284,v0,v1,v2,v3,v4] (.node [v285,v0,v1,v2,v3,v4] (.node [v286,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v287,v0,v1,v2,v3,v4] (.node [v288,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v199,v0,v1,v2,v3,v51] (.node [v199,v0,v84,v9,v2,v3] (.node [v289,v6,v1,v2,v3,v5] (.node [v290,v6,v1,v2,v3,v5] .nil .nil) .nil) (.node [v199,v0,v1,v2,v13,v5] (.node [v199,v0,v37,v2,v3,v5] .nil .nil) .nil)) (.node [v199,v291,v1,v2,v3,v5] (.node [v199,v292,v1,v2,v3,v5] (.node [v199,v293,v1,v2,v3,v5] .nil .nil) .nil) (.node [v199,v200,v9,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := (.node [v201,v202,v0,v9,v1,v2] (.node [v203,v204,v0,v2,v3,v91] (.node [v294,v295,v0,v1,v2,v3] (.node [v296,v0,v1,v2,v3,v5] (.node [v199,v22,v1,v2,v3,v5] (.node [v199,v297,v1,v2,v3,v5] .nil .nil) .nil) (.node [v298,v0,v1,v2,v3,v5] (.node [v198,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v203,v204,v0,v9,v2,v3] (.node [v203,v204,v0,v86,v3,v5] (.node [v294,v0,v1,v2,v4,v79] .nil .nil) .nil) (.node [v203,v204,v0,v2,v3,v5] (.node [v203,v204,v0,v90,v2,v3] .nil .nil) .nil))) (.node [v203,v0,v1,v112,v3,v5] (.node [v203,v11,v0,v2,v3,v5] (.node [v203,v65,v0,v2,v3,v5] (.node [v203,v204,v0,v112,v3,v5] .nil .nil) .nil) (.node [v203,v0,v1,v2,v113,v5] (.node [v203,v63,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v299,v0,v1,v2,v3,v5] (.node [v203,v0,v300,v2,v3,v5] (.node [v203,v0,v301,v2,v3,v5] .nil .nil) .nil) (.node [v302,v0,v9,v2,v3,v4] (.node [v299,v0,v80,v2,v3,v5] .nil .nil) .nil)))) (.node [v35,v0,v1,v2,v3,v5] (.node [v201,v0,v1,v2,v303,v5] (.node [v201,v23,v1,v2,v3,v5] (.node [v201,v15,v0,v1,v2,v5] (.node [v201,v202,v0,v1,v2,v5] .nil .nil) .nil) (.node [v201,v0,v1,v2,v304,v5] (.node [v201,v0,v84,v9,v2,v3] .nil .nil) .nil)) (.node [v305,v0,v1,v2,v3,v5] (.node [v306,v0,v1,v2,v3,v5] (.node [v307,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v35,v0,v9,v1,v2,v3] (.node [v35,v19,v1,v2,v224,v5] .nil .nil) .nil))) (.node [v33,v58,v0,v1,v3,v5] (.node [v272,v0,v1,v2,v308,v3] (.node [v272,v295,v0,v1,v2,v3] (.node [v272,v36,v0,v1,v2,v3] .nil .nil) .nil) (.node [v33,v58,v0,v9,v1,v3] (.node [v272,v0,v1,v2,v4,v79] .nil .nil) .nil)) (.node [v33,v63,v1,v2,v3,v5] (.node [v33,v34,v0,v1,v3,v5] (.node [v33,v14,v0,v1,v3,v5] .nil .nil) .nil) (.node [v33,v0,v78,v9,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v199,v200,v1,v2,v3,v5] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrl : BinaryTree (List W) := (.node [v38,v0,v1,v98,v3,v5] (.node [v39,v47,v0,v1,v2,v5] (.node [v28,v0,v75,v2,v3,v5] (.node [v28,v74,v1,v3,v5,v218] (.node [v28,v67,v0,v1,v2,v5] (.node [v309,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v28,v0,v9,v1,v2,v3] (.node [v28,v68,v0,v2,v3,v5] .nil .nil) .nil)) (.node [v28,v0,v1,v2,v3,v5] (.node [v28,v0,v1,v2,v3,v82] (.node [v28,v0,v1,v2,v81,v5] .nil .nil) .nil) (.node [v310,v0,v2,v3,v5,v116] (.node [v310,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v39,v0,v1,v2,v3,v44] (.node [v39,v0,v9,v1,v2,v3] (.node [v39,v60,v0,v1,v3,v5] (.node [v39,v42,v2,v3,v5,v213] .nil .nil) .nil) (.node [v39,v0,v1,v2,v43,v5] (.node [v39,v0,v1,v52,v3,v5] .nil .nil) .nil)) (.node [v38,v95,v1,v2,v3,v5] (.node [v38,v57,v0,v1,v3,v5] (.node [v39,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v38,v0,v9,v1,v2,v3] (.node [v38,v0,v132,v2,v5,v229] .nil .nil) .nil)))) (.node [v36,v0,v1,v2,v3,v4] (.node [v311,v0,v1,v2,v3,v5] (.node [v38,v101,v1,v2,v3,v5] (.node [v38,v0,v1,v2,v3,v5] (.node [v38,v0,v1,v2,v3,v93] .nil .nil) .nil) (.node [v312,v0,v1,v2,v3,v5] (.node [v313,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v314,v0,v1,v2,v3,v5] (.node [v315,v0,v1,v2,v3,v5] (.node [v316,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v317] (.node [v36,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v206,v0,v1,v2,v4,v51] (.node [v318,v19,v1,v2,v4,v5] (.node [v36,v0,v1,v2,v3,v319] (.node [v36,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v206,v0,v1,v2,v20,v5] (.node [v320,v19,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v206,v321,v1,v2,v4,v5] (.node [v206,v322,v1,v2,v4,v5] (.node [v206,v323,v1,v2,v4,v5] .nil .nil) .nil) (.node [v206,v207,v9,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := (.node [v324,v85,v0,v1,v2,v4] (.node [v210,v0,v1,v325,v4,v5] (.node [v210,v211,v0,v9,v1,v4] (.node [v326,v0,v1,v2,v4,v5] (.node [v206,v25,v1,v2,v4,v5] (.node [v206,v327,v1,v2,v4,v5] .nil .nil) .nil) (.node [v210,v211,v0,v70,v4,v5] (.node [v205,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v210,v211,v0,v1,v4,v69] (.node [v210,v211,v0,v1,v4,v5] (.node [v210,v211,v0,v1,v73,v4] .nil .nil) .nil) (.node [v210,v16,v0,v1,v4,v5] (.node [v210,v211,v0,v80,v4,v5] .nil .nil) .nil))) (.node [v328,v0,v1,v2,v4,v5] (.node [v202,v23,v1,v2,v4,v5] (.node [v202,v15,v0,v1,v2,v5] (.node [v210,v0,v1,v329,v4,v5] .nil .nil) .nil) (.node [v202,v0,v1,v2,v330,v5] (.node [v202,v0,v1,v2,v331,v5] .nil .nil) .nil)) (.node [v41,v6,v1,v2,v212,v5] (.node [v332,v0,v1,v2,v4,v5] (.node [v333,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v41,v0,v1,v2,v4,v5] (.node [v41,v0,v9,v1,v2,v4] .nil .nil) .nil)))) (.node [v208,v209,v0,v2,v4,v100] (.node [v269,v0,v1,v2,v334,v4] (.node [v269,v85,v0,v1,v2,v4] (.node [v269,v335,v0,v1,v2,v4] (.node [v269,v48,v0,v1,v2,v4] .nil .nil) .nil) (.node [v269,v0,v37,v2,v3,v4] (.node [v269,v119,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v208,v209,v0,v9,v2,v4] (.node [v269,v0,v1,v2,v3,v64] (.node [v269,v0,v1,v2,v3,v161] .nil .nil) .nil) (.node [v208,v209,v0,v2,v4,v5] (.node [v208,v209,v0,v94,v2,v4] .nil .nil) .nil))) (.node [v208,v0,v336,v2,v4,v5] (.node [v208,v19,v221,v2,v4,v5] (.node [v208,v337,v0,v2,v4,v5] (.node [v208,v18,v0,v2,v4,v5] .nil .nil) .nil) (.node [v208,v95,v1,v2,v4,v5] (.node [v208,v338,v0,v2,v4,v5] .nil .nil) .nil)) (.node [v208,v0,v2,v4,v5,v116] (.node [v208,v0,v2,v43,v4,v5] (.node [v208,v0,v52,v3,v4,v5] .nil .nil) .nil) (.node [v339,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v206,v207,v1,v2,v4,v5] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v33,v0,v1,v340,v3,v5] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v31,v0,v75,v2,v3,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrlll : BinaryTree (List W) := (.node [v341,v0,v1,v2,v4,v5] (.node [v47,v0,v1,v2,v53,v5] (.node [v67,v0,v1,v2,v4,v82] (.node [v67,v0,v9,v1,v2,v4] (.node [v67,v68,v0,v2,v4,v5] (.node [v67,v74,v1,v4,v5,v218] .nil .nil) .nil) (.node [v67,v0,v1,v2,v76,v5] (.node [v67,v0,v75,v2,v4,v5] .nil .nil) .nil)) (.node [v47,v60,v0,v1,v4,v5] (.node [v47,v42,v2,v4,v5,v213] (.node [v67,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v47,v0,v1,v52,v4,v5] (.node [v47,v0,v9,v1,v2,v4] .nil .nil) .nil))) (.node [v46,v0,v66,v2,v4,v5] (.node [v46,v65,v0,v2,v4,v5] (.node [v47,v0,v1,v2,v4,v5] (.node [v47,v0,v1,v2,v4,v44] .nil .nil) .nil) (.node [v46,v0,v9,v1,v2,v4] (.node [v46,v63,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v46,v0,v1,v2,v4,v5] (.node [v46,v0,v1,v2,v4,v71] (.node [v46,v0,v1,v136,v5,v138] .nil .nil) .nil) (.node [v342,v0,v1,v2,v4,v5] (.node [v46,v72,v1,v2,v4,v5] .nil .nil) .nil)))) (.node [v343,v0,v1,v2,v3,v4] (.node [v48,v0,v1,v2,v4] (.node [v344,v0,v9,v2,v3,v4] (.node [v345,v0,v1,v2,v4,v5] (.node [v346,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v48,v0,v1,v2,v3,v4] (.node [v48,v0,v1,v2,v347,v4] .nil .nil) .nil)) (.node [v45,v0,v1,v2,v13,v4] (.node [v48,v0,v1,v2,v4,v348] (.node [v48,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v349,v0,v1,v2,v3,v4] (.node [v45,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v350,v0,v1,v2,v3,v4] (.node [v15,v0,v1,v2,v4,v5] (.node [v15,v0,v1,v2,v3,v5] (.node [v15,v0,v1,v2,v24,v5] .nil .nil) .nil) (.node [v15,v0,v1,v2,v5] (.node [v15,v0,v1,v2,v236,v5] .nil .nil) .nil)) (.node [v49,v0,v1,v2,v3,v4] (.node [v49,v0,v1,v2,v24,v236] (.node [v351,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v352,v0,v78,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := (.node [v42,v52,v3,v4,v5,v213] (.node [v214,v0,v1,v113,v4,v5] (.node [v214,v215,v0,v3,v4,v5] (.node [v214,v215,v0,v9,v3,v4] (.node [v353,v77,v0,v1,v3,v4] (.node [v354,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v214,v215,v0,v92,v3,v4] (.node [v214,v215,v0,v88,v3,v5] .nil .nil) .nil)) (.node [v214,v65,v0,v3,v4,v5] (.node [v214,v215,v0,v3,v103,v5] (.node [v214,v215,v0,v3,v4,v105] .nil .nil) .nil) (.node [v214,v63,v1,v3,v4,v5] (.node [v214,v17,v0,v3,v4,v5] .nil .nil) .nil))) (.node [v355,v0,v1,v3,v5,v138] (.node [v214,v0,v356,v3,v4,v5] (.node [v214,v0,v80,v3,v4,v5] (.node [v214,v0,v1,v3,v103,v5] .nil .nil) .nil) (.node [v357,v0,v9,v2,v3,v4] (.node [v358,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v42,v0,v52,v3,v4,v5] (.node [v42,v60,v3,v4,v5,v213] (.node [v359,v1,v2,v3,v4,v360] .nil .nil) .nil) (.node [v42,v1,v2,v43,v4,v5] (.node [v42,v9,v2,v3,v4,v213] .nil .nil) .nil)))) (.node [v361,v0,v1,v2,v3,v4] (.node [v42,v2,v3,v4,v5,v116] (.node [v42,v2,v3,v53,v5,v213] (.node [v42,v2,v43,v4,v5,v213] (.node [v42,v2,v27,v3,v4,v5] .nil .nil) .nil) (.node [v42,v2,v3,v4,v5,v362] (.node [v42,v2,v3,v4,v44,v213] .nil .nil) .nil)) (.node [v211,v16,v0,v1,v4,v5] (.node [v363,v0,v9,v2,v3,v4] (.node [v42,v2,v3,v4,v5,v213] .nil .nil) .nil) (.node [v211,v0,v1,v364,v4,v5] (.node [v211,v0,v78,v9,v3,v4] .nil .nil) .nil))) (.node [v216,v217,v9,v1,v3,v4] (.node [v216,v0,v78,v9,v3,v4] (.node [v280,v77,v0,v1,v3,v4] (.node [v280,v54,v0,v1,v3,v4] .nil .nil) .nil) (.node [v216,v365,v1,v3,v4,v5] (.node [v216,v0,v75,v3,v4,v5] .nil .nil) .nil)) (.node [v58,v14,v0,v1,v3,v5] (.node [v216,v1,v21,v3,v4,v5] (.node [v216,v217,v1,v3,v4,v5] .nil .nil) .nil) (.node [v58,v59,v0,v1,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v366,v0,v1,v2,v3,v4] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrl : BinaryTree (List W) := (.node [v54,v0,v1,v367,v3,v4] (.node [v57,v0,v1,v3,v4,v5] (.node [v57,v95,v1,v3,v4,v5] (.node [v368,v0,v1,v3,v4,v5] (.node [v58,v0,v1,v369,v3,v5] (.node [v58,v0,v37,v2,v3,v5] .nil .nil) .nil) (.node [v57,v215,v0,v3,v4,v5] (.node [v368,v0,v3,v4,v5,v116] .nil .nil) .nil)) (.node [v57,v0,v9,v1,v3,v4] (.node [v57,v0,v132,v4,v5,v229] (.node [v57,v0,v78,v3,v4,v5] .nil .nil) .nil) (.node [v57,v0,v1,v3,v4,v93] (.node [v57,v0,v1,v3,v97,v5] .nil .nil) .nil))) (.node [v60,v0,v1,v3,v4,v44] (.node [v60,v0,v9,v1,v3,v4] (.node [v57,v101,v1,v3,v4,v5] (.node [v57,v0,v80,v3,v4,v5] .nil .nil) .nil) (.node [v60,v0,v1,v3,v53,v5] (.node [v60,v0,v1,v43,v4,v5] .nil .nil) .nil)) (.node [v370,v0,v1,v3,v4,v5] (.node [v371,v0,v1,v3,v4,v5] (.node [v60,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v56,v0,v1,v2,v3,v5] (.node [v372,v0,v1,v3,v4,v5] .nil .nil) .nil)))) (.node [v14,v0,v1,v3,v5] (.node [v62,v0,v9,v1,v2,v3] (.node [v54,v0,v1,v3,v4,v5] (.node [v54,v0,v1,v3,v4] (.node [v54,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v373,v0,v1,v2,v3,v5] (.node [v54,v0,v1,v3,v4,v374] .nil .nil) .nil)) (.node [v14,v0,v1,v136,v3,v5] (.node [v62,v0,v1,v2,v3,v5] (.node [v62,v0,v1,v367,v3,v374] .nil .nil) .nil) (.node [v14,v0,v1,v3,v4,v5] (.node [v14,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v16,v0,v1,v4,v5] (.node [v16,v0,v1,v2,v4,v5] (.node [v16,v0,v1,v237,v4,v5] (.node [v14,v0,v1,v3,v5,v138] .nil .nil) .nil) (.node [v16,v0,v1,v238,v4,v5] (.node [v16,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v375,v0,v9,v2,v3,v4] (.node [v376,v0,v1,v2,v3,v4] (.node [v377,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v215,v85,v0,v9,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := (.node [v74,v0,v78,v9,v3,v4] (.node [v215,v0,v2,v3,v4,v93] (.node [v215,v0,v9,v2,v4,v79] (.node [v215,v0,v9,v88,v2,v3] (.node [v215,v0,v78,v9,v3,v4] (.node [v215,v95,v2,v3,v4,v5] .nil .nil) .nil) (.node [v215,v0,v9,v2,v3,v103] (.node [v215,v0,v9,v2,v3,v4] .nil .nil) .nil)) (.node [v215,v0,v2,v104,v3,v4] (.node [v215,v0,v90,v2,v3,v4] (.node [v215,v0,v168,v2,v3,v4] .nil .nil) .nil) (.node [v215,v0,v2,v3,v97,v5] (.node [v215,v0,v2,v139,v3,v4] .nil .nil) .nil))) (.node [v378,v0,v2,v3,v4,v5] (.node [v215,v0,v112,v3,v4,v5] (.node [v215,v0,v379,v3,v4,v5] (.node [v215,v0,v2,v4,v5,v79] .nil .nil) .nil) (.node [v380,v0,v2,v3,v4,v5] (.node [v215,v0,v381,v3,v4,v5] .nil .nil) .nil)) (.node [v382,v0,v1,v2,v3,v4] (.node [v77,v0,v1,v2,v4,v79] (.node [v77,v0,v78,v9,v3,v4] .nil .nil) .nil) (.node [v74,v68,v3,v4,v5,v218] (.node [v59,v0,v9,v2,v3,v4] .nil .nil) .nil)))) (.node [v204,v85,v0,v9,v2,v4] (.node [v74,v1,v81,v4,v5,v218] (.node [v74,v75,v3,v4,v5,v218] (.node [v74,v9,v1,v3,v4,v218] (.node [v74,v0,v75,v3,v4,v5] .nil .nil) .nil) (.node [v74,v1,v2,v3,v76,v5] (.node [v74,v1,v21,v3,v4,v5] .nil .nil) .nil)) (.node [v74,v1,v3,v4,v5,v362] (.node [v74,v1,v3,v4,v82,v218] (.node [v74,v1,v3,v76,v5,v218] .nil .nil) .nil) (.node [v74,v1,v3,v4,v5,v218] (.node [v74,v1,v3,v4,v5,v383] .nil .nil) .nil))) (.node [v204,v0,v9,v112,v3,v4] (.node [v204,v0,v84,v9,v2,v3] (.node [v204,v0,v86,v9,v3,v4] (.node [v204,v11,v0,v2,v3,v5] .nil .nil) .nil) (.node [v204,v0,v9,v2,v4,v79] (.node [v204,v0,v9,v2,v3,v4] .nil .nil) .nil)) (.node [v204,v0,v2,v3,v4,v145] (.node [v204,v0,v2,v3,v4,v89] (.node [v204,v0,v92,v2,v3,v4] .nil .nil) .nil) (.node [v204,v0,v2,v3,v384,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v215,v17,v0,v3,v4,v5] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v58,v0,v84,v9,v2,v3] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrll : BinaryTree (List W) := (.node [v220,v221,v168,v2,v3,v4] (.node [v61,v0,v367,v3,v4,v374] (.node [v219,v0,v2,v3,v4,v105] (.node [v219,v87,v0,v2,v3,v4] (.node [v385,v0,v1,v2,v3,v4] (.node [v295,v0,v84,v9,v2,v3] .nil .nil) .nil) (.node [v219,v0,v88,v2,v3,v5] (.node [v219,v0,v86,v3,v4,v5] .nil .nil) .nil)) (.node [v386,v0,v2,v3,v4,v5] (.node [v387,v0,v2,v3,v4,v5] (.node [v219,v0,v2,v3,v4,v91] .nil .nil) .nil) (.node [v61,v0,v9,v2,v3,v4] (.node [v388,v0,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v40,v0,v2,v3,v317,v319] (.node [v389,v0,v2,v3,v4,v5] (.node [v61,v0,v2,v3,v4,v105] (.node [v61,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v40,v0,v9,v2,v3,v4] (.node [v389,v0,v2,v3,v5,v64] .nil .nil) .nil)) (.node [v220,v0,v52,v3,v4,v5] (.node [v40,v0,v2,v3,v4,v91] (.node [v40,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v220,v221,v9,v2,v3,v4] (.node [v220,v390,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v65,v0,v136,v3,v5,v138] (.node [v391,v0,v2,v3,v4,v5] (.node [v220,v2,v27,v3,v4,v5] (.node [v220,v221,v2,v3,v4,v172] (.node [v220,v221,v2,v3,v4,v5] .nil .nil) .nil) (.node [v209,v0,v231,v2,v4,v5] (.node [v209,v18,v0,v2,v4,v5] .nil .nil) .nil)) (.node [v65,v0,v84,v2,v3,v5] (.node [v65,v0,v78,v3,v4,v5] (.node [v65,v63,v2,v3,v4,v5] .nil .nil) .nil) (.node [v65,v0,v392,v2,v3,v4] (.node [v65,v0,v9,v2,v3,v4] .nil .nil) .nil))) (.node [v65,v0,v112,v3,v4,v5] (.node [v65,v0,v2,v3,v4,v5] (.node [v65,v0,v2,v3,v4,v71] (.node [v65,v0,v2,v113,v4,v5] .nil .nil) .nil) (.node [v65,v0,v2,v3,v103,v5] (.node [v65,v0,v2,v3,v4,v393] .nil .nil) .nil)) (.node [v68,v0,v9,v2,v3,v4] (.node [v394,v0,v9,v2,v3,v4] (.node [v65,v72,v2,v3,v4,v5] .nil .nil) .nil) (.node [v68,v0,v395,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := (.node [v85,v0,v84,v9,v2,v4] (.node [v396,v0,v2,v3,v4,v5] (.node [v397,v0,v9,v2,v3,v4] (.node [v68,v0,v2,v3,v4,v5] (.node [v68,v0,v2,v3,v4,v82] (.node [v68,v0,v2,v3,v76,v5] .nil .nil) .nil) (.node [v398,v0,v9,v2,v3,v4] (.node [v68,v0,v2,v3,v4,v399] .nil .nil) .nil)) (.node [v400,v0,v2,v3,v4,v5] (.node [v401,v0,v2,v3,v4,v5] (.node [v402,v0,v9,v2,v3,v4] .nil .nil) .nil) (.node [v403,v0,v2,v3,v4,v5] (.node [v404,v0,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v87,v0,v2,v3,v4] (.node [v405,v177,v1,v2,v3,v4] (.node [v405,v406,v1,v2,v3,v4] (.node [v407,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v87,v0,v1,v2,v3,v4] (.node [v87,v0,v9,v2,v3,v4] .nil .nil) .nil)) (.node [v408,v0,v168,v1,v2,v4] (.node [v87,v0,v2,v3,v4,v409] (.node [v87,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v85,v0,v78,v9,v2,v4] (.node [v408,v0,v1,v2,v4,v5] .nil .nil) .nil)))) (.node [v11,v0,v1,v2,v3,v5] (.node [v85,v0,v1,v2,v4,v348] (.node [v85,v0,v94,v1,v2,v4] (.node [v85,v0,v9,v2,v4,v409] (.node [v85,v0,v9,v1,v2,v4] .nil .nil) .nil) (.node [v85,v0,v1,v2,v4,v79] (.node [v85,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v83,v0,v1,v2,v3,v4] (.node [v410,v0,v1,v2,v3,v4] (.node [v411,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v11,v0,v84,v2,v3,v5] (.node [v412,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v18,v0,v132,v2,v4,v5] (.node [v11,v0,v2,v3,v5] (.node [v11,v0,v2,v3,v228,v5] (.node [v11,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v413,v0,v1,v2,v4,v5] (.node [v413,v0,v9,v1,v2,v4] .nil .nil) .nil)) (.node [v18,v0,v2,v4,v5] (.node [v18,v0,v2,v3,v4,v5] (.node [v18,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v18,v0,v2,v4,v5,v229] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v68,v0,v2,v81,v4,v5] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrl : BinaryTree (List W) := (.node [v19,v1,v2,v414,v4,v5] (.node [v19,v415,v1,v2,v4,v5] (.node [v416,v0,v78,v3,v4,v5] (.node [v17,v0,v2,v3,v4,v5] (.node [v17,v0,v1,v3,v4,v5] (.node [v17,v0,v78,v3,v4,v5] .nil .nil) .nil) (.node [v17,v0,v3,v4,v5] (.node [v17,v0,v226,v3,v4,v5] .nil .nil) .nil)) (.node [v19,v6,v1,v2,v24,v5] (.node [v417,v0,v1,v2,v4,v5] (.node [v417,v0,v9,v1,v2,v4] .nil .nil) .nil) (.node [v19,v0,v1,v2,v4,v51] (.node [v19,v0,v1,v2,v20,v5] .nil .nil) .nil))) (.node [v19,v1,v2,v3,v20,v5] (.node [v19,v107,v2,v224,v4,v5] (.node [v19,v108,v1,v2,v224,v4] (.node [v19,v25,v1,v2,v4,v5] .nil .nil) .nil) (.node [v19,v9,v1,v2,v224,v4] (.node [v19,v109,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v19,v1,v2,v20,v5] (.node [v19,v1,v2,v20,v4,v5] (.node [v19,v1,v2,v20,v224,v5] .nil .nil) .nil) (.node [v19,v1,v2,v418,v4,v5] (.node [v19,v1,v2,v419,v4,v5] .nil .nil) .nil)))) (.node [v119,v0,v108,v1,v2,v4] (.node [v420,v221,v2,v3,v4,v5] (.node [v19,v1,v2,v224,v4,v5] (.node [v19,v1,v2,v421,v4,v5] (.node [v19,v1,v2,v422,v4,v5] .nil .nil) .nil) (.node [v19,v2,v224,v4,v5,v116] (.node [v19,v1,v2,v224,v4,v117] .nil .nil) .nil)) (.node [v423,v0,v1,v2,v4,v5] (.node [v121,v0,v1,v2,v4,v5] (.node [v424,v177,v1,v2,v3,v4] .nil .nil) .nil) (.node [v119,v127,v0,v1,v2,v5] (.node [v225,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v425,v0,v1,v2,v4,v5] (.node [v119,v0,v1,v2,v4,v348] (.node [v119,v0,v1,v2,v4,v5] (.node [v119,v0,v9,v1,v2,v4] .nil .nil) .nil) (.node [v425,v0,v9,v1,v2,v4] (.node [v119,v0,v1,v2,v161,v5] .nil .nil) .nil)) (.node [v426,v0,v1,v2,v4,v5] (.node [v427,v0,v1,v2,v3,v4] (.node [v428,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v34,v0,v9,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := (.node [v429,v0,v1,v2,v3,v5] (.node [v6,v1,v430,v2,v3,v5] (.node [v6,v0,v37,v2,v3,v5] (.node [v431,v1,v2,v3,v4,v5] (.node [v431,v9,v1,v2,v3,v4] (.node [v432,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v6,v0,v84,v9,v2,v3] (.node [v433,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v6,v434,v1,v2,v3,v5] (.node [v6,v0,v1,v2,v3,v51] (.node [v6,v0,v1,v2,v13,v5] .nil .nil) .nil) (.node [v6,v9,v1,v2,v3,v212] (.node [v6,v22,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v6,v1,v2,v3,v435,v5] (.node [v6,v1,v2,v13,v212,v5] (.node [v6,v1,v2,v13,v4,v5] (.node [v6,v1,v2,v13,v3,v5] .nil .nil) .nil) (.node [v6,v1,v2,v3,v419,v5] (.node [v6,v1,v2,v13,v5] .nil .nil) .nil)) (.node [v6,v1,v2,v3,v436,v5] (.node [v6,v1,v2,v3,v437,v5] (.node [v6,v1,v2,v3,v438,v5] .nil .nil) .nil) (.node [v102,v0,v1,v2,v3,v5] (.node [v6,v1,v2,v3,v212,v5] .nil .nil) .nil)))) (.node [v23,v0,v1,v2,v24,v5] (.node [v439,v0,v1,v2,v3,v5] (.node [v127,v0,v1,v2,v3,v5] (.node [v127,v0,v9,v1,v2,v3] (.node [v227,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v439,v0,v9,v1,v2,v3] (.node [v127,v0,v1,v2,v169,v5] .nil .nil) .nil)) (.node [v440,v1,v2,v3,v4,v5] (.node [v440,v9,v1,v2,v3,v4] (.node [v441,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v130,v1,v2,v3,v4,v5] (.node [v131,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v23,v1,v2,v3,v4,v5] (.node [v23,v1,v2,v24,v4,v5] (.node [v23,v1,v2,v24,v3,v5] (.node [v23,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v1,v2,v24,v5] (.node [v23,v1,v2,v24,v236,v5] .nil .nil) .nil)) (.node [v442,v1,v2,v3,v4,v5] (.node [v443,v1,v2,v3,v4,v5] (.node [v444,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v445,v120,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v432,v0,v9,v1,v2,v3] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v446,v0,v1,v2,v3,v4] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v204,v0,v2,v3,v103,v5] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v447,v0,v1,v2,v4,v5] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rllll : BinaryTree (List W) := (.node [v63,v1,v136,v2,v3,v5] (.node [v95,v1,v2,v3,v4,v93] (.node [v95,v78,v2,v3,v4,v5] (.node [v190,v1,v2,v3,v4,v448] (.node [v445,v1,v2,v3,v4,v448] (.node [v445,v1,v2,v3,v4,v360] .nil .nil) .nil) (.node [v95,v221,v2,v3,v4,v5] (.node [v449,v1,v2,v3,v4,v448] .nil .nil) .nil)) (.node [v95,v9,v1,v2,v3,v4] (.node [v95,v132,v2,v4,v5,v229] (.node [v95,v132,v1,v2,v4,v5] .nil .nil) .nil) (.node [v95,v1,v2,v3,v97,v5] (.node [v95,v1,v98,v3,v4,v5] .nil .nil) .nil))) (.node [v450,v1,v2,v3,v4,v5] (.node [v95,v2,v3,v4,v5,v116] (.node [v95,v1,v2,v4,v5,v348] (.node [v95,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v451,v1,v2,v3,v4,v5] (.node [v95,v2,v3,v4,v5,v213] .nil .nil) .nil)) (.node [v63,v84,v1,v2,v3,v5] (.node [v63,v78,v1,v3,v4,v5] (.node [v452,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v63,v66,v2,v3,v4,v5] (.node [v63,v9,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v453,v1,v2,v3,v4,v5] (.node [v454,v1,v2,v3,v4,v5] (.node [v63,v1,v2,v3,v4,v71] (.node [v63,v1,v2,v113,v4,v5] (.node [v63,v1,v136,v3,v5,v138] .nil .nil) .nil) (.node [v63,v1,v2,v3,v5,v319] (.node [v63,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v455,v1,v2,v3,v4,v5] (.node [v456,v1,v2,v3,v4,v5] (.node [v457,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v458,v1,v2,v3,v4,v5] (.node [v459,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v460,v1,v2,v3,v4] (.node [v461,v1,v2,v3,v4,v5] (.node [v462,v1,v2,v3,v4,v5] (.node [v463,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v464,v1,v2,v3,v5] (.node [v465,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v120,v1,v2,v3,v4] (.node [v0,v177,v1,v2,v4,v79] (.node [v0,v406,v1,v2,v4,v79] .nil .nil) .nil) (.node [v0,v466,v9,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := (.node [v0,v78,v467,v3,v4,v5] (.node [v0,v78,v9,v226,v3,v4] (.node [v0,v468,v1,v469,v3,v4] (.node [v0,v137,v9,v2,v3,v4] (.node [v0,v25,v1,v2,v4,v5] (.node [v0,v470,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v468,v1,v2,v4,v79] (.node [v0,v137,v1,v3,v5,v138] .nil .nil) .nil)) (.node [v0,v78,v9,v2,v3,v4] (.node [v0,v78,v9,v237,v3,v4] (.node [v0,v78,v84,v3,v5,v138] .nil .nil) .nil) (.node [v0,v78,v9,v469,v3,v4] (.node [v0,v78,v9,v2,v4,v79] .nil .nil) .nil))) (.node [v0,v78,v471,v3,v4,v5] (.node [v0,v78,v1,v113,v4,v5] (.node [v0,v78,v168,v2,v3,v4] (.node [v0,v78,v9,v3,v4,v138] .nil .nil) .nil) (.node [v0,v78,v90,v2,v3,v4] (.node [v0,v78,v1,v3,v103,v5] .nil .nil) .nil)) (.node [v0,v78,v2,v3,v97,v5] (.node [v0,v78,v2,v104,v3,v4] (.node [v0,v78,v80,v3,v4,v5] .nil .nil) .nil) (.node [v0,v78,v2,v4,v5,v79] (.node [v0,v78,v2,v3,v4,v93] .nil .nil) .nil)))) (.node [v0,v134,v1,v3,v4,v5] (.node [v0,v78,v472,v3,v4,v5] (.node [v0,v78,v469,v3,v4,v5] (.node [v0,v78,v104,v226,v3,v4] (.node [v0,v78,v112,v3,v4,v5] .nil .nil) .nil) (.node [v0,v78,v473,v3,v4,v5] (.node [v0,v78,v474,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v475,v9,v2,v3,v4] (.node [v0,v78,v226,v3,v4,v5] (.node [v0,v78,v476,v3,v4,v5] .nil .nil) .nil) (.node [v0,v477,v9,v2,v3,v4] (.node [v0,v478,v9,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v86,v1,v90,v3,v4] (.node [v0,v86,v9,v2,v3,v4] (.node [v0,v86,v9,v1,v3,v4] (.node [v0,v142,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v86,v9,v3,v4,v5] (.node [v0,v86,v9,v3,v4] .nil .nil) .nil)) (.node [v0,v479,v1,v3,v4,v5] (.node [v0,v86,v1,v3,v4,v91] (.node [v0,v86,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v480,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v0,v22,v1,v2,v3,v5] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrl : BinaryTree (List W) := (.node [v0,v70,v2,v3,v4,v5] (.node [v0,v107,v9,v2,v3,v4] (.node [v0,v481,v1,v2,v3,v4] (.node [v0,v482,v107,v2,v3,v4] (.node [v0,v483,v1,v2,v3,v4] (.node [v0,v484,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v485,v1,v2,v3,v4] (.node [v0,v482,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v108,v1,v2,v4,v348] (.node [v0,v108,v1,v2,v3,v4] (.node [v0,v108,v107,v2,v3,v4] .nil .nil) .nil) (.node [v0,v486,v2,v3,v4,v5] (.node [v0,v108,v2,v3,v4,v116] .nil .nil) .nil))) (.node [v0,v487,v1,v2,v3,v4] (.node [v0,v488,v2,v3,v4,v5] (.node [v0,v107,v2,v3,v4,v117] (.node [v0,v107,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v489,v1,v2,v3,v4] (.node [v0,v489,v70,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v490,v2,v3,v4,v5] (.node [v0,v491,v2,v3,v4,v5] (.node [v0,v492,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v70,v2,v73,v3,v4] (.node [v0,v70,v9,v2,v3,v4] .nil .nil) .nil)))) (.node [v0,v132,v2,v4,v93,v229] (.node [v0,v493,v1,v2,v3,v4] (.node [v0,v494,v2,v3,v4,v5] (.node [v0,v495,v2,v3,v4,v5] (.node [v0,v70,v2,v3,v4,v69] .nil .nil) .nil) (.node [v0,v496,v2,v3,v4,v5] (.node [v0,v497,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v132,v9,v2,v4,v229] (.node [v0,v498,v1,v2,v4,v79] (.node [v0,v499,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v132,v2,v97,v5,v229] (.node [v0,v132,v98,v4,v5,v229] .nil .nil) .nil))) (.node [v0,v500,v1,v2,v3,v146] (.node [v0,v501,v9,v2,v3,v4] (.node [v0,v132,v2,v4,v5,v229] (.node [v0,v132,v2,v4,v5,v116] .nil .nil) .nil) (.node [v0,v502,v9,v2,v3,v4] (.node [v0,v109,v9,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v84,v9,v2,v3,v146] (.node [v0,v84,v9,v2,v3,v4] (.node [v0,v84,v9,v2,v24,v3] .nil .nil) .nil) (.node [v0,v84,v9,v2,v3,v228] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := (.node [v0,v503,v66,v2,v3,v4] (.node [v0,v84,v2,v3,v504,v5] (.node [v0,v84,v2,v3,v4,v89] (.node [v0,v84,v1,v112,v3,v5] (.node [v0,v84,v1,v2,v113,v5] (.node [v0,v84,v9,v2,v4,v79] .nil .nil) .nil) (.node [v0,v84,v505,v2,v3,v5] (.node [v0,v84,v92,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v84,v2,v3,v146,v5] (.node [v0,v84,v2,v3,v89,v228] (.node [v0,v84,v2,v3,v103,v5] .nil .nil) .nil) (.node [v0,v84,v2,v3,v506,v5] (.node [v0,v84,v2,v3,v507,v5] .nil .nil) .nil))) (.node [v0,v508,v2,v3,v4,v5] (.node [v0,v509,v9,v2,v3,v4] (.node [v0,v510,v9,v2,v3,v4] (.node [v0,v84,v2,v3,v228,v5] .nil .nil) .nil) (.node [v0,v511,v9,v2,v3,v4] (.node [v0,v512,v9,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v513,v9,v2,v3,v4] (.node [v0,v514,v9,v2,v3,v4] (.node [v0,v515,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v516,v1,v2,v3,v4] (.node [v0,v516,v75,v2,v3,v4] .nil .nil) .nil)))) (.node [v0,v9,v1,v2,v517,v4] (.node [v0,v9,v1,v88,v2,v3] (.node [v0,v9,v37,v2,v3,v4] (.node [v0,v9,v55,v2,v3,v4] (.node [v0,v503,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v9,v66,v2,v3,v4] (.node [v0,v9,v75,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v9,v1,v52,v3,v4] (.node [v0,v9,v1,v136,v3,v138] (.node [v0,v9,v1,v237,v238,v4] .nil .nil) .nil) (.node [v0,v9,v1,v2,v518,v4] (.node [v0,v9,v1,v98,v3,v4] .nil .nil) .nil))) (.node [v0,v9,v1,v2,v113,v4] (.node [v0,v9,v1,v2,v13,v4] (.node [v0,v9,v1,v2,v519,v4] (.node [v0,v9,v1,v2,v24,v236] .nil .nil) .nil) (.node [v0,v9,v1,v2,v43,v4] (.node [v0,v9,v1,v2,v81,v4] .nil .nil) .nil)) (.node [v0,v9,v1,v2,v3,v53] (.node [v0,v9,v1,v2,v3,v76] (.node [v0,v9,v1,v2,v3,v20] .nil .nil) .nil) (.node [v0,v9,v1,v2,v3,v97] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v84,v9,v2,v3,v138] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v520,v1,v3,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrll : BinaryTree (List W) := (.node [v0,v9,v521,v2,v3,v4] (.node [v0,v9,v1,v2,v4,v522] (.node [v0,v9,v1,v2,v523,v4] (.node [v0,v9,v1,v2,v3,v161] (.node [v0,v9,v1,v2,v3,v163] (.node [v0,v9,v1,v2,v3,v103] .nil .nil) .nil) (.node [v0,v9,v1,v2,v3,v64] (.node [v0,v9,v1,v2,v3,v164] .nil .nil) .nil)) (.node [v0,v9,v1,v2,v169,v4] (.node [v0,v9,v1,v2,v524,v4] (.node [v0,v9,v1,v2,v525,v4] .nil .nil) .nil) (.node [v0,v9,v1,v2,v526,v4] (.node [v0,v9,v1,v2,v527,v4] .nil .nil) .nil))) (.node [v0,v9,v471,v2,v3,v4] (.node [v0,v9,v528,v2,v3,v4] (.node [v0,v9,v1,v112,v3,v4] (.node [v0,v9,v1,v2,v4,v79] .nil .nil) .nil) (.node [v0,v9,v529,v2,v3,v4] (.node [v0,v9,v530,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v9,v88,v2,v3] (.node [v0,v9,v300,v2,v3,v4] (.node [v0,v9,v301,v2,v3,v4] .nil .nil) .nil) (.node [v0,v9,v88,v2,v3,v5] (.node [v0,v9,v88,v2,v3,v4] .nil .nil) .nil)))) (.node [v0,v9,v2,v3,v4,v105] (.node [v0,v9,v2,v139,v3,v4] (.node [v0,v9,v356,v2,v3,v4] (.node [v0,v9,v80,v2,v3,v4] (.node [v0,v9,v505,v2,v3,v4] .nil .nil) .nil) (.node [v0,v9,v531,v2,v3,v4] (.node [v0,v9,v156,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v9,v2,v3,v532,v4] (.node [v0,v9,v2,v3,v150,v4] (.node [v0,v9,v2,v533,v3,v4] .nil .nil) .nil) (.node [v0,v9,v2,v3,v4,v534] (.node [v0,v9,v2,v3,v4,v145] .nil .nil) .nil))) (.node [v0,v9,v2,v3,v4,v409] (.node [v0,v9,v2,v3,v4,v535] (.node [v0,v9,v2,v3,v4,v536] (.node [v0,v9,v2,v3,v4,v91] .nil .nil) .nil) (.node [v0,v9,v2,v3,v4,v537] (.node [v0,v9,v2,v3,v4,v538] .nil .nil) .nil)) (.node [v0,v539,v1,v2,v3,v4] (.node [v0,v9,v2,v4,v409,v79] (.node [v0,v9,v2,v3,v4,v116] .nil .nil) .nil) (.node [v0,v540,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := (.node [v0,v55,v367,v3,v4,v374] (.node [v0,v541,v1,v2,v3,v4] (.node [v0,v542,v1,v2,v3,v4] (.node [v0,v395,v1,v2,v3,v4] (.node [v0,v543,v1,v2,v3,v4] (.node [v0,v544,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v392,v1,v2,v3,v4] (.node [v0,v545,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v94,v1,v2,v3,v4] (.node [v0,v546,v1,v2,v3,v4] (.node [v0,v547,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v548,v1,v2,v3,v4] (.node [v0,v94,v1,v2,v4,v348] .nil .nil) .nil))) (.node [v0,v549,v1,v2,v3,v4] (.node [v0,v168,v1,v2,v4,v550] (.node [v0,v168,v1,v2,v3,v4] (.node [v0,v551,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v552,v1,v2,v3,v4] (.node [v0,v553,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v554,v2,v3,v4,v5] (.node [v0,v555,v2,v3,v4,v5] (.node [v0,v556,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v55,v367,v2,v3,v4] (.node [v0,v557,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v37,v2,v3,v4,v348] (.node [v0,v133,v2,v4,v5,v229] (.node [v0,v558,v2,v3,v4,v5] (.node [v0,v559,v2,v3,v4,v5] (.node [v0,v55,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v560,v1,v2,v3,v4] (.node [v0,v561,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v37,v2,v3,v317,v4] (.node [v0,v562,v2,v3,v5,v64] (.node [v0,v562,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v37,v2,v3,v4,v5] (.node [v0,v37,v2,v3,v317,v319] .nil .nil) .nil))) (.node [v0,v75,v2,v81,v4,v5] (.node [v0,v563,v2,v3,v4,v5] (.node [v0,v564,v2,v3,v4,v5] (.node [v0,v37,v2,v3,v5,v138] .nil .nil) .nil) (.node [v0,v565,v2,v3,v4,v5] (.node [v0,v566,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v75,v2,v3,v4,v5] (.node [v0,v75,v2,v3,v4,v82] (.node [v0,v75,v2,v3,v76,v5] .nil .nil) .nil) (.node [v0,v567,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v568,v1,v2,v3,v4] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrl : BinaryTree (List W) := (.node [v0,v1,v569,v2,v3,v4] (.node [v0,v570,v2,v3,v4,v5] (.node [v0,v571,v2,v3,v4,v5] (.node [v0,v66,v2,v113,v4,v5] (.node [v0,v66,v136,v3,v5,v138] (.node [v0,v572,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v66,v2,v3,v4,v5] (.node [v0,v66,v2,v3,v4,v71] .nil .nil) .nil)) (.node [v0,v573,v2,v3,v4,v5] (.node [v0,v574,v2,v3,v4,v5] (.node [v0,v575,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v576,v2,v3,v4,v5] (.node [v0,v577,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v578,v2,v3,v4] (.node [v0,v579,v2,v3,v4,v5] (.node [v0,v580,v2,v3,v4,v5] (.node [v0,v581,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v582,v2,v3,v4,v5] (.node [v0,v583,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v90,v2,v3,v4] (.node [v0,v1,v584,v2,v3,v4] (.node [v0,v1,v585,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v586,v2,v3,v4] (.node [v0,v1,v90,v112,v3,v4] .nil .nil) .nil)))) (.node [v0,v1,v587,v2,v3,v5] (.node [v0,v1,v88,v92,v2,v3] (.node [v0,v1,v588,v2,v3,v4] (.node [v0,v1,v21,v3,v4,v5] (.node [v0,v1,v589,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v147,v2,v3,v5] (.node [v0,v1,v143,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v590,v2,v3,v5] (.node [v0,v1,v88,v2,v3,v105] (.node [v0,v1,v88,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v591,v2,v3,v5] (.node [v0,v1,v592,v2,v3,v5] .nil .nil) .nil))) (.node [v0,v1,v92,v2,v3,v103] (.node [v0,v1,v160,v2,v3,v4] (.node [v0,v1,v593,v2,v3,v4] (.node [v0,v1,v594,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v92,v2,v3,v4] (.node [v0,v1,v595,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v140,v2,v3,v4] (.node [v0,v1,v596,v2,v3,v4] (.node [v0,v1,v597,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v598,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := (.node [v0,v1,v599,v3,v4,v5] (.node [v0,v1,v367,v3,v4,v600] (.node [v0,v1,v136,v3,v5,v383] (.node [v0,v1,v237,v238,v4,v5] (.node [v0,v1,v237,v601,v4,v5] (.node [v0,v1,v237,v602,v4,v5] .nil .nil) .nil) (.node [v0,v1,v136,v3,v71,v138] (.node [v0,v1,v136,v113,v5,v138] .nil .nil) .nil)) (.node [v0,v1,v367,v2,v4,v79] (.node [v0,v1,v603,v3,v5,v138] (.node [v0,v1,v136,v3,v5,v138] .nil .nil) .nil) (.node [v0,v1,v367,v469,v3,v4] (.node [v0,v1,v367,v604,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v135,v3,v5,v138] (.node [v0,v1,v367,v3,v374,v64] (.node [v0,v1,v367,v3,v4,v374] (.node [v0,v1,v367,v3,v4,v605] .nil .nil) .nil) (.node [v0,v1,v152,v3,v4,v5] (.node [v0,v1,v156,v3,v4,v374] .nil .nil) .nil)) (.node [v0,v1,v52,v3,v53,v5] (.node [v0,v1,v52,v43,v4,v5] (.node [v0,v1,v148,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v52,v3,v4,v5] (.node [v0,v1,v52,v3,v4,v44] .nil .nil) .nil)))) (.node [v0,v1,v606,v3,v4,v5] (.node [v0,v1,v607,v3,v4,v5] (.node [v0,v1,v98,v3,v97,v5] (.node [v0,v1,v608,v3,v4,v5] (.node [v0,v1,v609,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v98,v3,v4,v5] (.node [v0,v1,v98,v3,v4,v93] .nil .nil) .nil)) (.node [v0,v1,v610,v3,v4,v5] (.node [v0,v1,v611,v3,v4,v5] (.node [v0,v1,v612,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v613,v3,v4,v5] (.node [v0,v1,v614,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v615,v3,v4] (.node [v0,v1,v616,v3,v4,v5] (.node [v0,v1,v617,v3,v4,v5] (.node [v0,v1,v618,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v619,v3,v4] (.node [v0,v1,v620,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v621,v3,v4] (.node [v0,v1,v2,v73,v3,v4] (.node [v0,v1,v2,v622,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v623,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v237,v624,v4,v5] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v625,v2,v3,v4,v5] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v9,v1,v2,v3,v4] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v125,v4,v5] (.node [v0,v1,v2,v626,v3,v4] (.node [v0,v1,v2,v627,v3,v4] (.node [v0,v1,v2,v628,v3,v4] (.node [v0,v1,v2,v629,v3,v4] (.node [v0,v1,v2,v517,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v630,v3,v4] (.node [v0,v1,v2,v631,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v104,v3,v4] (.node [v0,v1,v2,v632,v3,v4] (.node [v0,v1,v2,v633,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v634,v3,v4] (.node [v0,v1,v2,v635,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v24,v236,v5] (.node [v0,v1,v2,v24,v435,v5] (.node [v0,v1,v2,v24,v418,v5] (.node [v0,v1,v2,v139,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v24,v636,v5] (.node [v0,v1,v2,v24,v637,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v519,v4,v5] (.node [v0,v1,v2,v638,v3,v4] (.node [v0,v1,v2,v24,v236,v51] .nil .nil) .nil) (.node [v0,v1,v2,v122,v4,v5] (.node [v0,v1,v2,v124,v4,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v639,v4,v5] (.node [v0,v1,v2,v347,v4,v79] (.node [v0,v1,v2,v640,v4,v5] (.node [v0,v1,v2,v13,v4,v114] (.node [v0,v1,v2,v13,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v641,v4,v5] (.node [v0,v1,v2,v128,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v181,v4,v348] (.node [v0,v1,v2,v642,v4,v348] (.node [v0,v1,v2,v347,v4,v348] .nil .nil) .nil) (.node [v0,v1,v2,v643,v4,v348] (.node [v0,v1,v2,v644,v4,v348] .nil .nil) .nil))) (.node [v0,v1,v2,v645,v4,v5] (.node [v0,v1,v2,v81,v4,v82] (.node [v0,v1,v2,v81,v76,v5] (.node [v0,v1,v2,v646,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v647,v4,v5] (.node [v0,v1,v2,v81,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v43,v4,v44] (.node [v0,v1,v2,v43,v53,v5] (.node [v0,v1,v2,v648,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v43,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v317,v146] (.node [v0,v1,v2,v649,v4,v5] (.node [v0,v1,v2,v650,v4,v5] (.node [v0,v1,v2,v113,v4,v71] (.node [v0,v1,v2,v651,v4,v5] (.node [v0,v1,v2,v652,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v653,v4,v5] (.node [v0,v1,v2,v113,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v654,v4,v5] (.node [v0,v1,v2,v655,v4,v5] (.node [v0,v1,v2,v656,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v657,v4,v5] (.node [v0,v1,v2,v658,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v110,v5] (.node [v0,v1,v2,v659,v4,v5] (.node [v0,v1,v2,v660,v4,v5] (.node [v0,v1,v2,v661,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v111,v5] (.node [v0,v1,v2,v3,v662,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v118,v5] (.node [v0,v1,v2,v3,v20,v5] (.node [v0,v1,v2,v3,v173,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v663,v5] (.node [v0,v1,v2,v3,v664,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v151,v5] (.node [v0,v1,v2,v3,v665,v5] (.node [v0,v1,v2,v3,v150,v319] (.node [v0,v1,v2,v3,v317,v319] (.node [v0,v1,v2,v3,v317,v64] .nil .nil) .nil) (.node [v0,v1,v2,v3,v157,v319] (.node [v0,v1,v2,v3,v153,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v666,v5] (.node [v0,v1,v2,v3,v76,v5] (.node [v0,v1,v2,v3,v76,v82] .nil .nil) .nil) (.node [v0,v1,v2,v3,v667,v5] (.node [v0,v1,v2,v3,v668,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v97,v93] (.node [v0,v1,v2,v3,v669,v5] (.node [v0,v1,v2,v3,v53,v5] (.node [v0,v1,v2,v3,v53,v44] .nil .nil) .nil) (.node [v0,v1,v2,v3,v670,v5] (.node [v0,v1,v2,v3,v671,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v672,v5] (.node [v0,v1,v2,v3,v673,v5] (.node [v0,v1,v2,v3,v97,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v674,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v675,v4,v5] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v676] (.node [v0,v1,v2,v3,v4,v677] (.node [v0,v1,v2,v3,v678,v5] (.node [v0,v1,v2,v3,v679,v5] (.node [v0,v1,v2,v3,v680,v5] (.node [v0,v1,v2,v3,v681,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v682,v5] (.node [v0,v1,v2,v3,v683,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v684] (.node [v0,v1,v2,v3,v685,v5] (.node [v0,v1,v2,v3,v686,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v687] (.node [v0,v1,v2,v3,v4,v688] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v144] (.node [v0,v1,v2,v3,v4,v689] (.node [v0,v1,v2,v3,v4,v690] (.node [v0,v1,v2,v3,v4,v89] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v145] (.node [v0,v1,v2,v3,v4,v691] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v82] (.node [v0,v1,v2,v3,v4,v692] (.node [v0,v1,v2,v3,v4,v693] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v694] (.node [v0,v1,v2,v3,v4,v695] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v696] (.node [v0,v1,v2,v3,v4,v93] (.node [v0,v1,v2,v3,v4,v697] (.node [v0,v1,v2,v3,v4,v44] (.node [v0,v1,v2,v3,v4,v166] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v698] (.node [v0,v1,v2,v3,v4,v699] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v700] (.node [v0,v1,v2,v3,v4,v701] (.node [v0,v1,v2,v3,v4,v702] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v703] (.node [v0,v1,v2,v3,v4,v71] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v704] (.node [v0,v1,v2,v3,v4,v705] (.node [v0,v1,v2,v3,v4,v706] (.node [v0,v1,v2,v3,v4,v707] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v708] (.node [v0,v1,v2,v3,v4,v709] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v710] (.node [v0,v1,v2,v3,v4,v711] (.node [v0,v1,v2,v3,v4,v712] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v713] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v714] (.node [v0,v1,v2,v3,v4,v715] (.node [v0,v1,v2,v3,v4,v716] (.node [v0,v1,v2,v3,v4,v717] (.node [v0,v1,v2,v3,v4,v718] (.node [v0,v1,v2,v3,v4,v719] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v720] (.node [v0,v1,v2,v3,v4,v721] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v722] (.node [v0,v1,v2,v3,v4,v723] (.node [v0,v1,v2,v3,v4,v724] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v725] (.node [v0,v1,v2,v3,v4,v726] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v727] (.node [v0,v1,v2,v3,v4,v728] (.node [v0,v1,v2,v3,v4,v729] (.node [v0,v1,v2,v3,v4,v730] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v731] (.node [v0,v1,v2,v3,v4,v732] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v733] (.node [v0,v1,v2,v3,v4,v734] (.node [v0,v1,v2,v3,v4,v735] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v736] (.node [v0,v1,v2,v3,v4,v69] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v737] (.node [v0,v1,v2,v3,v4,v738] (.node [v0,v1,v2,v3,v4,v739] (.node [v0,v1,v2,v3,v4,v105] (.node [v0,v1,v2,v3,v4,v740] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v741] (.node [v0,v1,v2,v3,v4,v742] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v743] (.node [v0,v1,v2,v3,v4,v744] (.node [v0,v1,v2,v3,v4,v91] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v745] (.node [v0,v1,v2,v3,v4,v746] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v747] (.node [v0,v1,v2,v3,v4,v393] (.node [v0,v1,v2,v3,v4,v100] (.node [v0,v1,v2,v3,v4,v172] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v399] (.node [v0,v1,v2,v3,v4,v748] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v749] (.node [v0,v1,v2,v3,v4,v750] (.node [v0,v1,v2,v3,v4,v751] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v752] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v753,v5] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v754,v5] (.node [v0,v1,v2,v3,v4,v114] (.node [v0,v1,v2,v3,v4,v755] (.node [v0,v1,v2,v3,v4,v756] (.node [v0,v1,v2,v3,v4,v757] (.node [v0,v1,v2,v3,v4,v117] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v758] (.node [v0,v1,v2,v3,v4,v759] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v760] (.node [v0,v1,v2,v3,v4,v51] (.node [v0,v1,v2,v3,v4,v761] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v762] (.node [v0,v1,v2,v3,v4,v763] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v764,v5] (.node [v0,v1,v2,v3,v765,v5] (.node [v0,v1,v2,v3,v766,v5] (.node [v0,v1,v2,v3,v767,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v768,v5] (.node [v0,v1,v2,v3,v769,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v770,v5] (.node [v0,v1,v2,v3,v771,v5] (.node [v0,v1,v2,v3,v772,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v773,v5] (.node [v0,v1,v2,v3,v774,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v161,v348] (.node [v0,v1,v2,v3,v103,v105] (.node [v0,v1,v2,v3,v775,v5] (.node [v0,v1,v2,v3,v776,v5] (.node [v0,v1,v2,v3,v777,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v103,v5] (.node [v0,v1,v2,v3,v778,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v779,v5] (.node [v0,v1,v2,v3,v780,v319] (.node [v0,v1,v2,v3,v781,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v161,v5] (.node [v0,v1,v2,v3,v163,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v71,v319] (.node [v0,v1,v2,v3,v164,v5] (.node [v0,v1,v2,v3,v782,v5] (.node [v0,v1,v2,v3,v783,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v71,v64] (.node [v0,v1,v2,v3,v784,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v5,v239] (.node [v0,v1,v2,v3,v5,v785] (.node [v0,v1,v2,v3,v5,v64] .nil .nil) .nil) (.node [v0,v1,v2,v3,v348,v64] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v4,v5,v550] (.node [v0,v1,v2,v786,v4,v348] (.node [v0,v1,v2,v787,v4,v5] (.node [v0,v1,v2,v788,v4,v5] (.node [v0,v1,v2,v789,v4,v5] (.node [v0,v1,v2,v790,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v791,v4,v5] (.node [v0,v1,v2,v792,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v523,v4,v5] (.node [v0,v1,v2,v793,v4,v5] (.node [v0,v1,v2,v794,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v795,v4,v5] (.node [v0,v1,v2,v525,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v526,v4,v5] (.node [v0,v1,v2,v169,v4,v5] (.node [v0,v1,v2,v524,v4,v5] (.node [v0,v1,v2,v796,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v527,v4,v5] (.node [v0,v1,v2,v169,v161,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v4,v93,v79] (.node [v0,v1,v2,v4,v522,v5] (.node [v0,v1,v2,v4,v146,v79] .nil .nil) .nil) (.node [v0,v1,v2,v4,v5,v79] (.node [v0,v1,v2,v4,v93,v348] .nil .nil) .nil)))) (.node [v0,v1,v797,v3,v4,v5] (.node [v0,v1,v798,v3,v4,v5] (.node [v0,v1,v2,v4,v79,v319] (.node [v0,v1,v2,v4,v448,v79] (.node [v0,v1,v2,v4,v360,v79] .nil .nil) .nil) (.node [v0,v1,v799,v3,v4,v5] (.node [v0,v1,v800,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v801,v3,v5,v138] (.node [v0,v1,v802,v3,v4,v5] (.node [v0,v1,v803,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v804,v3,v4,v5] (.node [v0,v1,v805,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v806,v2,v3,v4,v5] (.node [v0,v1,v3,v807,v4,v5] (.node [v0,v1,v112,v3,v4,v91] (.node [v0,v1,v112,v3,v4,v5] .nil .nil) .nil) (.node [v0,v808,v2,v3,v4,v5] (.node [v0,v1,v3,v4,v5,v809] .nil .nil) .nil)) (.node [v0,v810,v2,v3,v4,v5] (.node [v0,v811,v2,v3,v4,v5] (.node [v0,v812,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v813,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v814,v4,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrl : BinaryTree (List W) := (.node [v0,v2,v3,v4,v5,v815] (.node [v0,v80,v2,v73,v3,v4] (.node [v0,v816,v2,v4,v5,v229] (.node [v0,v817,v2,v3,v4,v5] (.node [v0,v818,v2,v3,v4,v5] (.node [v0,v819,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v820,v2,v3,v4,v5] (.node [v0,v821,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v822,v2,v3,v4,v5] (.node [v0,v160,v80,v2,v3,v4] (.node [v0,v143,v80,v2,v3,v5] .nil .nil) .nil) (.node [v0,v823,v2,v3,v4,v5] (.node [v0,v824,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v2,v825,v3,v4,v5] (.node [v0,v148,v3,v4,v5,v116] (.node [v0,v80,v2,v3,v4,v69] (.node [v0,v80,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v2,v27,v3,v4,v5] (.node [v0,v52,v3,v4,v5,v229] .nil .nil) .nil)) (.node [v0,v2,v3,v151,v5,v116] (.node [v0,v2,v43,v4,v5,v229] (.node [v0,v2,v43,v4,v5,v116] .nil .nil) .nil) (.node [v0,v2,v3,v4,v166,v116] (.node [v0,v2,v3,v4,v826,v5] .nil .nil) .nil)))) (.node [v167,v9,v1,v2,v3,v4] (.node [v827,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v4,v117,v116] (.node [v0,v2,v3,v4,v5,v828] (.node [v0,v2,v3,v4,v5,v116] .nil .nil) .nil) (.node [v829,v1,v2,v3,v4,v5] (.node [v0,v2,v4,v5,v348,v116] .nil .nil) .nil)) (.node [v830,v1,v2,v3,v4,v5] (.node [v831,v1,v2,v3,v4,v5] (.node [v832,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v833,v1,v2,v3,v4,v5] (.node [v834,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v207,v1,v2,v835,v4,v5] (.node [v207,v25,v1,v2,v4,v5] (.node [v836,v1,v2,v3,v4,v5] (.node [v167,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v207,v1,v2,v837,v4,v5] (.node [v207,v1,v2,v3,v20,v5] .nil .nil) .nil)) (.node [v200,v1,v2,v3,v838,v5] (.node [v200,v1,v2,v13,v4,v5] (.node [v200,v22,v1,v2,v3,v5] .nil .nil) .nil) (.node [v200,v1,v2,v3,v839,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := (.node [v72,v66,v2,v3,v4,v5] (.node [v221,v1,v2,v43,v4,v5] (.node [v120,v1,v2,v3,v4] (.node [v50,v1,v2,v24,v236,v5] (.node [v50,v9,v1,v2,v3,v4] (.node [v840,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v177,v120,v1,v2,v3,v4] (.node [v50,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v217,v1,v21,v3,v4,v5] (.node [v120,v1,v2,v3,v4,v448] (.node [v120,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v217,v1,v841,v3,v4,v5] (.node [v217,v1,v2,v3,v76,v5] .nil .nil) .nil))) (.node [v101,v1,v98,v3,v4,v5] (.node [v221,v2,v3,v4,v5,v116] (.node [v221,v2,v27,v3,v4,v5] (.node [v221,v842,v2,v3,v4,v5] .nil .nil) .nil) (.node [v101,v9,v1,v2,v3,v4] (.node [v101,v132,v2,v4,v5,v229] .nil .nil) .nil)) (.node [v101,v1,v2,v3,v4,v5] (.node [v101,v1,v2,v3,v4,v93] (.node [v101,v1,v2,v3,v97,v5] .nil .nil) .nil) (.node [v72,v9,v1,v2,v3,v4] .nil .nil)))) (.node [v25,v1,v2,v3,v4,v5] (.node [v843,v1,v2,v3,v4,v5] (.node [v72,v1,v2,v3,v4,v71] (.node [v72,v1,v2,v113,v4,v5] (.node [v72,v1,v136,v3,v5,v138] .nil .nil) .nil) (.node [v844,v1,v2,v3,v4,v5] (.node [v72,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v22,v1,v2,v3,v4,v5] (.node [v845,v1,v2,v3,v4,v5] (.node [v846,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v22,v1,v2,v3,v5] (.node [v22,v1,v2,v3,v212,v5] .nil .nil) .nil))) (.node [v1,v21,v3,v4,v5,v218] (.node [v9,v1,v2,v3,v4,v170] (.node [v25,v1,v2,v4,v5] (.node [v25,v1,v2,v224,v4,v5] .nil .nil) .nil) (.node [v1,v21,v3,v4,v5] (.node [v1,v21,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v2,v27,v3,v4,v5] (.node [v1,v2,v3,v4,v5,v170] (.node [v1,v2,v27,v3,v4,v5] .nil .nil) .nil) (.node [v2,v27,v3,v4,v5,v213] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v847,v1,v2,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v848,v2,v3,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v849] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v518,v4,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v445,v1,v2,v3,v4,v850] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v182,v0,v1,v2,v3,v4,v5] (.node [v851,v0,v1,v2,v3,v4,v5] (.node [v852,v0,v1,v2,v3,v4,v5] (.node [v853,v0,v1,v2,v3,v4,v5] (.node [v853,v0,v9,v1,v2,v3,v4] (.node [v853,v12,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v854,v0,v1,v2,v3,v4,v5] (.node [v855,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v856,v0,v1,v2,v3,v4,v5] (.node [v857,v0,v1,v2,v3,v4,v5] (.node [v858,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v859,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v860,v0,v1,v2,v3,v4,v5] (.node [v861,v0,v1,v2,v3,v4,v5] (.node [v862,v0,v1,v2,v3,v4,v5] (.node [v863,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v864,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v865,v0,v1,v2,v3,v4,v5] (.node [v866,v0,v1,v2,v3,v4,v5] (.node [v867,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v182,v12,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v185,v0,v1,v2,v3,v4,v5] (.node [v868,v0,v1,v2,v3,v4,v5] (.node [v869,v0,v1,v2,v3,v4,v5] (.node [v870,v0,v1,v2,v3,v4,v5] (.node [v871,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v872,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v180,v0,v1,v2,v3,v4,v5] (.node [v180,v12,v0,v1,v2,v3,v4] (.node [v873,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v185,v12,v0,v1,v2,v3,v4] .nil .nil))) (.node [v874,v0,v1,v2,v3,v4,v5] (.node [v875,v0,v1,v2,v3,v4,v5] (.node [v183,v0,v1,v2,v3,v4,v5] (.node [v183,v12,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v876,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v186,v0,v1,v2,v3,v4,v5] (.node [v877,v0,v1,v2,v3,v4,v5] (.node [v178,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v878,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v174,v12,v0,v1,v2,v3,v4] (.node [v176,v0,v1,v2,v3,v4,v448] (.node [v176,v445,v1,v2,v3,v4,v5] (.node [v176,v12,v0,v1,v2,v3,v4] (.node [v879,v0,v1,v2,v3,v4,v5] (.node [v880,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v176,v259,v0,v1,v2,v3,v4] .nil .nil)) (.node [v176,v0,v1,v367,v2,v3,v4] (.node [v176,v0,v9,v1,v2,v3,v4] (.node [v176,v0,v177,v1,v2,v3,v4] .nil .nil) .nil) (.node [v176,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v881,v0,v1,v2,v3,v4,v5] (.node [v882,v0,v1,v2,v3,v4,v5] (.node [v176,v177,v1,v2,v3,v4,v5] (.node [v176,v177,v1,v2,v3,v4] .nil .nil) .nil) (.node [v883,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v191,v12,v0,v1,v2,v3,v4] (.node [v189,v0,v1,v2,v3,v4,v5] (.node [v189,v12,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v191,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v12,v201,v0,v1,v2,v3,v4] (.node [v12,v259,v0,v1,v2,v3,v4] (.node [v195,v0,v1,v2,v3,v4,v5] (.node [v195,v12,v0,v1,v2,v3,v4] (.node [v174,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v12,v12,v0,v1,v2,v3,v4] .nil .nil)) (.node [v12,v199,v0,v1,v2,v3,v4] (.node [v12,v271,v0,v1,v2,v3,v4] (.node [v12,v257,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v203,v0,v1,v2,v3,v4] .nil .nil))) (.node [v12,v202,v0,v1,v2,v3,v4] (.node [v12,v206,v0,v1,v2,v3,v4] (.node [v12,v33,v0,v1,v2,v3,v4] (.node [v12,v272,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v210,v0,v1,v2,v3,v4] .nil .nil)) (.node [v12,v214,v0,v1,v2,v3,v4] (.node [v12,v208,v0,v1,v2,v3,v4] (.node [v12,v269,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v42,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v884,v0,v1,v2,v3,v4,v5] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v12,v0,v221,v1,v2,v3,v4] (.node [v12,v209,v0,v1,v2,v3,v4] (.node [v12,v204,v0,v1,v2,v3,v4] (.node [v12,v58,v0,v1,v2,v3,v4] (.node [v12,v216,v0,v1,v2,v3,v4] (.node [v12,v280,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v74,v0,v1,v2,v3,v4] (.node [v12,v215,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v12,v219,v0,v2,v3,v4,v5] (.node [v12,v219,v0,v2,v3,v4] (.node [v12,v219,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v220,v0,v1,v2,v3,v4] .nil .nil))) (.node [v12,v0,v184,v1,v2,v3,v4] (.node [v12,v445,v0,v1,v2,v3,v4] (.node [v12,v6,v0,v1,v2,v3,v4] (.node [v12,v19,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v190,v0,v1,v2,v3,v4] .nil .nil)) (.node [v12,v0,v177,v1,v2,v3,v4] (.node [v12,v0,v200,v1,v2,v3,v4] (.node [v12,v0,v207,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v0,v217,v1,v2,v3,v4] .nil .nil)))) (.node [v12,v0,v1,v367,v2,v3,v4] (.node [v12,v0,v9,v2,v3,v4] (.node [v12,v0,v84,v1,v2,v3,v4] (.node [v12,v0,v132,v1,v2,v3,v4] (.node [v12,v0,v78,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v0,v9,v1,v2,v3,v4] .nil .nil)) (.node [v12,v0,v1,v237,v2,v3,v4] (.node [v12,v0,v1,v1,v2,v3,v4] (.node [v12,v0,v9,v2,v3,v4,v5] .nil .nil) .nil) (.node [v12,v0,v1,v136,v2,v3,v4] .nil .nil))) (.node [v12,v0,v1,v2,v347,v3,v4] (.node [v12,v0,v1,v2,v226,v3,v4] (.node [v12,v0,v1,v2,v192,v3,v4] (.node [v12,v0,v1,v156,v2,v3,v4] .nil .nil) .nil) (.node [v12,v0,v1,v2,v24,v3,v4] .nil .nil)) (.node [v12,v0,v1,v2,v3,v224,v4] (.node [v12,v0,v1,v2,v3,v175,v4] (.node [v12,v0,v1,v2,v181,v3,v4] .nil .nil) .nil) (.node [v12,v0,v1,v2,v3,v238,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v259,v269,v0,v1,v2,v3,v4] (.node [v12,v0,v1,v2,v3,v4,v374] (.node [v12,v0,v1,v2,v3,v4,v228] (.node [v12,v0,v1,v2,v3,v4,v196] (.node [v12,v0,v1,v2,v3,v4] (.node [v12,v0,v1,v2,v3,v150,v4] .nil .nil) .nil) (.node [v12,v0,v1,v2,v3,v4,v212] .nil .nil)) (.node [v12,v0,v1,v2,v3,v4,v448] (.node [v12,v0,v1,v2,v3,v4,v5] (.node [v12,v0,v1,v2,v3,v4,v236] .nil .nil) .nil) (.node [v12,v0,v1,v2,v3,v4,v409] .nil .nil))) (.node [v12,v0,v1,v2,v3,v4,v229] (.node [v12,v0,v1,v2,v3,v4,v218] (.node [v12,v0,v1,v2,v3,v4,v319] (.node [v12,v0,v1,v2,v3,v4,v348] .nil .nil) .nil) (.node [v12,v0,v1,v2,v3,v4,v213] .nil .nil)) (.node [v885,v0,v1,v2,v3,v4,v5] (.node [v886,v0,v1,v2,v3,v4,v5] (.node [v12,v0,v1,v2,v3,v4,v138] .nil .nil) .nil) (.node [v259,v271,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v259,v0,v1,v2,v3,v4,v348] (.node [v259,v0,v9,v1,v2,v3,v4] (.node [v259,v280,v0,v1,v3,v4,v5] (.node [v259,v280,v0,v1,v3,v4] (.node [v259,v280,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v259,v445,v0,v1,v2,v3,v4] .nil .nil)) (.node [v259,v0,v1,v2,v3,v4,v5] (.node [v259,v0,v1,v2,v3,v317,v4] (.node [v259,v0,v1,v367,v3,v4,v5] .nil .nil) .nil) (.node [v259,v0,v1,v2,v3,v4,v374] .nil .nil))) (.node [v257,v206,v0,v1,v2,v4,v5] (.node [v26,v0,v1,v2,v3,v4,v5] (.node [v26,v0,v1,v2,v3,v4] (.node [v26,v0,v1,v2,v226,v3,v4] .nil .nil) .nil) (.node [v887,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v257,v269,v0,v1,v2,v4,v5] (.node [v257,v269,v0,v1,v2,v4] (.node [v257,v269,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v257,v209,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v12,v0,v1,v2,v3,v317,v4] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v12,v211,v0,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v888,v0,v1,v2,v3,v4,v5] (.node [v271,v6,v0,v1,v2,v3,v5] (.node [v271,v199,v0,v1,v2,v3,v5] (.node [v257,v0,v1,v2,v3,v4,v5] (.node [v257,v0,v1,v2,v347,v4,v5] (.node [v257,v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v257,v0,v1,v2,v4,v5,v229] (.node [v257,v0,v1,v2,v3,v4,v348] .nil .nil) .nil)) (.node [v271,v272,v0,v1,v2,v3,v5] (.node [v271,v272,v0,v1,v2,v3,v4] (.node [v271,v272,v0,v1,v2,v3] .nil .nil) .nil) (.node [v271,v58,v0,v1,v2,v3,v5] .nil .nil))) (.node [v271,v0,v1,v2,v3,v4,v319] (.node [v271,v0,v1,v2,v3,v317,v5] (.node [v271,v0,v1,v367,v2,v3,v4] (.node [v271,v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v271,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v10,v0,v1,v2,v3,v4,v228] (.node [v10,v0,v1,v2,v3,v4] (.node [v271,v0,v1,v2,v3,v5,v138] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v32,v0,v1,v2,v3,v4] (.node [v31,v0,v1,v2,v3,v4,v5] (.node [v889,v0,v1,v2,v3,v4,v5] (.node [v890,v0,v1,v2,v3,v4,v5] (.node [v891,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v31,v0,v1,v2,v3,v4] .nil .nil)) (.node [v30,v0,v1,v2,v3,v4,v5] (.node [v30,v0,v1,v2,v3,v4] (.node [v31,v0,v1,v2,v3,v4,v218] .nil .nil) .nil) (.node [v30,v0,v1,v2,v3,v4,v213] .nil .nil))) (.node [v29,v0,v1,v2,v3,v4,v138] (.node [v29,v0,v1,v2,v3,v4] (.node [v32,v0,v1,v2,v3,v4,v229] (.node [v32,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v29,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v892,v0,v1,v2,v3,v4,v5] (.node [v893,v0,v1,v2,v3,v4,v5] (.node [v282,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v894,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v199,v0,v1,v2,v24,v3,v5] (.node [v895,v0,v1,v2,v3,v4,v5] (.node [v896,v0,v1,v2,v3,v4,v5] (.node [v897,v0,v1,v2,v3,v4,v5] (.node [v898,v0,v1,v2,v3,v4,v5] (.node [v899,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v290,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v900,v0,v1,v2,v3,v4,v5] (.node [v901,v0,v1,v2,v3,v4,v5] (.node [v289,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v902,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v199,v6,v1,v2,v3,v4,v5] (.node [v199,v201,v0,v1,v2,v3,v5] (.node [v199,v203,v0,v1,v2,v3,v5] (.node [v903,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v199,v33,v0,v1,v2,v3,v5] .nil .nil)) (.node [v199,v0,v9,v1,v2,v3,v4] (.node [v199,v0,v84,v1,v2,v3,v5] (.node [v199,v0,v200,v1,v2,v3,v5] .nil .nil) .nil) (.node [v199,v0,v1,v136,v2,v3,v5] .nil .nil)))) (.node [v904,v0,v1,v2,v3,v4,v5] (.node [v199,v200,v1,v2,v3,v5] (.node [v199,v0,v1,v2,v3,v5,v319] (.node [v199,v0,v1,v2,v3,v212,v5] (.node [v199,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v199,v200,v1,v2,v3,v4,v5] .nil .nil)) (.node [v294,v0,v9,v1,v2,v3,v4] (.node [v905,v0,v1,v2,v3,v4,v5] (.node [v906,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v294,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v203,v204,v0,v2,v3,v5] (.node [v203,v204,v0,v1,v2,v3,v5] (.node [v203,v58,v0,v1,v2,v3,v5] (.node [v203,v201,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v203,v204,v0,v2,v3,v4,v5] .nil .nil)) (.node [v203,v0,v9,v1,v2,v3,v4] (.node [v203,v0,v84,v2,v3,v4,v5] (.node [v203,v6,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v203,v0,v1,v2,v24,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v907,v0,v1,v2,v3,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v272,v269,v0,v1,v2,v3,v4] (.node [v201,v0,v84,v1,v2,v3,v5] (.node [v908,v0,v1,v2,v3,v4,v5] (.node [v302,v0,v1,v2,v3,v4,v5] (.node [v203,v0,v1,v2,v3,v5,v138] (.node [v203,v0,v1,v2,v3,v228,v5] .nil .nil) .nil) (.node [v909,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v201,v202,v0,v1,v2,v5] (.node [v201,v202,v0,v1,v2,v4,v5] (.node [v201,v202,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v201,v6,v0,v1,v2,v3,v5] .nil .nil))) (.node [v910,v0,v1,v2,v3,v4,v5] (.node [v201,v0,v1,v2,v3,v4,v5] (.node [v201,v0,v1,v2,v24,v4,v5] (.node [v201,v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v201,v0,v1,v2,v3,v236,v5] .nil .nil)) (.node [v35,v0,v1,v2,v3,v5] (.node [v35,v0,v1,v2,v3,v4,v5] (.node [v35,v0,v1,v2,v3,v224,v5] .nil .nil) .nil) (.node [v911,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v33,v58,v0,v1,v3,v5] (.node [v272,v0,v1,v2,v3,v5,v319] (.node [v272,v0,v1,v2,v3,v4,v5] (.node [v272,v0,v1,v2,v3,v317,v4] (.node [v272,v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v272,v0,v1,v2,v3,v4,v348] .nil .nil)) (.node [v33,v58,v0,v1,v2,v3,v5] (.node [v33,v214,v0,v1,v3,v4,v5] (.node [v912,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v33,v58,v0,v1,v3,v4,v5] .nil .nil))) (.node [v33,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v9,v1,v2,v3,v4] (.node [v33,v0,v78,v1,v3,v4,v5] (.node [v33,v6,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v33,v0,v1,v136,v3,v4,v5] .nil .nil)) (.node [v913,v0,v1,v2,v3,v4,v5] (.node [v914,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v3,v5,v138] .nil .nil) .nil) (.node [v915,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v916,v0,v1,v2,v3,v4,v5] (.node [v917,v0,v1,v2,v3,v4,v5] (.node [v39,v0,v1,v2,v3,v5,v213] (.node [v39,v0,v1,v2,v3,v4,v5] (.node [v28,v0,v1,v2,v3,v5,v218] (.node [v28,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v39,v0,v1,v2,v3,v5] .nil .nil)) (.node [v38,v0,v1,v2,v3,v5,v229] (.node [v38,v0,v1,v2,v3,v5] (.node [v38,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v918,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v919,v0,v1,v2,v3,v4,v5] (.node [v920,v0,v1,v2,v3,v4,v5] (.node [v921,v0,v1,v2,v3,v4,v5] (.node [v922,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v923,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v924,v0,v1,v2,v3,v4,v5] (.node [v925,v0,v1,v2,v3,v4,v5] (.node [v318,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v320,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v206,v0,v132,v1,v2,v4,v5] (.node [v206,v210,v0,v1,v2,v4,v5] (.node [v926,v0,v1,v2,v3,v4,v5] (.node [v927,v0,v1,v2,v3,v4,v5] (.node [v928,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v929,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v206,v19,v1,v2,v3,v4,v5] (.node [v206,v208,v0,v1,v2,v4,v5] (.node [v206,v202,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v206,v0,v207,v1,v2,v4,v5] .nil .nil))) (.node [v206,v0,v1,v2,v224,v4,v5] (.node [v206,v0,v1,v2,v24,v4,v5] (.node [v206,v0,v1,v237,v2,v4,v5] (.node [v206,v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v206,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v206,v207,v1,v2,v4,v5] (.node [v206,v207,v1,v2,v3,v4,v5] (.node [v206,v0,v1,v2,v4,v5,v348] .nil .nil) .nil) (.node [v930,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v28,v0,v1,v2,v3,v4,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v203,v0,v1,v2,v3,v4,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v257,v19,v0,v1,v2,v4,v5] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v202,v0,v1,v2,v24,v3,v5] (.node [v210,v0,v1,v2,v24,v4,v5] (.node [v210,v211,v0,v1,v3,v4,v5] (.node [v931,v0,v1,v2,v3,v4,v5] (.node [v932,v0,v1,v2,v3,v4,v5] (.node [v933,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v210,v211,v0,v1,v2,v4,v5] (.node [v210,v202,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v210,v0,v9,v1,v2,v3,v4] (.node [v210,v19,v0,v1,v2,v4,v5] (.node [v210,v211,v0,v1,v4,v5] .nil .nil) .nil) (.node [v210,v0,v1,v237,v3,v4,v5] .nil .nil))) (.node [v934,v0,v1,v2,v3,v4,v5] (.node [v935,v0,v1,v2,v3,v4,v5] (.node [v210,v0,v1,v2,v238,v4,v5] (.node [v210,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v936,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v202,v0,v9,v1,v2,v3,v4] (.node [v202,v19,v0,v1,v2,v4,v5] (.node [v937,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v202,v0,v1,v237,v2,v4,v5] .nil .nil)))) (.node [v269,v0,v9,v1,v2,v3,v4] (.node [v41,v0,v1,v2,v4,v212,v5] (.node [v938,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v1,v2,v4,v236,v5] (.node [v202,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v324,v0,v1,v2,v3,v4,v5] (.node [v324,v0,v9,v1,v2,v3,v4] (.node [v41,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v269,v0,v177,v1,v2,v3,v4] .nil .nil))) (.node [v269,v0,v1,v2,v3,v4,v319] (.node [v269,v0,v1,v2,v3,v4,v5] (.node [v269,v0,v1,v2,v347,v3,v4] (.node [v269,v0,v1,v367,v2,v3,v4] .nil .nil) .nil) (.node [v269,v0,v1,v2,v3,v4,v448] .nil .nil)) (.node [v208,v209,v0,v1,v2,v4,v5] (.node [v208,v215,v0,v2,v3,v4,v5] (.node [v269,v0,v1,v2,v4,v5,v348] .nil .nil) .nil) (.node [v208,v209,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v46,v0,v1,v2,v4,v5,v138] (.node [v939,v0,v1,v2,v3,v4,v5] (.node [v208,v0,v9,v1,v2,v3,v4] (.node [v208,v0,v78,v2,v3,v4,v5] (.node [v208,v0,v221,v2,v3,v4,v5] (.node [v208,v19,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v208,v0,v132,v2,v3,v4,v5] .nil .nil)) (.node [v208,v0,v2,v3,v4,v5,v213] (.node [v208,v0,v1,v2,v4,v5,v229] (.node [v208,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v940,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v47,v0,v1,v2,v4,v5] (.node [v67,v0,v1,v2,v4,v5,v218] (.node [v67,v0,v1,v2,v4,v5] (.node [v67,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v46,v0,v1,v2,v3,v4,v5] (.node [v941,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v4,v5,v213] .nil .nil) .nil) (.node [v46,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v942,v0,v1,v2,v3,v4,v5] (.node [v943,v0,v1,v2,v3,v4,v5] (.node [v944,v0,v1,v2,v3,v4,v5] (.node [v945,v0,v1,v2,v3,v4,v5] (.node [v946,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v344,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v49,v0,v1,v2,v3,v4,v5] (.node [v49,v0,v1,v2,v3,v4] (.node [v49,v0,v1,v2,v24,v3,v4] .nil .nil) .nil) (.node [v947,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v353,v0,v9,v1,v2,v3,v4] (.node [v948,v0,v1,v2,v3,v4,v5] (.node [v352,v0,v1,v2,v3,v4,v5] (.node [v949,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v950,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v951,v0,v1,v2,v3,v4,v5] (.node [v952,v0,v1,v2,v3,v4,v5] (.node [v353,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v214,v211,v0,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v208,v209,v0,v2,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v42,v0,v9,v1,v2,v3,v4] (.node [v357,v0,v1,v2,v3,v4,v5] (.node [v214,v0,v9,v1,v2,v3,v4] (.node [v214,v215,v0,v3,v4,v5] (.node [v214,v215,v0,v2,v3,v4,v5] (.node [v214,v215,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v214,v0,v78,v2,v3,v4,v5] (.node [v214,v74,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v214,v0,v1,v226,v3,v4,v5] (.node [v214,v0,v1,v2,v3,v4,v5] (.node [v214,v0,v1,v237,v3,v4,v5] .nil .nil) .nil) (.node [v214,v0,v1,v3,v4,v5,v138] .nil .nil))) (.node [v42,v215,v0,v2,v3,v4,v5] (.node [v359,v0,v9,v1,v2,v3,v4] (.node [v953,v0,v1,v2,v3,v4,v5] (.node [v355,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v359,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v42,v0,v221,v2,v3,v4,v5] (.node [v42,v19,v1,v2,v3,v4,v5] (.node [v42,v220,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v42,v0,v78,v2,v3,v4,v5] .nil .nil)))) (.node [v954,v0,v1,v2,v3,v4,v5] (.node [v42,v2,v3,v4,v5,v213] (.node [v42,v207,v1,v2,v3,v4,v5] (.node [v42,v0,v2,v3,v4,v5,v213] (.node [v42,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v42,v1,v2,v3,v4,v5,v213] .nil .nil)) (.node [v955,v0,v1,v2,v3,v4,v5] (.node [v956,v0,v1,v2,v3,v4,v5] (.node [v957,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v363,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v958,v0,v1,v2,v3,v4,v5] (.node [v959,v0,v1,v2,v3,v4,v5] (.node [v960,v0,v1,v2,v3,v4,v5] (.node [v961,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v962,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v211,v0,v70,v2,v3,v4,v5] (.node [v211,v0,v78,v1,v3,v4,v5] (.node [v963,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v211,v0,v9,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v216,v0,v1,v2,v3,v4,v5] (.node [v280,v0,v9,v1,v2,v3,v4] (.node [v211,v0,v80,v2,v3,v4,v5] (.node [v211,v0,v1,v2,v3,v4,v69] (.node [v211,v0,v1,v2,v3,v4,v5] (.node [v211,v0,v1,v2,v73,v3,v4] .nil .nil) .nil) (.node [v211,v0,v1,v3,v238,v4,v5] .nil .nil)) (.node [v964,v0,v1,v2,v3,v4,v5] (.node [v965,v0,v1,v2,v3,v4,v5] (.node [v335,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v966,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v967,v0,v1,v2,v3,v4,v5] (.node [v280,v0,v1,v3,v4,v5,v374] (.node [v280,v0,v1,v2,v3,v4,v5] (.node [v280,v0,v1,v367,v2,v3,v4] .nil .nil) .nil) (.node [v968,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v216,v0,v78,v1,v3,v4,v5] (.node [v216,v0,v217,v1,v3,v4,v5] (.node [v216,v74,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v216,v0,v9,v1,v2,v3,v4] .nil .nil)))) (.node [v969,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v9,v1,v2,v3,v4] (.node [v216,v217,v1,v3,v4,v5] (.node [v216,v217,v1,v2,v3,v4,v5] (.node [v216,v0,v1,v3,v4,v5,v218] .nil .nil) .nil) (.node [v58,v0,v84,v1,v2,v3,v5] .nil .nil)) (.node [v58,v0,v1,v2,v3,v5,v319] (.node [v58,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v1,v136,v2,v3,v5] .nil .nil) .nil) (.node [v58,v0,v1,v3,v4,v5,v138] .nil .nil))) (.node [v60,v0,v1,v3,v4,v5] (.node [v57,v0,v1,v3,v4,v5,v229] (.node [v57,v0,v1,v3,v4,v5] (.node [v57,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v60,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v261,v0,v1,v2,v3,v4,v5] (.node [v970,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v1,v3,v4,v5,v213] .nil .nil) .nil) (.node [v971,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v211,v0,v1,v237,v2,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v214,v216,v0,v1,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v215,v0,v84,v2,v3,v4,v5] (.node [v972,v0,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v2,v3,v5] (.node [v973,v0,v1,v2,v3,v4,v5] (.node [v974,v0,v1,v2,v3,v4,v5] (.node [v975,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v62,v0,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v367,v2,v3,v5] .nil .nil) .nil)) (.node [v976,v0,v1,v2,v3,v4,v5] (.node [v977,v0,v1,v2,v3,v4,v5] (.node [v978,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v979,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v980,v0,v1,v2,v3,v4,v5] (.node [v981,v0,v1,v2,v3,v4,v5] (.node [v375,v0,v1,v2,v3,v4,v5] (.node [v982,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v983,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v215,v220,v0,v2,v3,v4,v5] (.node [v215,v219,v0,v2,v3,v4,v5] (.node [v215,v204,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v215,v0,v78,v1,v3,v4,v5] .nil .nil)))) (.node [v215,v0,v2,v3,v4,v5,v229] (.node [v215,v0,v1,v92,v2,v3,v4] (.node [v215,v0,v9,v2,v3,v4,v5] (.node [v215,v0,v9,v2,v3,v4] (.node [v215,v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v215,v0,v1,v88,v2,v3,v5] .nil .nil)) (.node [v215,v0,v1,v2,v3,v103,v5] (.node [v215,v0,v1,v2,v3,v4,v105] (.node [v215,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v215,v0,v2,v226,v3,v4,v5] .nil .nil))) (.node [v984,v0,v1,v2,v3,v4,v5] (.node [v985,v0,v1,v2,v3,v4,v5] (.node [v77,v0,v1,v2,v3,v4,v5] (.node [v77,v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v59,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v74,v0,v217,v1,v3,v4,v5] (.node [v74,v6,v1,v2,v3,v4,v5] (.node [v986,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v74,v0,v78,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v204,v0,v84,v1,v2,v3,v5] (.node [v987,v0,v1,v2,v3,v4,v5] (.node [v74,v1,v3,v4,v5,v218] (.node [v74,v200,v1,v2,v3,v4,v5] (.node [v74,v0,v1,v3,v4,v5,v218] (.node [v74,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v74,v1,v2,v3,v4,v5,v218] .nil .nil)) (.node [v988,v0,v1,v2,v3,v4,v5] (.node [v989,v0,v1,v2,v3,v4,v5] (.node [v990,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v991,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v992,v0,v1,v2,v3,v4,v5] (.node [v993,v0,v1,v2,v3,v4,v5] (.node [v994,v0,v1,v2,v3,v4,v5] (.node [v995,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v996,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v204,v0,v78,v2,v3,v4,v5] (.node [v204,v219,v0,v2,v3,v4,v5] (.node [v997,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v204,v0,v86,v1,v3,v4,v5] .nil .nil)))) (.node [v295,v0,v1,v2,v3,v4,v5] (.node [v204,v0,v1,v2,v3,v4,v5] (.node [v204,v0,v9,v2,v3,v4,v5] (.node [v204,v0,v9,v2,v3,v4] (.node [v204,v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v204,v0,v1,v90,v2,v3,v4] .nil .nil)) (.node [v204,v0,v2,v3,v4,v228,v5] (.node [v204,v0,v1,v112,v3,v4,v5] (.node [v204,v0,v1,v2,v3,v4,v91] .nil .nil) .nil) (.node [v295,v0,v9,v1,v2,v3,v4] .nil .nil))) (.node [v219,v0,v9,v1,v2,v3,v4] (.node [v219,v0,v78,v2,v3,v4,v5] (.node [v998,v0,v1,v2,v3,v4,v5] (.node [v999,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v219,v0,v84,v2,v3,v4,v5] .nil .nil)) (.node [v61,v0,v1,v2,v3,v4,v5] (.node [v219,v0,v2,v3,v4,v5,v409] (.node [v219,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v61,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v74,v0,v9,v1,v2,v3,v4] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v209,v0,v2,v3,v4,v5,v229] (.node [v220,v0,v1,v2,v3,v4,v172] (.node [v220,v0,v221,v2,v3,v4,v5] (.node [v40,v0,v2,v3,v4,v5,v319] (.node [v40,v0,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1000,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v220,v0,v168,v1,v2,v3,v4] (.node [v220,v0,v9,v1,v2,v3,v4] (.node [v220,v0,v78,v2,v3,v4,v5] .nil .nil) .nil) (.node [v220,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v209,v0,v9,v1,v2,v3,v4] (.node [v220,v221,v2,v3,v4,v5] (.node [v220,v221,v1,v2,v3,v4,v5] (.node [v220,v0,v2,v3,v4,v5,v213] .nil .nil) .nil) (.node [v209,v0,v132,v1,v2,v4,v5] .nil .nil)) (.node [v209,v0,v1,v2,v3,v4,v100] (.node [v209,v0,v1,v2,v3,v4,v5] (.node [v209,v0,v94,v1,v2,v3,v4] .nil .nil) .nil) (.node [v209,v0,v1,v2,v4,v5,v348] .nil .nil)))) (.node [v402,v0,v1,v2,v3,v4,v5] (.node [v68,v0,v1,v2,v3,v4,v5] (.node [v65,v0,v2,v3,v4,v5,v138] (.node [v65,v0,v2,v3,v4,v5] (.node [v65,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v394,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v398,v0,v1,v2,v3,v4,v5] (.node [v68,v0,v2,v3,v4,v5,v218] (.node [v68,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v397,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v85,v0,v9,v1,v2,v3,v4] (.node [v405,v0,v9,v1,v2,v3,v4] (.node [v222,v0,v1,v2,v3,v4,v5] (.node [v223,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v405,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v85,v0,v1,v2,v3,v4,v5] (.node [v85,v0,v9,v1,v2,v4,v5] (.node [v85,v0,v9,v1,v2,v4] .nil .nil) .nil) (.node [v85,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v19,v0,v1,v2,v3,v4,v117] (.node [v1001,v0,v1,v2,v3,v4,v5] (.node [v1002,v0,v1,v2,v3,v4,v5] (.node [v1003,v0,v1,v2,v3,v4,v5] (.node [v1004,v0,v1,v2,v3,v4,v5] (.node [v1005,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1006,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1007,v0,v1,v2,v3,v4,v5] (.node [v416,v0,v1,v2,v3,v4,v5] (.node [v1008,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v337,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v19,v0,v132,v1,v2,v4,v5] (.node [v19,v0,v108,v1,v2,v3,v4] (.node [v19,v0,v207,v1,v2,v4,v5] (.node [v19,v6,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v19,v0,v107,v2,v3,v4,v5] .nil .nil)) (.node [v19,v0,v1,v2,v24,v4,v5] (.node [v19,v0,v1,v237,v2,v4,v5] (.node [v19,v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v19,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1009,v0,v1,v2,v3,v4,v5] (.node [v19,v221,v1,v2,v3,v4,v5] (.node [v19,v0,v2,v3,v4,v5,v116] (.node [v19,v0,v1,v2,v4,v5,v348] (.node [v19,v0,v1,v2,v224,v4,v5] .nil .nil) .nil) (.node [v19,v200,v1,v2,v3,v4,v5] .nil .nil)) (.node [v420,v0,v1,v2,v3,v4,v5] (.node [v19,v1,v2,v224,v4,v5] (.node [v19,v1,v2,v3,v224,v4,v5] .nil .nil) .nil) (.node [v338,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1010,v0,v1,v2,v3,v4,v5] (.node [v119,v0,v1,v2,v3,v4,v5] (.node [v119,v0,v177,v1,v2,v4,v5] (.node [v424,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v119,v0,v1,v2,v4,v5] .nil .nil)) (.node [v1011,v0,v1,v2,v3,v4,v5] (.node [v34,v0,v1,v2,v3,v4,v5] (.node [v1012,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1013,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v1014,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v61,v0,v2,v3,v4,v5,v374] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v1015,v0,v1,v2,v3,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v1016,v0,v1,v2,v3,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v127,v0,v1,v2,v3,v5] (.node [v6,v207,v1,v2,v3,v4,v5] (.node [v6,v0,v1,v136,v2,v3,v5] (.node [v6,v0,v200,v1,v2,v3,v5] (.node [v1017,v0,v1,v2,v3,v4,v5] (.node [v1018,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v6,v0,v9,v1,v2,v3,v4] (.node [v6,v0,v84,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v6,v0,v1,v2,v3,v212,v5] (.node [v6,v0,v1,v2,v3,v4,v5] (.node [v6,v0,v1,v2,v24,v3,v5] .nil .nil) .nil) (.node [v6,v0,v1,v2,v3,v5,v319] .nil .nil))) (.node [v1019,v0,v1,v2,v3,v4,v5] (.node [v6,v1,v2,v3,v212,v5] (.node [v6,v1,v2,v3,v4,v212,v5] (.node [v6,v217,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1020,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v127,v0,v177,v1,v2,v3,v5] (.node [v1021,v0,v1,v2,v3,v4,v5] (.node [v1022,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v127,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v445,v0,v1,v2,v3,v4,v5] (.node [v23,v1,v2,v3,v4,v236,v5] (.node [v1023,v0,v1,v2,v3,v4,v5] (.node [v1024,v0,v1,v2,v3,v4,v5] (.node [v1025,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v23,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v445,v0,v9,v1,v2,v3,v4] (.node [v445,v0,v177,v1,v2,v3,v4] (.node [v23,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v445,v0,v1,v367,v2,v3,v4] .nil .nil))) (.node [v1026,v0,v1,v2,v3,v4,v5] (.node [v445,v1,v2,v3,v4,v448] (.node [v445,v1,v2,v3,v4,v5,v448] (.node [v445,v0,v1,v2,v3,v4,v448] .nil .nil) .nil) (.node [v1027,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1028,v0,v1,v2,v3,v4,v5] (.node [v1029,v0,v1,v2,v3,v4,v5] (.node [v1030,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1031,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v0,v434,v1,v2,v3,v4,v5] (.node [v0,v0,v1,v2,v3,v4,v5] (.node [v95,v1,v2,v3,v4,v5] (.node [v1032,v0,v1,v2,v3,v4,v5] (.node [v449,v0,v1,v2,v3,v4,v5] (.node [v190,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v95,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v63,v1,v2,v3,v4,v5] (.node [v63,v0,v1,v2,v3,v4,v5] (.node [v95,v1,v2,v3,v4,v5,v229] .nil .nil) .nil) (.node [v63,v1,v2,v3,v4,v5,v138] .nil .nil))) (.node [v0,v365,v1,v2,v3,v4,v5] (.node [v0,v1033,v1,v2,v3,v4,v5] (.node [v0,v1034,v1,v2,v3,v4,v5] (.node [v0,v390,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1035,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1036,v1,v2,v3,v4,v5] (.node [v0,v1037,v1,v2,v3,v4,v5] (.node [v0,v1038,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v415,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1039,v1,v2,v3,v4,v5] (.node [v0,v1040,v1,v2,v3,v4,v5] (.node [v0,v293,v1,v2,v3,v4,v5] (.node [v0,v184,v1,v2,v3,v4,v5] (.node [v0,v187,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1041,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1042,v1,v2,v3,v4,v5] (.node [v0,v291,v1,v2,v3,v4,v5] (.node [v0,v292,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v323,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1043,v1,v2,v3,v4,v5] (.node [v0,v321,v1,v2,v3,v4,v5] (.node [v0,v322,v1,v2,v3,v4,v5] (.node [v0,v1044,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1045,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v207,v9,v1,v2,v3,v4] (.node [v0,v1046,v1,v2,v3,v4,v5] (.node [v0,v1047,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v207,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v1048,v0,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v221,v9,v1,v2,v3,v4] (.node [v0,v406,v9,v1,v2,v3,v4] (.node [v0,v200,v9,v1,v2,v3,v4] (.node [v0,v1049,v1,v2,v3,v4,v5] (.node [v0,v1050,v1,v2,v3,v4,v5] (.node [v0,v1051,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1052,v1,v2,v3,v4,v5] (.node [v0,v1053,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v50,v1,v2,v3,v4,v5] (.node [v0,v1054,v1,v2,v3,v4,v5] (.node [v0,v200,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1055,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v177,v1,v2,v3,v161,v5] (.node [v0,v177,v1,v2,v3,v4,v5] (.node [v0,v177,v9,v1,v2,v3,v4] (.node [v0,v406,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v177,v1,v2,v3,v4,v348] .nil .nil)) (.node [v0,v217,v9,v1,v2,v3,v4] (.node [v0,v1056,v1,v2,v3,v4,v5] (.node [v0,v177,v1,v2,v169,v4,v5] .nil .nil) .nil) (.node [v0,v217,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1057,v1,v2,v3,v4,v5] (.node [v0,v1058,v1,v2,v3,v4,v5] (.node [v0,v1059,v1,v2,v3,v4,v5] (.node [v0,v221,v2,v3,v4,v5,v229] (.node [v0,v221,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v327,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v72,v1,v2,v3,v4,v5] (.node [v0,v297,v1,v2,v3,v4,v5] (.node [v0,v101,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1060,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v273,v1,v2,v3,v4,v5] (.node [v0,v1061,v1,v2,v3,v4,v5] (.node [v0,v466,v1,v2,v3,v4,v5] (.node [v0,v1062,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1063,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1064,v1,v2,v3,v4,v5] (.node [v0,v137,v1,v2,v3,v4,v5] (.node [v0,v1065,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v468,v9,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v1066,v1,v2,v3,v4,v5] (.node [v0,v78,v2,v3,v4,v5,v229] (.node [v0,v78,v1,v237,v3,v4,v5] (.node [v0,v78,v9,v2,v3,v4] (.node [v0,v78,v9,v1,v2,v3,v4] (.node [v0,v78,v84,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v78,v9,v2,v3,v4,v5] .nil .nil)) (.node [v0,v78,v1,v3,v4,v5,v138] (.node [v0,v78,v1,v226,v3,v4,v5] (.node [v0,v78,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v78,v2,v226,v3,v4,v5] .nil .nil))) (.node [v0,v478,v1,v2,v3,v4,v5] (.node [v0,v1067,v1,v2,v3,v4,v5] (.node [v0,v475,v1,v2,v3,v4,v5] (.node [v0,v78,v226,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1068,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v86,v1,v2,v3,v4,v5] (.node [v0,v1069,v1,v2,v3,v4,v5] (.node [v0,v477,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v86,v1,v3,v4,v5] .nil .nil)))) (.node [v0,v132,v9,v1,v2,v3,v4] (.node [v0,v70,v1,v2,v3,v4,v5] (.node [v0,v107,v1,v2,v3,v4,v5] (.node [v0,v108,v1,v2,v3,v4,v5] (.node [v0,v108,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v107,v2,v3,v4,v5] .nil .nil)) (.node [v0,v498,v9,v1,v2,v3,v4] (.node [v0,v1070,v1,v2,v3,v4,v5] (.node [v0,v70,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v498,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1071,v1,v2,v3,v4,v5] (.node [v0,v132,v2,v3,v4,v5,v229] (.node [v0,v132,v1,v2,v4,v5,v229] (.node [v0,v132,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v132,v2,v4,v5,v229] .nil .nil)) (.node [v0,v1072,v1,v2,v3,v4,v5] (.node [v0,v1073,v1,v2,v3,v4,v5] (.node [v0,v501,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1074,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v468,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v0,v1075,v1,v2,v3,v4,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v512,v1,v2,v3,v4,v5] (.node [v0,v84,v1,v2,v3,v4,v5] (.node [v0,v500,v1,v2,v3,v4,v5] (.node [v0,v109,v1,v2,v3,v4,v5] (.node [v0,v1076,v1,v2,v3,v4,v5] (.node [v0,v1077,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v500,v9,v1,v2,v3,v4] (.node [v0,v502,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v84,v9,v2,v3,v4,v5] (.node [v0,v84,v9,v2,v3,v4] (.node [v0,v84,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v84,v1,v2,v24,v3,v5] .nil .nil))) (.node [v0,v510,v1,v2,v3,v4,v5] (.node [v0,v84,v2,v3,v4,v228,v5] (.node [v0,v84,v1,v2,v3,v5,v138] (.node [v0,v84,v1,v2,v3,v228,v5] .nil .nil) .nil) (.node [v0,v84,v2,v3,v228,v5] .nil .nil)) (.node [v0,v509,v1,v2,v3,v4,v5] (.node [v0,v1078,v1,v2,v3,v4,v5] (.node [v0,v1079,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1080,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v9,v1,v2,v226,v3,v4] (.node [v0,v9,v1,v1,v2,v3,v4] (.node [v0,v513,v1,v2,v3,v4,v5] (.node [v0,v514,v1,v2,v3,v4,v5] (.node [v0,v511,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v9,v9,v1,v2,v3,v4] .nil .nil)) (.node [v0,v9,v1,v367,v2,v3,v4] (.node [v0,v9,v1,v136,v2,v3,v4] (.node [v0,v9,v1,v237,v2,v3,v4] .nil .nil) .nil) (.node [v0,v9,v1,v2,v469,v3,v4] .nil .nil))) (.node [v0,v9,v1,v2,v3,v317,v4] (.node [v0,v9,v1,v2,v3,v224,v4] (.node [v0,v9,v1,v2,v347,v3,v4] (.node [v0,v9,v1,v2,v24,v3,v4] .nil .nil) .nil) (.node [v0,v9,v1,v2,v3,v238,v4] .nil .nil)) (.node [v0,v9,v1,v2,v3,v4,v146] (.node [v0,v9,v1,v2,v3,v4,v212] (.node [v0,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v9,v1,v2,v3,v4,v228] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v168,v1,v2,v3,v4,v5] (.node [v0,v9,v1,v2,v3,v4,v213] (.node [v0,v9,v1,v2,v3,v4,v374] (.node [v0,v9,v1,v2,v3,v4,v448] (.node [v0,v9,v1,v2,v3,v4,v360] (.node [v0,v9,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v9,v1,v2,v3,v4,v409] .nil .nil)) (.node [v0,v9,v1,v2,v3,v4,v319] (.node [v0,v9,v1,v2,v3,v4,v348] (.node [v0,v9,v1,v2,v3,v4,v79] .nil .nil) .nil) (.node [v0,v9,v1,v2,v3,v4,v218] .nil .nil))) (.node [v0,v9,v2,v3,v4,v5,v409] (.node [v0,v9,v1,v2,v4,v5,v79] (.node [v0,v9,v1,v2,v3,v4,v138] (.node [v0,v9,v1,v2,v3,v4,v229] .nil .nil) .nil) (.node [v0,v9,v1,v2,v4,v79] .nil .nil)) (.node [v0,v94,v1,v2,v3,v4,v5] (.node [v0,v94,v1,v2,v3,v4] (.node [v0,v9,v2,v3,v4,v409] .nil .nil) .nil) (.node [v0,v168,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v37,v1,v2,v3,v4,v5] (.node [v0,v230,v1,v2,v3,v4,v5] (.node [v0,v234,v1,v2,v3,v4,v5] (.node [v0,v231,v1,v2,v3,v4,v5] (.node [v0,v232,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v233,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v55,v2,v3,v4,v5,v374] (.node [v0,v55,v2,v3,v4,v5] (.node [v0,v55,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v133,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v75,v2,v3,v4,v5,v218] (.node [v0,v75,v1,v2,v3,v4,v5] (.node [v0,v37,v2,v3,v4,v5,v319] (.node [v0,v37,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v75,v2,v3,v4,v5] .nil .nil)) (.node [v0,v66,v2,v3,v4,v5,v138] (.node [v0,v66,v2,v3,v4,v5] (.node [v0,v66,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v9,v1,v2,v3,v4,v236] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v1081,v2,v3,v4,v5] (.node [v0,v1,v243,v2,v3,v4,v5] (.node [v0,v1,v842,v2,v3,v4,v5] (.node [v0,v1,v528,v2,v3,v4,v5] (.node [v0,v1,v1082,v2,v3,v4,v5] (.node [v0,v1,v336,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1083,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v240,v2,v3,v4,v5] (.node [v0,v1,v530,v2,v3,v4,v5] (.node [v0,v1,v1084,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v235,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v471,v2,v3,v4,v5] (.node [v0,v1,v90,v2,v3,v4,v5] (.node [v0,v1,v90,v2,v3,v4] (.node [v0,v1,v242,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v529,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1085,v2,v3,v4,v5] (.node [v0,v1,v300,v2,v3,v4,v5] (.node [v0,v1,v301,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v816,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v1086,v2,v3,v4,v5] (.node [v0,v1,v92,v2,v3,v4,v5] (.node [v0,v1,v88,v2,v3,v5] (.node [v0,v1,v88,v2,v3,v4,v5] (.node [v0,v1,v1087,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v92,v2,v3,v4] .nil .nil)) (.node [v0,v1,v80,v2,v3,v4,v5] (.node [v0,v1,v505,v2,v3,v4,v5] (.node [v0,v1,v521,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v356,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v237,v3,v238,v4,v5] (.node [v0,v1,v237,v2,v3,v4,v5] (.node [v0,v1,v237,v2,v24,v4,v5] (.node [v0,v1,v1088,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v237,v2,v238,v4,v5] .nil .nil)) (.node [v0,v1,v1089,v2,v3,v4,v5] (.node [v0,v1,v1090,v2,v3,v4,v5] (.node [v0,v1,v237,v238,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1091,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v367,v2,v3,v317,v4] (.node [v0,v1,v136,v3,v5,v138] (.node [v0,v1,v1092,v2,v3,v4,v5] (.node [v0,v1,v1093,v2,v3,v4,v5] (.node [v0,v1,v1094,v2,v3,v4,v5] (.node [v0,v1,v1095,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1096,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v136,v2,v3,v5,v138] (.node [v0,v1,v136,v2,v3,v4,v5] (.node [v0,v1,v1097,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v136,v3,v4,v5,v138] .nil .nil))) (.node [v0,v1,v603,v2,v3,v4,v5] (.node [v0,v1,v1098,v2,v3,v4,v5] (.node [v0,v1,v1099,v2,v3,v4,v5] (.node [v0,v1,v1100,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1101,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1102,v2,v3,v4,v5] (.node [v0,v1,v430,v2,v3,v4,v5] (.node [v0,v1,v1103,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1104,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v1105,v2,v3,v4,v5] (.node [v0,v1,v367,v3,v4,v5,v374] (.node [v0,v1,v367,v2,v3,v4,v348] (.node [v0,v1,v367,v2,v3,v4,v374] (.node [v0,v1,v367,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v367,v2,v3,v5,v64] .nil .nil)) (.node [v0,v1,v1106,v2,v3,v4,v5] (.node [v0,v1,v275,v2,v3,v4,v5] (.node [v0,v1,v367,v3,v4,v374] .nil .nil) .nil) (.node [v0,v1,v369,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v1107,v2,v3,v4,v5] (.node [v0,v1,v1108,v2,v3,v4,v5] (.node [v0,v1,v1109,v2,v3,v4,v5] (.node [v0,v1,v156,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v531,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v52,v3,v4,v5] (.node [v0,v1,v52,v2,v3,v4,v5] (.node [v0,v1,v135,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v52,v3,v4,v5,v213] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v1110,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v1111,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v1112,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v604,v3,v4,v5] (.node [v0,v1,v2,v1113,v3,v4,v5] (.node [v0,v1,v2,v340,v3,v4,v5] (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v98,v3,v4,v5,v229] (.node [v0,v1,v98,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1114,v3,v4,v5] (.node [v0,v1,v2,v1115,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1116,v3,v4,v5] (.node [v0,v1,v2,v1117,v3,v4,v5] (.node [v0,v1,v2,v1118,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v841,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1119,v3,v4,v5] (.node [v0,v1,v2,v260,v3,v4,v5] (.node [v0,v1,v2,v1120,v3,v4,v5] (.node [v0,v1,v2,v192,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v264,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v467,v3,v4,v5] (.node [v0,v1,v2,v73,v3,v4,v5] (.node [v0,v1,v2,v73,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v325,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1121,v3,v4,v5] (.node [v0,v1,v2,v1122,v3,v4,v5] (.node [v0,v1,v2,v1123,v3,v4,v5] (.node [v0,v1,v2,v1124,v3,v4,v5] (.node [v0,v1,v2,v329,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1125,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v379,v3,v4,v5] (.node [v0,v1,v2,v1126,v3,v4,v5] (.node [v0,v1,v2,v801,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v112,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1127,v3,v4,v5] (.node [v0,v1,v2,v1128,v3,v4,v5] (.node [v0,v1,v2,v1129,v3,v4,v5] (.node [v0,v1,v2,v381,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1130,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v104,v3,v4,v5] (.node [v0,v1,v2,v104,v3,v4] (.node [v0,v1,v2,v104,v226,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v533,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v13,v4,v5] (.node [v0,v1,v2,v24,v4,v236,v5] (.node [v0,v1,v2,v226,v3,v4,v5] (.node [v0,v1,v2,v472,v3,v4,v5] (.node [v0,v1,v2,v473,v3,v4,v5] (.node [v0,v1,v2,v474,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v476,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v24,v3,v4,v51] (.node [v0,v1,v2,v24,v3,v4,v5] (.node [v0,v1,v2,v1131,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v24,v3,v236,v5] .nil .nil))) (.node [v0,v1,v2,v308,v3,v4,v5] (.node [v0,v1,v2,v1132,v3,v4,v5] (.node [v0,v1,v2,v1133,v3,v4,v5] (.node [v0,v1,v2,v24,v236,v5] .nil .nil) .nil) (.node [v0,v1,v2,v334,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v13,v3,v4,v5] (.node [v0,v1,v2,v1134,v3,v4,v5] (.node [v0,v1,v2,v1135,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v13,v4,v212,v5] .nil .nil)))) (.node [v0,v1,v2,v644,v3,v4,v5] (.node [v0,v1,v2,v347,v4,v348] (.node [v0,v1,v2,v347,v3,v4,v348] (.node [v0,v1,v2,v347,v3,v4,v5] (.node [v0,v1,v2,v1136,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v347,v4,v5,v348] .nil .nil)) (.node [v0,v1,v2,v642,v3,v4,v5] (.node [v0,v1,v2,v1137,v3,v4,v5] (.node [v0,v1,v2,v1138,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v181,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v81,v3,v4,v5] (.node [v0,v1,v2,v1139,v3,v4,v5] (.node [v0,v1,v2,v1140,v3,v4,v5] (.node [v0,v1,v2,v1141,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v643,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v43,v3,v4,v5] (.node [v0,v1,v2,v81,v4,v5,v218] (.node [v0,v1,v2,v81,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v43,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v469,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v364,v4,v5] (.node [v0,v1,v2,v3,v1142,v4,v5] (.node [v0,v1,v2,v3,v1143,v4,v5] (.node [v0,v1,v2,v113,v4,v5,v138] (.node [v0,v1,v2,v113,v4,v5] (.node [v0,v1,v2,v113,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1144,v4,v5] (.node [v0,v1,v2,v3,v1145,v4,v5] (.node [v0,v1,v2,v3,v1146,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1147,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1148,v4,v5] (.node [v0,v1,v2,v3,v304,v4,v5] (.node [v0,v1,v2,v3,v175,v4,v5] (.node [v0,v1,v2,v3,v1149,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1150,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1151,v4,v5] (.node [v0,v1,v2,v3,v1152,v4,v5] (.node [v0,v1,v2,v3,v303,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1153,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v1154,v4,v5] (.node [v0,v1,v2,v3,v837,v4,v5] (.node [v0,v1,v2,v3,v1155,v4,v5] (.node [v0,v1,v2,v3,v1156,v4,v5] (.node [v0,v1,v2,v3,v1157,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1158,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1159,v4,v5] (.node [v0,v1,v2,v3,v169,v4,v5] (.node [v0,v1,v2,v3,v786,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v835,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v418,v4,v5] (.node [v0,v1,v2,v3,v20,v5] (.node [v0,v1,v2,v3,v20,v4,v5] (.node [v0,v1,v2,v3,v20,v224,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v419,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1160,v4,v5] (.node [v0,v1,v2,v3,v1161,v4,v5] (.node [v0,v1,v2,v3,v1162,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v414,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1163,v4,v5] (.node [v0,v1,v2,v3,v601,v4,v5] (.node [v0,v1,v2,v3,v1164,v4,v5] (.node [v0,v1,v2,v3,v1165,v4,v5] (.node [v0,v1,v2,v3,v224,v4,v5] (.node [v0,v1,v2,v3,v421,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1166,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v624,v4,v5] (.node [v0,v1,v2,v3,v1167,v4,v5] (.node [v0,v1,v2,v3,v1168,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v602,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v317,v319] (.node [v0,v1,v2,v3,v317,v4,v319] (.node [v0,v1,v2,v3,v317,v4,v5] (.node [v0,v1,v2,v3,v238,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v317,v5,v319] .nil .nil)) (.node [v0,v1,v2,v3,v1169,v4,v5] (.node [v0,v1,v2,v3,v1170,v4,v5] (.node [v0,v1,v2,v3,v1171,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v150,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v53,v5,v213] (.node [v0,v1,v2,v3,v76,v4,v5] (.node [v0,v1,v2,v3,v1172,v4,v5] (.node [v0,v1,v2,v3,v532,v4,v5] (.node [v0,v1,v2,v3,v1173,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v157,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v53,v4,v5] (.node [v0,v1,v2,v3,v76,v5,v218] (.node [v0,v1,v2,v3,v76,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v53,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1174,v5] (.node [v0,v1,v2,v3,v97,v5,v229] (.node [v0,v1,v2,v3,v97,v5] (.node [v0,v1,v2,v3,v97,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1175,v5] (.node [v0,v1,v2,v3,v4,v1176,v5] (.node [v0,v1,v2,v3,v4,v1177,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v196,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v422,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v43,v4,v5,v213] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1178,v5] (.node [v0,v1,v2,v3,v4,v1179,v5] (.node [v0,v1,v2,v3,v4,v1180,v5] (.node [v0,v1,v2,v3,v4,v331,v5] (.node [v0,v1,v2,v3,v4,v274,v5] (.node [v0,v1,v2,v3,v4,v1181,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v330,v5] (.node [v0,v1,v2,v3,v4,v1182,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v384,v5] (.node [v0,v1,v2,v3,v4,v1183,v5] (.node [v0,v1,v2,v3,v4,v1184,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v103,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v839,v5] (.node [v0,v1,v2,v3,v4,v780,v5] (.node [v0,v1,v2,v3,v4,v838,v5] (.node [v0,v1,v2,v3,v4,v1185,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v161,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v435,v5] (.node [v0,v1,v2,v3,v4,v1186,v5] (.node [v0,v1,v2,v3,v4,v1187,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1188,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v534,v5] (.node [v0,v1,v2,v3,v4,v212,v5] (.node [v0,v1,v2,v3,v4,v437,v5] (.node [v0,v1,v2,v3,v4,v438,v5] (.node [v0,v1,v2,v3,v4,v1189,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v436,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v89,v228] (.node [v0,v1,v2,v3,v4,v89] (.node [v0,v1,v2,v3,v4,v1190,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v89,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v228,v5] (.node [v0,v1,v2,v3,v4,v506,v5] (.node [v0,v1,v2,v3,v4,v507,v5] (.node [v0,v1,v2,v3,v4,v146,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v504,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1191,v5] (.node [v0,v1,v2,v3,v4,v1192,v5] (.node [v0,v1,v2,v3,v4,v1193,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v637,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1194] (.node [v0,v1,v2,v3,v4,v93,v5] (.node [v0,v1,v2,v3,v4,v82,v218] (.node [v0,v1,v2,v3,v4,v82] (.node [v0,v1,v2,v3,v4,v1195,v5] (.node [v0,v1,v2,v3,v4,v236,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v82,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v44,v213] (.node [v0,v1,v2,v3,v4,v44,v5] (.node [v0,v1,v2,v3,v4,v44] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v93] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v71,v5] (.node [v0,v1,v2,v3,v4,v71] (.node [v0,v1,v2,v3,v4,v93,v229] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v71,v138] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1196] (.node [v0,v1,v2,v3,v4,v5,v1197] (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1198] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v105] (.node [v0,v1,v2,v3,v4,v5,v1199] (.node [v0,v1,v2,v3,v4,v5,v1200] (.node [v0,v1,v2,v3,v4,v5,v1201] (.node [v0,v1,v2,v3,v4,v5,v1202] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1203] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1204] (.node [v0,v1,v2,v3,v4,v5,v69] (.node [v0,v1,v2,v3,v4,v5,v1205] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1206] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v117] (.node [v0,v1,v2,v3,v4,v5,v172] (.node [v0,v1,v2,v3,v4,v5,v91] (.node [v0,v1,v2,v3,v4,v5,v1207] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v100] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v360] (.node [v0,v1,v2,v3,v4,v5,v850] (.node [v0,v1,v2,v3,v4,v5,v1208] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v448] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v636,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v319] (.node [v0,v1,v2,v3,v4,v5,v1209] (.node [v0,v1,v2,v3,v4,v5,v1210] (.node [v0,v1,v2,v3,v4,v5,v1211] (.node [v0,v1,v2,v3,v4,v5,v1212] (.node [v0,v1,v2,v3,v4,v5,v1213] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v536] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v537] (.node [v0,v1,v2,v3,v4,v5,v538] (.node [v0,v1,v2,v3,v4,v5,v535] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v409] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1214] (.node [v0,v1,v2,v3,v4,v5,v605] (.node [v0,v1,v2,v3,v4,v5,v600] (.node [v0,v1,v2,v3,v4,v5,v1215] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v374] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v348] (.node [v0,v1,v2,v3,v4,v5,v79] (.node [v0,v1,v2,v3,v4,v5,v51] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v64] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1216] (.node [v0,v1,v2,v3,v4,v5,v116] (.node [v0,v1,v2,v3,v4,v5,v383] (.node [v0,v1,v2,v3,v4,v5,v362] (.node [v0,v1,v2,v3,v4,v5,v1217] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v218] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v138] (.node [v0,v1,v2,v3,v4,v5,v229] (.node [v0,v1,v2,v3,v4,v5,v213] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1218] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1219] (.node [v0,v1,v2,v3,v4,v5,v1220] (.node [v0,v1,v2,v3,v4,v5,v1221] (.node [v0,v1,v2,v3,v4,v5,v1222] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1223] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1224] (.node [v0,v1,v2,v3,v4,v5,v1225] (.node [v0,v1,v2,v3,v4,v5,v1226] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1227] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v4,v5,v79] (.node [v0,v1,v2,v3,v4,v100] (.node [v0,v1,v2,v3,v4,v5,v1228] (.node [v0,v1,v2,v3,v4,v5,v1229] (.node [v0,v1,v2,v3,v4,v5,v1230] (.node [v0,v1,v2,v3,v4,v5,v1231] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1232] .nil .nil)) (.node [v0,v1,v2,v3,v4,v91] (.node [v0,v1,v2,v3,v4,v105] (.node [v0,v1,v2,v3,v4,v69] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v172] .nil .nil))) (.node [v0,v1,v2,v3,v103,v5] (.node [v0,v1,v2,v3,v4,v51] (.node [v0,v1,v2,v3,v4,v448,v348] (.node [v0,v1,v2,v3,v4,v117] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v348,v319] .nil .nil)) (.node [v0,v1,v2,v3,v5,v319,v138] (.node [v0,v1,v2,v3,v5,v64] (.node [v0,v1,v2,v3,v161,v5] .nil .nil) .nil) (.node [v0,v1,v2,v169,v4,v5] .nil .nil)))) (.node [v200,v1,v2,v3,v4,v212,v5] (.node [v0,v2,v3,v4,v5,v213,v229] (.node [v0,v80,v2,v3,v4,v5] (.node [v0,v1,v112,v3,v4,v5] (.node [v0,v1,v2,v4,v5,v348,v229] .nil .nil) .nil) (.node [v0,v2,v3,v4,v5,v116] .nil .nil)) (.node [v207,v1,v2,v3,v224,v4,v5] (.node [v207,v221,v1,v2,v3,v4,v5] (.node [v207,v200,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v200,v217,v1,v2,v3,v4,v5] .nil .nil))) (.node [v221,v1,v2,v3,v4,v5,v213] (.node [v177,v1,v2,v3,v4,v5,v448] (.node [v50,v1,v2,v3,v4,v5] (.node [v50,v1,v2,v3,v4,v236,v5] .nil .nil) .nil) (.node [v217,v1,v2,v3,v4,v5,v218] .nil .nil)) (.node [v72,v1,v2,v3,v4,v5] (.node [v101,v1,v2,v3,v4,v5,v229] (.node [v101,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v72,v1,v2,v3,v4,v5,v138] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1233] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1234] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1235,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v98,v2,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v1236,v0,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v208,v0,v1,v2,v3,v4,v5] (.node [v203,v0,v1,v2,v3,v4,v5] (.node [v259,v0,v1,v2,v3,v4,v5] (.node [v12,v0,v1,v2,v3,v4] (.node [v176,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v12,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v271,v0,v1,v2,v3,v4,v5] (.node [v257,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v199,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v206,v0,v1,v2,v3,v4,v5] (.node [v272,v0,v1,v2,v3,v4,v5] (.node [v201,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v33,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v202,v0,v1,v2,v3,v4,v5] (.node [v210,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v269,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v74,v0,v1,v2,v3,v4,v5] (.node [v280,v0,v1,v2,v3,v4,v5] (.node [v42,v0,v1,v2,v3,v4,v5] (.node [v214,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v211,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v58,v0,v1,v2,v3,v4,v5] (.node [v216,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v215,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v209,v0,v1,v2,v3,v4,v5] (.node [v219,v0,v1,v2,v3,v4,v5] (.node [v204,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v220,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v6,v0,v1,v2,v3,v4,v5] (.node [v19,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v445,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v224,v4,v5] (.node [v0,v9,v1,v2,v3,v4] (.node [v0,v221,v1,v2,v3,v4,v5] (.node [v0,v177,v1,v2,v3,v4,v5] (.node [v0,v200,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v217,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v132,v1,v2,v3,v4,v5] (.node [v0,v78,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v84,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v367,v2,v3,v4,v5] (.node [v0,v1,v237,v2,v3,v4,v5] (.node [v0,v9,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v136,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v24,v3,v4,v5] (.node [v0,v1,v2,v226,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v347,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v374] (.node [v0,v1,v2,v3,v4,v228,v5] (.node [v0,v1,v2,v3,v317,v4,v5] (.node [v0,v1,v2,v3,v238,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v212,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v448] (.node [v0,v1,v2,v3,v4,v236,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v409] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v213] (.node [v0,v1,v2,v3,v4,v5,v319] (.node [v0,v1,v2,v3,v4,v5,v348] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v218] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v138] (.node [v0,v1,v2,v3,v4,v5,v229] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v207,v1,v2,v3,v4,v5] tree_7l tree_7r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7 : everyKey (rowOK 6 tree_6) tree_7 = true := by
  change (_ && everyKey _ tree_7l && everyKey _ tree_7r) = true
  rw [ok_tree_7l, ok_tree_7r]
  decide +kernel
theorem closed_7 : Closed 7 tree_7 := closed_next 6 (by decide) tree_7 tree_6 closed_6 ok_tree_7
def tree_8 : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5] .nil .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_8 : everyKey (rowOK 7 tree_7) tree_8 = true := by decide +kernel
theorem closed_8 : Closed 8 tree_8 := closed_next 7 (by decide) tree_8 tree_7 closed_7 ok_tree_8
theorem lower6 : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z 8 ins6.toFinset := @no_build 8 tree_8 ins6 nd6 (by decide) closed_8 (by decide +kernel)
def gates6 : List Gate := [⟨.and, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [14, 10]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3939033280 * 2 ^ 32 + 3934298112) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_88639

open PEqualNP.Outside.L_meta_88639 in
theorem PEqualNP.Outside.L_meta_88639 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033280 * 2 ^ 32 + 3934298112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033280 * 2 ^ 32 + 3934298112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3939033280 * 2 ^ 32 + 3934298112) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

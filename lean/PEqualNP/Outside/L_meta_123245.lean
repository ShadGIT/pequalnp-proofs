import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123245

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

abbrev W := BitVec 112
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 56 := ((x >>> 56) ^^^ x).setWidth 56
def cuts (ws : List W) : BitVec 56 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 56) ++ (0 : BitVec 56)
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

def differs (i : Fin 56) (w : W) : Prop :=
  w.getLsbD (56+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 56) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 56+i.val < 112 := by omega
  have hi' : i.val < 112 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 56) :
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
  change (cuts ws)[j] = (BitVec.allOnes 56)[j]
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
  · change reachable av (BitVec.allOnes 112 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 112)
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

private def bit (k : Fin 112) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 112) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 112) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#112)[k.val] = false; simp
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
    (row : ∀ j : Fin 112, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
    (width : ins.length = 6) (rejection : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z n ins.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0)) : n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ ins, holds ins.toFinset u := fun u hu =>
    .inr (.inr ⟨u,List.mem_toFinset.mpr hu,.inl rfl⟩)
  have evaluate (k : Fin 112) :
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
    (row : ∀ j : Fin 112, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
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

def v0 : W := 0x63c71ffb8f81ff234616b28d81b6
def v1 : W := 0xbc78e7c4f1fe3f3870c5c0e16c2d
def v2 : W := 0xc07ff8ff01ffc7c02da86f00db43
def v3 : W := 0xff80ff07fe0ff8d6807b055a06d8
def v4 : W := 0xffff0007fff000eddf0007b7b000
def v5 : W := 0xfffffff8000000fffbffd8000000
def v6 : W := 0xbc00e704f00e3810004100400408
def v7 : W := 0xc07ff8ff01ffc7c029a84d004a41
def v8 : W := 0xfff80007fff000ecd00005b32000
def v9 : W := 0x43ff18fb0ff1c7effbbeddbb6af5
def v10 : W := 0x43f818c30ff1c7eef0bec5bb6af5
def v11 : W := 0x63c71ffb8f81ff234216908900b4
def v12 : W := 0x7c071f3bf001f8f85d6dafe1b76e
def v13 : W := 0xff87ff3ffe0ff8d6897b0d5a06d8
def v14 : W := 0xa3b8e7048e7e38e36bbedd8d5af5
def v15 : W := 0xffc7fffffe0ff8d6807b055a06d8
def v16 : W := 0x9c47e0fc718e07f5c66db7d7876e
def v17 : W := 0xbc7fe7fcf1fe3f3972c5d0e16c2d
def v18 : W := 0xfffff807ffffc0eddf2807b7b240
def v19 : W := 0xffffffffffffffd6a9fb4d5a4ed9
def v20 : W := 0xffff07c7fff03feddf0487b7b024
def v21 : W := 0xffffffffffffff3b72d7d0e96cbd
def v22 : W := 0xfc7ffffcf1fe3f3870c5c0e16c2d
def v23 : W := 0x38f81ff000400228d81b6
def v24 : W := 0x7fff0001fff83b5f7b02edb6d8
def v25 : W := 0x30001c000040027009342
def v26 : W := 0x1f0070004002200d903
def v27 : W := 0x3fff07f8fff03f16add36a5add9b
def v28 : W := 0x1800700040022858126
def v29 : W := 0xfff03f000400225add9b
def v30 : W := 0x30e01c0000400220c8192
def v31 : W := 0xdfbff83f7e7fc01b36d3726ced9b
def v32 : W := 0x30181c700040022008102
def v33 : W := 0x3f80f8f8fe0fc72df2a868b76b43
def v34 : W := 0x4387e7c30e0e3fd5afc5c756dc2d
def v35 : W := 0x9c381ffc7071ffce9916b53a31b6
def v36 : W := 0x701ffc70004002700db43
def v37 : W := 0x4718e0700040027d7876e
def v38 : W := 0x3f001f800040027e1b76e
def v39 : W := 0xffc0000fff1220ffc0484efd
def v40 : W := 0x7ffffc700040027b7fb43
def v41 : W := 0x7f1ffff00040027e1ff6f
def v42 : W := 0x77e7fc0000400226ced9b
def v43 : W := 0x78fffff000400278ddbf7
def v44 : W := 0x7fff1ff00040027bfb1b6
def v45 : W := 0x7ff8fff00040027df87fe
def v46 : W := 0x7f800003f1220d368484d9b
def v47 : W := 0x7ffffff000400275adfdb
def v48 : W := 0x7ffffff00040022ededbf
def v49 : W := 0xf838000fc01220d370484d9b
def v50 : W := 0xfffb0e0e3f1224ffdf56dc2d
def v51 : W := 0xfff8000fff1220ffd8484efd
def v52 : W := 0xfff8000fff1220d7f0484dbf
def v53 : W := 0xfff8000fff1220fb68484fdb
def v54 : W := 0xfff801fff81224ffdaedb6d8
def v55 : W := 0x7fff8000fff132bffd8484efd
def v56 : W := 0x70038000000010b0018000000
def v57 : W := 0xfffffff0001224ffdfb7b000
def v58 : W := 0x4700f8018007214604b2858126
def v59 : W := 0x9c00e004700e00d4806905520648
def v60 : W := 0x4700f800000021420490000000
def v61 : W := 0x7f00f8000000297b84d8000000
def v62 : W := 0x7f00f800000000298048000000
def v63 : W := 0x7800c001f007287084c0a16825
def v64 : W := 0x4387183b0e01c0c6893a0d1a02d0
def v65 : W := 0x9c47e0fc700e00f5c26d95520648
def v66 : W := 0x7800c001f007297684f2a5e927
def v67 : W := 0x7f00f801f007297684f2a5e927
def v68 : W := 0x7f00f801f007297284d0a16825
def v69 : W := 0x438018030e01c0c6803a051a02d0
def v70 : W := 0x7f00f801f007002d806a00d903
def v71 : W := 0x3f800700fff03f168453225add9b
def v72 : W := 0x3fff07f8fe003816a9d3485a0498
def v73 : W := 0xbc7fe7fcf1fe3f397bc5d8e16c2d
def v74 : W := 0x7f00f801f007297b84d8a16825
def v75 : W := 0xbc7fe7fcf1fe3f3976c5f2e5ed2f
def v76 : W := 0x4387183b0e01c0c78b3a1d1a02d0
def v77 : W := 0x7f00fffe0ff8297b84dd5a06d8
def v78 : W := 0x7f00fb0ff1c7297b84ddbb6af5
def v79 : W := 0x204007c081803f20400480810024
def v80 : W := 0xc07ff8ff01ffc70024806200c903
def v81 : W := 0xffff0007fff00029560002a5a000
def v82 : W := 0xfffffff8000ff8fffbffd84806d8
def v83 : W := 0xc07ff8f8000000c029a848000000
def v84 : W := 0x43871838000000c78b3a18000000
def v85 : W := 0x7ffff80000003b7bffd8000000
def v86 : W := 0x63c71ff800000023421690000000
def v87 : W := 0xffff00f8000000edfb84d8000000
def v88 : W := 0xfffffffffe0ff8fffbffdd5a06d8
def v89 : W := 0xfffffffffe0000fffbffdd120000
def v90 : W := 0xfffffffcf1fe3ffffbffd8e16c2d
def v91 : W := 0xff80ff07fe0ff812005300480498
def v92 : W := 0xfffff8ffffffc7c4ada86f12db43
def v93 : W := 0x3c000703f001f8385445a7e1b76e
def v94 : W := 0x4007183b0001c0c00d282f009342
def v95 : W := 0x204707f881803f21420490810024
def v96 : W := 0xffffffffffffff3b76d7f2ededbf
def v97 : W := 0x204007c38f81ff204404a28d81b6
def v98 : W := 0xfffffffcf1fe3f3b72d7d0e16c2d
def v99 : W := 0x204007c38f81ffe4cd2caa8d81b6
def v100 : W := 0x3c000700f0003838504580e1242c
def v101 : W := 0x238007038f81ff234616b28d81b6
def v102 : W := 0x8038e00701ffc7c02da86f00db43
def v103 : W := 0x3f800700fff03f3fd657b25add9b
def v104 : W := 0x3f800700fe00383fd25790fb24bc
def v105 : W := 0x3f800700fe00383b525790ed24bc
def v106 : W := 0x3f80070701ffc73fd657b700db43
def v107 : W := 0x3f800703f001f83fd657b7e1b76e
def v108 : W := 0x7ff8f801ffc7002da86a00db43
def v109 : W := 0x9c00e004718e07d4846927d7876e
def v110 : W := 0xfffff8f8000000edfba848000000
def v111 : W := 0xc07ffff8000000d229ffd8000000
def v112 : W := 0xfffffff8fe0000fffbffd8b72000
def v113 : W := 0x3fff0000fff0002ddf0002b7b000
def v114 : W := 0x3f80f8fffff0002df6a84fb7b000
def v115 : W := 0x3fff0000fff000048d0002129000
def v116 : W := 0x3fff07f80000003ffbd7d8000000
def v117 : W := 0x3fff07f800000016a9d348000000
def v118 : W := 0xffff0007fff000c48d0007129000
def v119 : W := 0xbc78e7c4f1fe3f1020c140404c09
def v120 : W := 0x4387183b0e01c0c68d3a2f1a93d2
def v121 : W := 0x63c71ffb8f81ff02041222088192
def v122 : W := 0xc07ff8f8000000e97bacd8000000
def v123 : W := 0xfffffff8fe0038fffbffd85a0498
def v124 : W := 0xfffffff8000000d6a9fb48000000
def v125 : W := 0xffffffff000fc0fffbffdd000240
def v126 : W := 0x404718fb0181c700040022008102
def v127 : W := 0xa3b8e7078fffffe36fbeff8ddbf7
def v128 : W := 0x40071838000000c0092808000000
def v129 : W := 0x9c38e004707e00d4a9e94d525e49
def v130 : W := 0x3fff07fffe0ff816a9d34d5a06d8
def v131 : W := 0x404718f800000000000000000000
def v132 : W := 0x7c071f38f00038f8596d88e1242c
def v133 : W := 0xe3ffffff8fffffe36fbeff8ddbf7
def v134 : W := 0xe3fffffc8e7e38e36bbedd8d5af5
def v135 : W := 0x4387183800000003021210000000
def v136 : W := 0x438018030e01c0c68d3a2f1a93d2
def v137 : W := 0x4387183b0e01c0030612320c8192
def v138 : W := 0x9c38e0077e7fc01834c1626ced9b
def v139 : W := 0xff87ff3ffe0ff8d78b7b1d5a06d8
def v140 : W := 0xdfbff83c707e001b32d350606c09
def v141 : W := 0xff87ff3ffe0ff8d68d7b2f5a97da
def v142 : W := 0x43ff18f8000000effbbed8000000
def v143 : W := 0x43871ffb0e01ff030616b20c81b6
def v144 : W := 0x4387183cf1fe3fc78b3a18e16c2d
def v145 : W := 0x4387fff8000000d7abffd8000000
def v146 : W := 0xffff1838000000efdb3a18000000
def v147 : W := 0xfffffffcf1f000fffbffd8a12000
def v148 : W := 0xfffffff8000e3ffffbffd8404c2d
def v149 : W := 0xffff1ffffff1ff2b5616b2ada1b6
def v150 : W := 0xbc07e738000000110b4118000000
def v151 : W := 0xbc7fe7f8000000397bc5d8000000
def v152 : W := 0xff87ff38000000d78b7b18000000
def v153 : W := 0xfffffffb0ff1c7fffbffddbb6af5
def v154 : W := 0xfffffffb0e01c0fffbffdd1a02d0
def v155 : W := 0xfffffff801f007fffbffd8a16825
def v156 : W := 0xfffffffcf00e38fffbffd8400408
def v157 : W := 0x63801f038f81ff020412228d81b6
def v158 : W := 0xffc7fffffe0ff8f7c27f955a06d8
def v159 : W := 0x60471ff881803f20400480810024
def v160 : W := 0xfff8ffc7fffffffef0ffc5fb6efd
def v161 : W := 0xfffffffffffffffffbffddfb6efd
def v162 : W := 0x5c4718f80000001c904100000000
def v163 : W := 0x63801f038e01f802001200080090
def v164 : W := 0xffc7ffffff8ffff7c27f95db06fc
def v165 : W := 0xffc7fffcf18e3ff7c27f90c1042c
def v166 : W := 0x63b81f038f81ff0a3d926a8d81b6
def v167 : W := 0x63c71ffb8e01f823421690080090
def v168 : W := 0xffff0007fff007eddf0027b7b126
def v169 : W := 0x63c71ff881803f23421690810024
def v170 : W := 0xbc78e7c7ffffff3874c5e2ededbf
def v171 : W := 0x63c71ff8000000e7cb3e98000000
def v172 : W := 0xff80ff07fe0ff8d6807b00480498
def v173 : W := 0x63c71ffb8e01f802001200080090
def v174 : W := 0xffc7ffffff8ffff7c67fb7df87fe
def v175 : W := 0x63c71ff88e0038234216908d00b4
def v176 : W := 0xc07ff8fc007e00c029a84d005a41
def v177 : W := 0xffff18fffff1c7eddf0027b7b102
def v178 : W := 0xffff00fffff007eddf04b7b7b126
def v179 : W := 0xffc7ffffff8fffd6847b275a87da
def v180 : W := 0xff80ff07ff8fffd6847b27df87fe
def v181 : W := 0x4387183b0ff1c7c78b3a1dbb6af5
def v182 : W := 0x63c71ffb8f81ff224016808900b4
def v183 : W := 0xc000f807000fc0c0002805000240
def v184 : W := 0x63c71ffb8f81ff02001200080090
def v185 : W := 0xff80ff04f00e38d6807b00400408
def v186 : W := 0x63c71ffb8f81ff23421690080090
def v187 : W := 0xffff0007fff000eddb0005b32000
def v188 : W := 0xfc7ffff8000000f879edc8000000
def v189 : W := 0xbff80004fff0002dd20000b72000
def v190 : W := 0x7c071f38000000f8596d88000000
def v191 : W := 0x63c71ffb8f81ff234216908d00b4
def v192 : W := 0x7f871f38000000ffdb7f98000000
def v193 : W := 0xc3fff8f8000000c7abba58000000
def v194 : W := 0xfffffffc01fe07fffbffd8004801
def v195 : W := 0xfffffff8f00038fffbffd8e1242c
def v196 : W := 0xbc07e73ffe0ff8110b411d5a06d8
def v197 : W := 0x9c47e0fffe0ff8f5c26d955a06d8
def v198 : W := 0x8078e0c701ffc70024806700db43
def v199 : W := 0xfc7ffffcf1fe3ff879edc8e16c2d
def v200 : W := 0x8078e0c401fe0700208040004801
def v201 : W := 0xfc7ffffff00ff8f879edcd400648
def v202 : W := 0x7c071f3cf1fe3ff8596d88e16c2d
def v203 : W := 0xfc7ffffff1fffff879edcde16e6d
def v204 : W := 0x9c381ffffff000ce9d1697b7b000
def v205 : W := 0x83f8e0c701ffc707a6927700db43
def v206 : W := 0xa3b8e70701ffc7e36fbeff00db43
def v207 : W := 0xbc07e73cf1fe3f110b4118e16c2d
def v208 : W := 0xbc07e73cf00e38110b4118400408
def v209 : W := 0xbfb80004fe7000eddb0005b73000
def v210 : W := 0xbc78e7c4f00e383870c5c0400408
def v211 : W := 0xbc78183ffff0002a543a1fb7b000
def v212 : W := 0xbc38e704f1fe3f3870c5c0e16c2d
def v213 : W := 0xbc78e7c3f001f83874c5e7e1b76e
def v214 : W := 0xbc78e7c4f1fe3f3870c5c0404c09
def v215 : W := 0xc07ff8ff000fc0c029a84d000240
def v216 : W := 0xbfb80007fff1c7eddf0027b7b102
def v217 : W := 0xbfb80007fff000eddf0007b7b000
def v218 : W := 0xbff80007fff1c02dd60027b7b342
def v219 : W := 0xbff80007fff0002dd60007b7b000
def v220 : W := 0xffff183ffff1c0eddf282fb7b342
def v221 : W := 0xc07ff8ff01ffc7c020a845004a41
def v222 : W := 0xc07ff8fc01fe07c029a848004801
def v223 : W := 0xc047f8ff000fc0c0002805000240
def v224 : W := 0xffffffffffffffd6adfb6f5adfdb
def v225 : W := 0xc000f80701ffc7e9562cb700db43
def v226 : W := 0xc000f80701ffc7c004282700db43
def v227 : W := 0xfffffffffe0ff8d6a9fb4d5a06d8
def v228 : W := 0xc007f83f000fc0c009280d000240
def v229 : W := 0xffff0007fff1c0eddf0027b7b342
def v230 : W := 0xc07ff8fc8e7e38c029a84d8d5af5
def v231 : W := 0xc07ff8fc01ffc7c029a848004a41
def v232 : W := 0xc07ff8ff01ffc700208040004801
def v233 : W := 0xff80ff07ffffffd6847b275adfdb
def v234 : W := 0xff80ff00fff03fd6847b225add9b
def v235 : W := 0xc07ff8ff01ffc7c029a848004801
def v236 : W := 0xff8000fffff000c4a484dfb7b000
def v237 : W := 0xc07ff8ff01ffc7c029a84d005a41
def v238 : W := 0xffff0000fe0fc7eddb0020b76b43
def v239 : W := 0xffb80007fff007cc9d0027b7b126
def v240 : W := 0xff80ff04718e07d6847b27d7876e
def v241 : W := 0xffff003ffff000eddb001db32000
def v242 : W := 0xffff00047071ffeddb00253a31b6
def v243 : W := 0xff87ff3ffe0ff8d6897b0d5a16d8
def v244 : W := 0xffff18fcfe7000eddb0005b73000
def v245 : W := 0xffff183cfff000eddb2808b72000
def v246 : W := 0xff87ff3ffe0ff8d6807b055a06d8
def v247 : W := 0xffff183ffff000eddf280fb7b000
def v248 : W := 0xffb80007fe7000cc990005323000
def v249 : W := 0xff87ff3ffe0ff8d6897b1d5a06d8
def v250 : W := 0xfff80007fff000ecd40007b7b000
def v251 : W := 0xfffff807fff000eddf2807b7b000
def v252 : W := 0xffc7ffffff8fffd6807b055a06d8
def v253 : W := 0xffff18fffff000eddf0007b7b000
def v254 : W := 0xffc7fffffe0ff8d6897b0d5a06d8
def v255 : W := 0xfffffffffe0ff8d6897b055a06d8
def v256 : W := 0xffffff3ffe0ff8d6897b0d5a06d8
def v257 : W := 0xfffff8fffff000edffa84fb7b000
def v258 : W := 0xffffff07fe0ff8d6897b055a06d8
def v259 : W := 0xfffff8fffe0000c4a9a84d120000
def v260 : W := 0xffffff07fffff8ffdf7b07ffb6d8
def v261 : W := 0xff80f8fffe0fc7edf2a86db76b43
def v262 : W := 0xffff00fffe7000eddb0495323000
def v263 : W := 0xbc78e7c77e7fc03874c5e26ced9b
def v264 : W := 0xfff8ff07fffff8fed07b05fb26d8
def v265 : W := 0xfffff8ffffffc7edffa86fb7fb43
def v266 : W := 0xffffff07fffff8d68d7b075a96d8
def v267 : W := 0xffb80007fff000cc9d0007b7b000
def v268 : W := 0xbc7fe7fcf1fe3f3870c5c0e16c2d
def v269 : W := 0xbc78e7c7f1ffff3874c5e7e1ff6f
def v270 : W := 0xffff00fffff000eddf0497b7b000
def v271 : W := 0xbc7fe7fcf1fe3f3972c5d8e16c2d
def v272 : W := 0xbc7fe7fcf1fe3f3972c5d0e56c2d
def v273 : W := 0xbf80e707fe0ff8d6807b055a06d8
def v274 : W := 0xc07ff8fc01fe0700208040004801
def v275 : W := 0xfc7ffffff1fffff87dedefe1ff6f
def v276 : W := 0xdfbff83cf1fe3f1b32d350e16c2d
def v277 : W := 0xffffe7fcf1fe3f3972c5d0e16c2d
def v278 : W := 0xfc7ffffff1ffff3870c5c0e16c2d
def v279 : W := 0xfc7ffffcf1fe3f3972c5d0e16c2d
def v280 : W := 0xffff07c7fff000eddf0487b7b000
def v281 : W := 0xfffffffcf1fe3f3972c5c0e16c2d
def v282 : W := 0x63c7fff80000003362ffd8000000
def v283 : W := 0xffff1ffffff000efdf1697b7b000
def v284 : W := 0xffffe7c4f1fe3f3972c5c0e16c2d
def v285 : W := 0xffff1ffcf1f0002b521690a12000
def v286 : W := 0xffffe7c7fffe3ffdffc5c7f7fc2d
def v287 : W := 0x63c71ffc8e7e38234216958d5af5
def v288 : W := 0x7fc71ff80000003fd25790000000
def v289 : W := 0x63ff1ff80000002b7b96d8000000
def v290 : W := 0xfffffffc707000fffbffdd323000
def v291 : W := 0xffff1ff8000000efdb1690000000
def v292 : W := 0xfc7ffffff1ffff3874c5e2e1ed2f
def v293 : W := 0x9c47e0f8000000f5c26d90000000
def v294 : W := 0x9c38e004718e07dcbde96fd7876e
def v295 : W := 0x9c38e004707e00dcb9e94d726e49
def v296 : W := 0x9c38e0077e7fc0dcbde96a6ced9b
def v297 : W := 0x9c7fe0f8000000fdfbedd8000000
def v298 : W := 0xfffffffb8e01f8fffbffd8080090
def v299 : W := 0xffc7fff8000000f7c27f90000000
def v300 : W := 0xfffffffc700e00fffbffdd520648
def v301 : W := 0xa3b8e7038f81ffe36fbefa8d81b6
def v302 : W := 0xe3fffff8000000e36bbed8000000
def v303 : W := 0xdc7ff8f8000000dcb9e948000000
def v304 : W := 0xfffffffc8e7e38fffbffdd8d5af5
def v305 : W := 0xfffffffc007e00fffbffdd005a41
def v306 : W := 0xfffffff88e0038fffbffd88d00b4
def v307 : W := 0xfffffff80000003b72d7d0000000
def v308 : W := 0xdfbf00077e70000916000224a000
def v309 : W := 0xbff8e7c4fffe3f3df2c5c0f76c2d
def v310 : W := 0xbc781ffcf1f1ffeed916b5bb31b6
def v311 : W := 0xdfbff838000000dfbbfb58000000
def v312 : W := 0xdfbff8380000001b32d350000000
def v313 : W := 0xdfbf00077e7000cd9f000736b000
def v314 : W := 0xfff8e7c7fffe3ffcf0c5c5f36c2d
def v315 : W := 0xfffffff881803ffffbffd8810024
def v316 : W := 0xfffffffc707e00fffbffd8606c09
def v317 : W := 0xffff1ffffff1ffefdf16b7bfb1b6
def v318 : W := 0xffffe7c7fffe3f3976c5c2e5ec2d
def v319 : W := 0x9c38e0038f81ffdcbde96a8d81b6
def v320 : W := 0xffb8ff07fe7ff8de997b057a36d8
def v321 : W := 0x63c71ffb8e01ff234216900800b4
def v322 : W := 0x1f00000040002a5b000
def v323 : W := 0xfff8000ff81220ffd84806d8
def v324 : W := 0xff80ff04700e00d6807b05520648
def v325 : W := 0x1ff000000200801b6
def v326 : W := 0xffff0004707000eddb0005323000
def v327 : W := 0x29520490000000
def v328 : W := 0x40022048102
def v329 : W := 0x40022009102
def v330 : W := 0xc4892808000000
def v331 : W := 0x1800700040022008102
def v332 : W := 0xfc700000020004b43
def v333 : W := 0xffff0000fe0000eddb0000b72000
def v334 : W := 0xffff0007fe7000eddb0005323000
def v335 : W := 0x18007214604b2858126
def v336 : W := 0x9c38e004700e00dcb9e94d520648
def v337 : W := 0x181ff000400228d81b6
def v338 : W := 0x1f00700040022a5b126
def v339 : W := 0xff80ff00fe0038d6807b005a0498
def v340 : W := 0x3f800700fe00383fd257905a0498
def v341 : W := 0x3f800700fe0038168053005a0498
def v342 : W := 0x1f00700000000a16825
def v343 : W := 0x1f0070004002285d927
def v344 : W := 0x1f00700040022a1f927
def v345 : W := 0x1ffc70004002200db43
def v346 : W := 0x1f00700040022a5f903
def v347 : W := 0x1f00700040022a5e927
def v348 : W := 0x8e0038000000008d00b4
def v349 : W := 0x81803f00040022858126
def v350 : W := 0x81803f00000000810024
def v351 : W := 0x8f803f000400228d81b6
def v352 : W := 0xbc78e7c0f000383870c5c0e1242c
def v353 : W := 0x3f800700f000383fd25790e1242c
def v354 : W := 0xffff0004fff000eddb0000b72000
def v355 : W := 0x3000fc70004002700db43
def v356 : W := 0x30001c0c00d282f009342
def v357 : W := 0xffff0004fe7000eddb0005b73000
def v358 : W := 0xffff0007fff1c7eddf0027b7b102
def v359 : W := 0x30e01c0000000051a02d0
def v360 : W := 0x30181ff000400220881b6
def v361 : W := 0x30181c700040022858126
def v362 : W := 0x63c71fff8fffff234616b78ddbf7
def v363 : W := 0xc07ff8ff8fffffc02da86f8ddbf7
def v364 : W := 0x30181c700040027009342
def v365 : W := 0x301f1c70004002700db43
def v366 : W := 0x301f1c70004002200d903
def v367 : W := 0x3018fc70004002200cb43
def v368 : W := 0x30e000000040007169000
def v369 : W := 0xfff8000e3f1220ffd8404c2d
def v370 : W := 0xbc78e7c4707e003870c5c0606c09
def v371 : W := 0x9c38e004707e001830c140606c09
def v372 : W := 0x30e01c000040027169342
def v373 : W := 0x30e01c0000400270c93d2
def v374 : W := 0x9c38e004707e00dcb9e948606c09
def v375 : W := 0x30e01c0000400271a93d2
def v376 : W := 0x30001c000040022008102
def v377 : W := 0xff00000ff812007b004806d8
def v378 : W := 0x7f000001f000295f0002a5b000
def v379 : W := 0x38e01f8000400228d81b6
def v380 : W := 0x30f81c7000400220c8192
def v381 : W := 0x30e01ff000400220c81b6
def v382 : W := 0x30e01c0000400271e9192
def v383 : W := 0x30e01c0000400271e83d2
def v384 : W := 0x38e01f800000000080090
def v385 : W := 0x38181ff00040022818126
def v386 : W := 0x30f81c7000400228d81b6
def v387 : W := 0x38e01f8000400220c8192
def v388 : W := 0x38f81ff00040022088192
def v389 : W := 0x38f81c0000400228d8192
def v390 : W := 0x38f800700040022858126
def v391 : W := 0x38f800000040002858000
def v392 : W := 0xffff0007fff1ffeddf0027bfb1b6
def v393 : W := 0x38f81c700040022858102
def v394 : W := 0xe7c0000e3f1020c5c0404c2d
def v395 : W := 0x438700030e0000c58f0007169000
def v396 : W := 0x1ff80001ff020016b00801b6
def v397 : W := 0x9c380004707000cc990005323000
def v398 : W := 0xf8f8000fc70020a868004b43
def v399 : W := 0x3f800000fe00002dd20000b72000
def v400 : W := 0x238007008e0038234216908d00b4
def v401 : W := 0x8038e004007e00c029a84d005a41
def v402 : W := 0x63c700038f800021460002858000
def v403 : W := 0xff800007fe0000c4800005120000
def v404 : W := 0x63c71ffb0181c7234616b2008102
def v405 : W := 0x63c71ff8018007234616b2858126
def v406 : W := 0x63c71ff80001ff234216b00801b6
def v407 : W := 0x63c71ffb8f800023461692858000
def v408 : W := 0x63c71ffb0e01c0234616b20c8192
def v409 : W := 0xbc780004f1f00028500000a12000
def v410 : W := 0xc07f000701f000c00d0007009000
def v411 : W := 0xffff00077e7000eddf000736b000
def v412 : W := 0xffff0007fff03feddf0007b7b024
def v413 : W := 0x38ff1ff00040022ade9b7
def v414 : W := 0x9c38e004007e00dcb9e94d005a41
def v415 : W := 0x9c38e000000000dcb9e948000000
def v416 : W := 0x63c71fffffffff234616b2ededbf
def v417 : W := 0x63c71ffffff1ff234616b7bfb1b6
def v418 : W := 0x9c38e004707000dcb9e94d323000
def v419 : W := 0x38f8fff000400228dcbf7
def v420 : W := 0x38f81ff000400279f91b6
def v421 : W := 0x38f81ff000400279f83f6
def v422 : W := 0x38f81ff000400278d93f6
def v423 : W := 0x38f81ff214604b28d81b6
def v424 : W := 0x38ff1ff000400228dd9b7
def v425 : W := 0x38f8fff00040022cdcdbf
def v426 : W := 0x38f8fff00040022cd87fe
def v427 : W := 0x38ff1ff00040022adb1b6
def v428 : W := 0x4f1fe3f00000000e16c2d
def v429 : W := 0x401fe0700000000004801
def v430 : W := 0x3ff81ff00040022eda5be
def v431 : W := 0x3ff81ff00040022df85be
def v432 : W := 0x3ff81ff00040022bfa1b6
def v433 : W := 0x4007e0000000005005a41
def v434 : W := 0x401fe070004002700db43
def v435 : W := 0x401fe070004002200d903
def v436 : W := 0x7000fc000000005000240
def v437 : W := 0x4f1fe3f00040022e1fd2f
def v438 : W := 0x4f1fe3f00040022e5ed2f
def v439 : W := 0x7018fc700040027008342
def v440 : W := 0x7007fc00004002700db43
def v441 : W := 0x7000fc000040027009342
def v442 : W := 0x701f00000040007009000
def v443 : W := 0xffff0007ffffc7eddf0027b7fb43
def v444 : W := 0x3f8007000000003fd25790000000
def v445 : W := 0x701ffc70004002200c903
def v446 : W := 0x701f1c700040027009102
def v447 : W := 0x701f1c000040027009342
def v448 : W := 0x3f800700fe00003fd25790b72000
def v449 : W := 0x3f8007008e00383fd257908d00b4
def v450 : W := 0x701f0070004002700d903
def v451 : W := 0xc07ff8f801f007c02da86a00d903
def v452 : W := 0xc07ff8f8000fc7c029a868004b43
def v453 : W := 0xc07ff8fb0181c7c02da86a008102
def v454 : W := 0xc07ff8fb0001c0c02da86f009342
def v455 : W := 0xc07ff8ff01f000c02da84f009000
def v456 : W := 0xffff0000fff000eddf0002b7b000
def v457 : W := 0xffff0007ffffc0eddf0007b7b240
def v458 : W := 0xc07ff8ffffffffc02da86f5adfdb
def v459 : W := 0xc07ff8fff1ffffc02da86fe1ff6f
def v460 : W := 0xc07ff8ffffffc7c02da86fb7fb43
def v461 : W := 0x701ffc70004002785db67
def v462 : W := 0x7f1ffc700040027a1fb43
def v463 : W := 0x771ffc70004002752df4b
def v464 : W := 0x701ffff0004002748dfdb
def v465 : W := 0x701ffff0004002708dbf7
def v466 : W := 0x701ffc7c00d282f00db43
def v467 : W := 0x701ffc700040027a5fb43
def v468 : W := 0x701ffff0004002740df6f
def v469 : W := 0x70fffc7000400271adbd3
def v470 : W := 0x70fffc70004002716db43
def v471 : W := 0x70fffc7000400270cdbd3
def v472 : W := 0x771ffc70004002732fb43
def v473 : W := 0x78fffc70004002785db43
def v474 : W := 0x78f8fff000400278d83f6
def v475 : W := 0x781ffff0004002781db67
def v476 : W := 0x771ffc70004002760ff4b
def v477 : W := 0x78ff1ff000400278d91b6
def v478 : W := 0x78fffff0004002708dbd3
def v479 : W := 0x78fffff000400228dc9b7
def v480 : W := 0x7fe0ff8000400275a97da
def v481 : W := 0x7fe0ff8000000055a06d8
def v482 : W := 0x7f1ffff0004002740df4b
def v483 : W := 0x7f1ffff00040022e1ed2f
def v484 : W := 0x7ff8fff00040022cd85be
def v485 : W := 0x7ff81ff000400279f81b6
def v486 : W := 0x7fe0ff8000400275e87da
def v487 : W := 0x7ff8fff000400275a87da
def v488 : W := 0x7fff00000040007b7b000
def v489 : W := 0xfff80000001220ffd8000000
def v490 : W := 0x701ffc700040027a1fb67
def v491 : W := 0x63c71fffff8fff234616b7df87fe
def v492 : W := 0x7fff1c700040027b7b102
def v493 : W := 0x7fff00700040027b7b126
def v494 : W := 0x7fff1c000040027b7b342
def v495 : W := 0x7fff00700040027b7f903
def v496 : W := 0x7fff1c000040027bfb192
def v497 : W := 0x7fff1ff00040022ada1b6
def v498 : W := 0x7ffffc70004002712db43
def v499 : W := 0x7ffffff00040027edffff
def v500 : W := 0x7ffffff00040027dfdfff
def v501 : W := 0x7ffffff00040027bffbf7
def v502 : W := 0x7ffffff00040027f7ff6f
def v503 : W := 0x1ff800000002001690000000
def v504 : W := 0x9c380007fff000cc9d0007b7b000
def v505 : W := 0xf8000000002084d8000000
def v506 : W := 0xff800007fff000c4840007b7b000
def v507 : W := 0x7ffffff00040027fffdbf
def v508 : W := 0x7ffffff00040027ffefff
def v509 : W := 0x7ffffff00040027ffb7fe
def v510 : W := 0x7ffffff00040027ffffdb
def v511 : W := 0x183800000002003a18000000
def v512 : W := 0xbc780007fff00028540007b7b000
def v513 : W := 0x7c38f81ff000404a28d81b6
def v514 : W := 0x7038f81ff020416b28d81b6
def v515 : W := 0x1f038f81ff020412228d81b6
def v516 : W := 0x63c7fffb8f8fff3366d7f2cdcdbf
def v517 : W := 0xbc780004f1f000ecd90005b33000
def v518 : W := 0xe0c701ffc70024806700db43
def v519 : W := 0xe00701ffc70024a86f00db43
def v520 : W := 0x1ffb8f81ff020416b28d81b6
def v521 : W := 0x4387183b0e01c0c58f282f169342
def v522 : W := 0x7ffffff00040027fbffff
def v523 : W := 0xf8f80000000020a848000000
def v524 : W := 0x3f800007fff0002dd60007b7b000
def v525 : W := 0xe7c0000e3f1220d7d0484cbd
def v526 : W := 0xbc78fffcf1ffff3a70d7f0e96dbf
def v527 : W := 0xbc78ffc4f1ffff3a70ffc0e96efd
def v528 : W := 0xe7c0000e3f1220d7c0484cbd
def v529 : W := 0xe7c701ffff1024c5e740df6f
def v530 : W := 0xe7c4f1fe3f1020c5c0e16c2d
def v531 : W := 0xe7c38f8fff1024c5e2cdcdbf
def v532 : W := 0xf80701ffc70004282700db43
def v533 : W := 0xff800007fe0000edd20005b72000
def v534 : W := 0xc07fffff01ffffd22dfb6f48dfdb
def v535 : W := 0xf8ff01ffc70024a86f00db43
def v536 : W := 0xff80ffc7fe0fffd6a0ffc55a4efd
def v537 : W := 0x7f00f801f007295f04b2a5b126
def v538 : W := 0xff80fffffe0fffd6a0fb6d5a4fdb
def v539 : W := 0xff0701ffff12047b2748dfdb
def v540 : W := 0xff00000ff81220fb48484ed9
def v541 : W := 0xff00000ff81220fb40484ed9
def v542 : W := 0xff038f8fff12047b22cd87fe
def v543 : W := 0xffc0000fff1220fb40484ed9
def v544 : W := 0xffc0000fff1220d7c0484cbd
def v545 : W := 0xff07fe0ff812007b055a06d8
def v546 : W := 0xffff0038000000eddb0018000000
def v547 : W := 0xfffffff8000ffffffbffd8484efd
def v548 : W := 0xfff8000fff1220fff8484fdb
def v549 : W := 0xfff8000fff1220fff8484dbf
def v550 : W := 0xfff8000fff1220fff0484fff
def v551 : W := 0xfff8000fff1220ffe8484fff
def v552 : W := 0xfff8000fff1220fff8484fff
def v553 : W := 0xffff0000000000eddb0000000000
def v554 : W := 0x7003800000000090008000000
def v555 : W := 0xfffffffffff000ffffffdfb7b000
def v556 : W := 0x7003800000001020010000000
def v557 : W := 0xbc00e707fe0ff8100041055a06d8
def v558 : W := 0xbc00e704f1fe3f10004100e16c2d
def v559 : W := 0xffff003ffff000eddf001fb7b000
def v560 : W := 0x70038000000295b0498000000
def v561 : W := 0x4000c30181c700040022008102
def v562 : W := 0x38000000000008398048000000
def v563 : W := 0x7fff8000000132bffd8000000
def v564 : W := 0x71838000000030b3a18000000
def v565 : W := 0x700f8000000012b84d8000000
def v566 : W := 0x3f0038000000093b8058000000
def v567 : W := 0x38000701ffc7002d806f00db43
def v568 : W := 0x38000001f007002d806a00d903
def v569 : W := 0x4000c0018007204404a2858126
def v570 : W := 0x4000c701ffc70004002700db43
def v571 : W := 0x4000c38f81ff204404a28d81b6
def v572 : W := 0x4000c38f81ff000400228d81b6
def v573 : W := 0x4700f800000000000000000000
def v574 : W := 0xbc38e704f1fe3f1830c140e16c2d
def v575 : W := 0x9c00e007fe0ff8d48069055a06d8
def v576 : W := 0x4700f800000029520490000000
def v577 : W := 0x4700f8000000214b0498000000
def v578 : W := 0x4700f800000021420490850024
def v579 : W := 0x63ff1ffb8f81ff2b7f96fa8d81b6
def v580 : W := 0x4700f8000000216284d8000000
def v581 : W := 0x4700f801800721420490810024
def v582 : W := 0x70038000000c58b2818000000
def v583 : W := 0x63ff1ffb8ff1ff2b7696f2ade9b7
def v584 : W := 0x47fff80000003362ffd8000000
def v585 : W := 0x471ff800000023421690000000
def v586 : W := 0x4700fb8f81ff214604b28d81b6
def v587 : W := 0x471ff80181ff234616b28d81b6
def v588 : W := 0x7800c001f0070024806200d903
def v589 : W := 0x7800c0000000287084c0000000
def v590 : W := 0x7800c001f007287484e2a1f927
def v591 : W := 0x7800c4f1fe3f287084c0e16c2d
def v592 : W := 0x7800c38ff1ff287484e2ade9b7
def v593 : W := 0x7800c001f007287484e2a5e927
def v594 : W := 0x7800c701ffc70024806700db43
def v595 : W := 0x7f00f8000000295b0490000000
def v596 : W := 0x3f800707fe0ff8168053055a06d8
def v597 : W := 0x7f000001f000000d0002009000
def v598 : W := 0x7f0000000000295b0000000000
def v599 : W := 0xffff00fffff000edff84dfb7b000
def v600 : W := 0xc000ff07000ff8d2007b054806d8
def v601 : W := 0x7f00c001f007297f84c2a5f825
def v602 : W := 0x7f0038000000295b0018000000
def v603 : W := 0x7f00f8000000002984d8000000
def v604 : W := 0xc07ff8ff01ffc7e97facff00db43
def v605 : W := 0x7f00f8000000216b84d8000000
def v606 : W := 0x7f00f800000008398048000000
def v607 : W := 0x7f00f8000000012b8058000000
def v608 : W := 0x7f00f8000000287984c8000000
def v609 : W := 0x7f00f8000000297b8048000000
def v610 : W := 0x7f00f8000000297284d0000000
def v611 : W := 0x43801807fe0ff8c6803a055a06d8
def v612 : W := 0x7800c701ffc7287484e7a1fb67
def v613 : W := 0x63801f07fe0ff8020012055a06d8
def v614 : W := 0x63c71ffb8f81ff020412228d81b6
def v615 : W := 0xbc78e7c4f1fe3f1020c140e16c2d
def v616 : W := 0xbc78e704f1fe3f38504100e16c2d
def v617 : W := 0xc000f807fe0ff8c00028055a06d8
def v618 : W := 0xffff0007fff000c48d0007b7b000
def v619 : W := 0xff800007fe0ff8c48000055a06d8
def v620 : W := 0xffff0007fff000eddf0497b7b000
def v621 : W := 0x7f00f8000000edfbacd8000000
def v622 : W := 0xbc78e7c4f1fe3f3972c5d0e16c2d
def v623 : W := 0xfff8ffc7fe0ff8fef0ffc55a06d8
def v624 : W := 0xffb8ff07fe0ff8deb9fb4d5a06d8
def v625 : W := 0xff80fffffe0ff8d6a0ffdd5a06d8
def v626 : W := 0xffffff07fe0ff8ffdb7b055a06d8
def v627 : W := 0x63c71ffb8f81ff2b5616b28d81b6
def v628 : W := 0xbc78e7fcf1fe3f3870c5d8e16c2d
def v629 : W := 0x7f00f8000000297b84d8a52000
def v630 : W := 0x7f00f8000000297b84d8a12024
def v631 : W := 0x7f00f8000000297b84d8850024
def v632 : W := 0x7f00f801f00700298048004801
def v633 : W := 0x7f00f8007000297b84d8206801
def v634 : W := 0x7f00f8007000297b84d8005801
def v635 : W := 0x7f00f800700000298048005801
def v636 : W := 0x7f00f8000007297b84d8004825
def v637 : W := 0x7f00f8007000297b84d8203000
def v638 : W := 0x7f00f801f000297b84d8a12000
def v639 : W := 0x7f00f8018007297f84fa858126
def v640 : W := 0x7f00f8018007297b84d8810024
def v641 : W := 0x7f00f801f000297f84daa5b000
def v642 : W := 0xff80ff07fe0ff8ffd27f955a06d8
def v643 : W := 0xff800707fe0038d68053055a0498
def v644 : W := 0x7f00f801f007287984c8a16825
def v645 : W := 0x7f00f801f007297b84d8004801
def v646 : W := 0x7f00f801f007297f84faa5e927
def v647 : W := 0x7f00f801f007297f84fa00d903
def v648 : W := 0x7f00f801f007297f84f2a5f927
def v649 : W := 0x7f00f801f007297f84eaa5f927
def v650 : W := 0x7f00ff01ffc7002d806f00db43
def v651 : W := 0x7f00fcf1fe3f297b84d8e16c2d
def v652 : W := 0x7f00f801f007297f84faa5f927
def v653 : W := 0xff80ff00000000d6807b00000000
def v654 : W := 0x7f07f80000003b7bd7d8000000
def v655 : W := 0x7ff8f80000000029a848000000
def v656 : W := 0x7fe7f8000000397bc5d8000000
def v657 : W := 0x7fe0f8000000397bedd8000000
def v658 : W := 0x7f1ff80000002b7b96d8000000
def v659 : W := 0x7fe7f8000e3f397bc5d8404c2d
def v660 : W := 0x7ff8f8000000297bacd8000000
def v661 : W := 0x7ff8ff01ffc7002da86f00db43
def v662 : W := 0x38000030e01c0030612320c8192
def v663 : W := 0x7ffff80000001229ffd8000000
def v664 : W := 0x7ffff801fe3f3b7bffd8e16c2d
def v665 : W := 0x7ffff8000ff83b7bffd84806d8
def v666 : W := 0x380000000000007821210000000
def v667 : W := 0x200007038f81ff000400228d81b6
def v668 : W := 0x3ff00f80000002ffb96d8000000
def v669 : W := 0x3870038000000078b1218000000
def v670 : W := 0x38000038f81ff030612328d81b6
def v671 : W := 0x1c7f00f80000003dfbc5d8000000
def v672 : W := 0x204007c000000020400480000000
def v673 : W := 0x204000038f81ff204400228d81b6
def v674 : W := 0x200007038f81ff204404a28d81b6
def v675 : W := 0x7f18f80000002b7bbed8000000
def v676 : W := 0x204007c081803f204404a2858126
def v677 : W := 0x204007c38181ff204404a2818126
def v678 : W := 0x204707f800000021420490000000
def v679 : W := 0x20401ff88181ff224016b08901b6
def v680 : W := 0x204007c781ffff204404a781db67
def v681 : W := 0x204007c4f1fe3f20400480e16c2d
def v682 : W := 0x2040e7c0818e3f3060c5c0c14c2d
def v683 : W := 0x2380070000000023421690000000
def v684 : W := 0x207f07f881803f297b84d8810024
def v685 : W := 0x207f07f8000000297b84d8000000
def v686 : W := 0x238000038f81ff214600228d81b6
def v687 : W := 0x7fc71ffbff81ff3b5657b2eda5be
def v688 : W := 0x238007038e01f8234616b28d81b6
def v689 : W := 0x238007008f803f234616b28d81b6
def v690 : W := 0x238007038f81ff020412228d81b6
def v691 : W := 0x8038e000000000c029a848000000
def v692 : W := 0x23c707f88e0038234216908d00b4
def v693 : W := 0x23c007c38f81ff234616b28d81b6
def v694 : W := 0x238007078fffff234616b78ddbf7
def v695 : W := 0x23c707f800000023421690000000
def v696 : W := 0x23ff07f88e00382b7b96d88d00b4
def v697 : W := 0x23ff07f80000002b7b96d8000000
def v698 : W := 0x4007f8fb000fc7c02da86f00db43
def v699 : W := 0x3c000704f1fe3f38504580e16c2d
def v700 : W := 0x3c000703ff81ff385445a2eda5be
def v701 : W := 0xbff8e7c4fffe3f3b72d7d0ed6cbd
def v702 : W := 0x3c7f07f8f00038397bc5d8e1242c
def v703 : W := 0x3c7f07f8000000397bc5d8000000
def v704 : W := 0x3c000707f1ffff385445a7e1ff6f
def v705 : W := 0x3f800007ffffc72dd60027b7fb43
def v706 : W := 0xc000f8ff000fc7c020a86d004b43
def v707 : W := 0x4047f8fb018fc70024a86a00cb43
def v708 : W := 0x3f800003ff81ff2dd60022bfa1b6
def v709 : W := 0xc07ff8f8000000c4a9a848000000
def v710 : W := 0x3f800700fe00383ed05780fb24bc
def v711 : W := 0xfffffff8fe0038fffbffd8ed24bc
def v712 : W := 0x3f800700fe00383fd25790ed24bc
def v713 : W := 0x3f80ff07fe0ff816807b055a06d8
def v714 : W := 0x3f800707ff8fff37c657b7df87fe
def v715 : W := 0x3f8007038f81ff3fd657b28d81b6
def v716 : W := 0x3f800700fe00383fd25790ff24bc
def v717 : W := 0x3f800703ff81ff16845322df85be
def v718 : W := 0xffffffff01ffc7ffffffff00db43
def v719 : W := 0x3f800707ffffff3b5657b2ededbf
def v720 : W := 0x3f800707ffffff168453275adfdb
def v721 : W := 0x3f800707fff1ff2fd616b7bfb1b6
def v722 : W := 0x3f80ff00fe0ff816807b005a06d8
def v723 : W := 0x3ff80000fff0002dd20000b72000
def v724 : W := 0x3fb80000fe70002ddb0000b73000
def v725 : W := 0x3f8707380000003fdb5798000000
def v726 : W := 0x3fc707f80000003fd25790000000
def v727 : W := 0x3fff0007fff0002ddf0007b7b000
def v728 : W := 0x3fff00f80000002dfb84d8000000
def v729 : W := 0x3fff00f8fe00002dfb84d8b72000
def v730 : W := 0x3ffffff80000003ffbffd8000000
def v731 : W := 0x3fff07f8f1f03f3ffbd7d8e16c2d
def v732 : W := 0x3fff07f8fe00383ffbd7d85a0498
def v733 : W := 0x4000180701ffc7c004282700db43
def v734 : W := 0x400018038f81ff000400228d81b6
def v735 : W := 0x400018030181c700040022008102
def v736 : W := 0x400018030001c0c0042827009342
def v737 : W := 0x4000180701ffc70004002700db43
def v738 : W := 0xbf80e707fe0ff8168053055a06d8
def v739 : W := 0x4007183800000000000000000000
def v740 : W := 0x40071838000000c4892808000000
def v741 : W := 0xc3fff8ff01ffc7c7afba7f00db43
def v742 : W := 0x40071838000000c10b2818000000
def v743 : W := 0x40071838000000c009280d001240
def v744 : W := 0x40071838000000c2093a18000000
def v745 : W := 0x4007183b0001c0c009280d000240
def v746 : W := 0x404718f801800700000000000000
def v747 : W := 0x4007fff8000000d229ffd8000000
def v748 : W := 0x4007f8f8000000c029a848000000
def v749 : W := 0x4007183f01ffc7c00d282f00db43
def v750 : W := 0xe3ffffff01ffc7e36fbeff00db43
def v751 : W := 0x404718f800000021420490000000
def v752 : W := 0xe3fffffb8f81ffe36fbefa8d81b6
def v753 : W := 0x404718f8000000c0092808000000
def v754 : W := 0x404718fb0001c000000000000000
def v755 : W := 0xe3ffffff8fffffc22dba6f08dbd3
def v756 : W := 0xe3ffffff8fffff236696f28dc9b7
def v757 : W := 0xc3fff8ff0fffc7c6adba6f1adbd3
def v758 : W := 0x407f18f800000000298048000000
def v759 : W := 0x40471ff800000002001690000000
def v760 : W := 0x404718fb8f81ff000400228d81b6
def v761 : W := 0x404718ff01ffc70004002700db43
def v762 : W := 0x4047fff80000001220ffd8000000
def v763 : W := 0x4047f8f80000000020a848000000
def v764 : W := 0x40471ffb0181ff020416b20881b6
def v765 : W := 0x407ff8fb01ffc7c02da86f00db43
def v766 : W := 0x407f18f8000000e97bacd8000000
def v767 : W := 0x407f18f8000000c029a848000000
def v768 : W := 0x407f18f8000000297b84d8000000
def v769 : W := 0x407ff8fb01ffc7002da86a00db43
def v770 : W := 0x438018030e01c0020412220c8192
def v771 : W := 0x43801800000000c6803a00000000
def v772 : W := 0x438018038f81ffc6843a279f83f6
def v773 : W := 0x438018030e01c0c6843a271e83d2
def v774 : W := 0x438018030e01c0c6843a271a93d2
def v775 : W := 0x438018038f81ff020412228d81b6
def v776 : W := 0x438700030e000001060002048000
def v777 : W := 0x43870000000000c58b0000000000
def v778 : W := 0xffff183ffff000efdf3a1fb7b000
def v779 : W := 0x438018070fffc7c6843a271adbd3
def v780 : W := 0x9c38e004f1fe3f1830c140e16c2d
def v781 : W := 0x438718030e01c0c78f3a071e92d0
def v782 : W := 0x43870038000000c58b0018000000
def v783 : W := 0x63c71ffb8f81ffe7cf3eba8d81b6
def v784 : W := 0x4387183800000003023a18000000
def v785 : W := 0x43871838000000c6893a08000000
def v786 : W := 0x43871838000000c58b2808000000
def v787 : W := 0x43871838000000c30b3a18000000
def v788 : W := 0x4387183800000007821210000000
def v789 : W := 0x43871838000000c78b1210000000
def v790 : W := 0x43871838000000c7823a10000000
def v791 : W := 0x8078e0c4f1fe3f00208040e16c2d
def v792 : W := 0xc07ff8ff01ffc70024806700db43
def v793 : W := 0xbc780004f1fe3f28500000e16c2d
def v794 : W := 0xff80ff07fe0ff8120053055a06d8
def v795 : W := 0xff80e707fe0ff8d48041055a06d8
def v796 : W := 0x43871838000000030b1218000000
def v797 : W := 0xbff8e7c4f1fe3f3ff2d7d0e16c2d
def v798 : W := 0xffff0007fff00029560007b7b000
def v799 : W := 0xffff0007fff000eddf280fb7b000
def v800 : W := 0xc07ff8ff01ffc7c4ada86f00db43
def v801 : W := 0xff80ff3ffe0ff8d6807b1d5a06d8
def v802 : W := 0xff80ff07fe0ff8d6897b0d5a06d8
def v803 : W := 0xbc78fffcf1fe3f3a70ffd8e16c2d
def v804 : W := 0xbc78e7c4f1fe3ffcf9edc8e16c2d
def v805 : W := 0x43871838000000c78b3a1d121000
def v806 : W := 0xffffe7c4f1fe3ffdfbc5c0e16c2d
def v807 : W := 0xfff8ffc4f1fe3ffef0ffc0e16c2d
def v808 : W := 0x43871838000000c78b3a1d001240
def v809 : W := 0x43871838000000c78b3a1d120240
def v810 : W := 0x438718380e0000c78b3a180c0090
def v811 : W := 0x438718380001c0c78b3a180802d0
def v812 : W := 0x43871838000000efdb3e98000000
def v813 : W := 0x438718380e0000030212100c0090
def v814 : W := 0x4387183b0001c0c78b3a1d000240
def v815 : W := 0x438718380e0000c78b3a181a0090
def v816 : W := 0x438718380e0000c78b3a18160000
def v817 : W := 0x4387183b0001c0c78f3a3f009342
def v818 : W := 0x4387183b0e01c003021210080090
def v819 : W := 0x4387183b0e0000c78f3a1f169000
def v820 : W := 0xbc78e004f1fe003870c140e16c09
def v821 : W := 0x4387183b0e01c0c78b3a18080090
def v822 : W := 0x4387183b0e01c0c7823a151a02d0
def v823 : W := 0x4387183b0e01c0c78f3a371e93d2
def v824 : W := 0x4387183b0e01c0c78f3a2f1e93d2
def v825 : W := 0x4387183b0e01c0c78f3a3f1a93d2
def v826 : W := 0x4387183b0e01c0c78f3a3a0c8192
def v827 : W := 0x4387183b0e01c0c78f3a3f1e93d2
def v828 : W := 0x4387183b0e0000c78b3a1d120000
def v829 : W := 0x43871ffb8f81ff030616b28d81b6
def v830 : W := 0x43871ff800000003021690000000
def v831 : W := 0xbc78e7c00000003870c5c0000000
def v832 : W := 0x43871f38000000d78b7f98000000
def v833 : W := 0x438718f8000000c7abbed8000000
def v834 : W := 0x4387183ffe0ff8c78b3a1d5a06d8
def v835 : W := 0x43871ff8000000c78b3e98000000
def v836 : W := 0x4387fff80000001322ffd8000000
def v837 : W := 0x4387ff38000000d78b7b18000000
def v838 : W := 0x4387f8f8000000c7abba58000000
def v839 : W := 0x4387f838000000d7abfb58000000
def v840 : W := 0x4387ff38000ff8d78b7b184806d8
def v841 : W := 0x4387fffb0e0ff8d7abffdd5a06d8
def v842 : W := 0x4387fff8000e3fd7abffd8404c2d
def v843 : W := 0x43c718f800000023421690000000
def v844 : W := 0x43c718f800000003021210000000
def v845 : W := 0x43bf1838000000cfbbba58000000
def v846 : W := 0x43c718f8000000c78b3a18000000
def v847 : W := 0x638000038f81ff000400228d81b6
def v848 : W := 0x43ff18f80000002b7b96d8000000
def v849 : W := 0x43c71ffb0f81ff234616b28d81b6
def v850 : W := 0x43c71ffb0f81ff030616b20c81b6
def v851 : W := 0x43ff00f8000000edfb84d8000000
def v852 : W := 0x43ff1838000000efdb3a18000000
def v853 : W := 0x43ff18fb0e01c0effbbedd1a02d0
def v854 : W := 0x43ff18f8000000c7abba58000000
def v855 : W := 0x43ff18f801f007effbbed8a16825
def v856 : W := 0x60471ff800000020400480000000
def v857 : W := 0x5f871838000000df9b7b18000000
def v858 : W := 0x43fffff8000000fffbffd8000000
def v859 : W := 0x63801f0000000002001200000000
def v860 : W := 0xffc7ffffff8fff334657b2cd85be
def v861 : W := 0x63801f038e01f8020412220c8192
def v862 : W := 0x63801f038f81ff02041222088192
def v863 : W := 0x43c718f8000000e7cb3e98000000
def v864 : W := 0x4387183b8f81ff030612328d81b6
def v865 : W := 0x63c7000000000021420000000000
def v866 : W := 0x63871f38000000c78b3a18000000
def v867 : W := 0x63801f038f81ff234616b28d81b6
def v868 : W := 0x63871f3800000003021210000000
def v869 : W := 0x63801ffb8e01ff020016b00801b6
def v870 : W := 0x63801f078fffff0204122708dbd3
def v871 : W := 0x63871f3800000023421690000000
def v872 : W := 0x63871f3b8e01f8c78b3a18080090
def v873 : W := 0x63871f388e0038e7cb3e988d00b4
def v874 : W := 0x63871f388e0038234216908d00b4
def v875 : W := 0x63871f38000000e7cb3e98000000
def v876 : W := 0x63871f3b8e01f803021210080090
def v877 : W := 0x63c01fc38f81ff224016808900b4
def v878 : W := 0x63871ffb8e01ff234616b28d81b6
def v879 : W := 0x63871ffb8e01ff030616b20c81b6
def v880 : W := 0x63c01fc38f81ff224416a28d81b6
def v881 : W := 0x63c700f800000021420490000000
def v882 : W := 0x63c700038f81ff214600228d81b6
def v883 : W := 0x63c718f800000021420000000000
def v884 : W := 0x63c7183800000023421210000000
def v885 : W := 0x63c707c38f803f21460482858024
def v886 : W := 0x63c700fb8f8007214604b2858126
def v887 : W := 0x63c71838000000e7cb3a18000000
def v888 : W := 0x63c71ff800000002001200000000
def v889 : W := 0x63c718fb8f81c721460022858102
def v890 : W := 0x9c38e7c4f1fe3f1830c5c0e16c2d
def v891 : W := 0xdfbf0007fff000cd9f0007b7b000
def v892 : W := 0x63c7fffb8f81ff3366fffa8d81b6
def v893 : W := 0x63c71ff8000000e7c23e90000000
def v894 : W := 0xfffffffb8f81fffffffffa8d81b6
def v895 : W := 0x7fc71ffb8f81ff3fd657b28d81b6
def v896 : W := 0x9c38e004707e00dcb0e945726e49
def v897 : W := 0xffff1ffb8f81ffefdf16b28d81b6
def v898 : W := 0xffc7fffb8f81fff7c67fb28d81b6
def v899 : W := 0xfffffffb8f81ff3b76d7f28d81b6
def v900 : W := 0x63c71ff800000027c21690000000
def v901 : W := 0x63c71ff8000000234b1698000000
def v902 : W := 0x63c71ff800000023423e98000000
def v903 : W := 0x63c71ff800000023421690850024
def v904 : W := 0x63c71ff8000000236296d8000000
def v905 : W := 0x63c71ff800000033425790000000
def v906 : W := 0x63c71ff80000002b521690000000
def v907 : W := 0x63c71ff8000000e34b3e98000000
def v908 : W := 0x63c71ff880003823421690810024
def v909 : W := 0x63c71ff80001f823421690080090
def v910 : W := 0x63c71ff8000038234216900800b4
def v911 : W := 0x63c71ff8000000e7cb1690000000
def v912 : W := 0x63c71ff800003f23421690000024
def v913 : W := 0x63c71ff80e0000234216900c0090
def v914 : W := 0x63c71ff801800723421690810024
def v915 : W := 0x63c71ff801800723421690000000
def v916 : W := 0x63c71ff880003823421690000000
def v917 : W := 0x63c71ff881800023421690810000
def v918 : W := 0x63c71ff88e000023421690850000
def v919 : W := 0x63c71ff881803fe7cb3e98810024
def v920 : W := 0xfffffffffffffffffffffaededbf
def v921 : W := 0x63c71ff88e003823421690080090
def v922 : W := 0x63c71ffb8e01ff234216b00801b6
def v923 : W := 0x63c71ffb0e01c023421690080090
def v924 : W := 0x63c71ff88f803f234216908d00b4
def v925 : W := 0x63c71ffb0001c023421690000000
def v926 : W := 0x63c71ffb8e000023421690000000
def v927 : W := 0x63c71ffb0e01ff234616b20c81b6
def v928 : W := 0x63c71ffb0e01c0e7c23e951a02d0
def v929 : W := 0x63c71ffb8e01f8e7cb3e9d1a02d0
def v930 : W := 0x63c71ffb8e01f8234216908d00b4
def v931 : W := 0xffffffffff8fffffffffffdf87fe
def v932 : W := 0x63c71ffb8f81ff020416b20881b6
def v933 : W := 0x63c71ffb8f81ff224416a28981b6
def v934 : W := 0x63c71ffb8f81ff214604a2858126
def v935 : W := 0x63c71ffb8f81ff030612320c8192
def v936 : W := 0x63ff1ffb8ff1ff2b5f16b2adb1b6
def v937 : W := 0x63c71ffffe0ff8234216955a06d8
def v938 : W := 0x63c71ffb8f81ff234616b2088192
def v939 : W := 0x63c71ffb8f81ff234612228d8192
def v940 : W := 0x63c71ffcf1fe3f23421690e16c2d
def v941 : W := 0x63c7fff800000033427f90000000
def v942 : W := 0x63c7fff80000002362bed8000000
def v943 : W := 0x63c7e7c38f8e3f3166c5c2c5cc2d
def v944 : W := 0x63c7fff80000003362d7d0000000
def v945 : W := 0x63c7fffb8e0ff83362ffd84806d8
def v946 : W := 0x63c7fff8000ff833427f904806d8
def v947 : W := 0x63c7fff8000e3f3362d7d0404c2d
def v948 : W := 0x63c7fff8000000f7ebffd8000000
def v949 : W := 0x63c7fff8818e3f3362ffd8c14c2d
def v950 : W := 0x63ff1ff80000002b5b1690000000
def v951 : W := 0x63ff1ff8000000236b96d8000000
def v952 : W := 0x63ff00f8000000297b84d8000000
def v953 : W := 0x63ff1ff80000002b7296d0000000
def v954 : W := 0x63fffff80000003b7bffd8000000
def v955 : W := 0x63ff1ff881f03f2b7b96d8a16825
def v956 : W := 0x63ff1ff801f0072b7296d0a16825
def v957 : W := 0x63ff1ff8000000effbbed8000000
def v958 : W := 0x63ff1ffb8e01f82b7b96d8080090
def v959 : W := 0x7f871f380000003fd25790000000
def v960 : W := 0x7f871838000000efdb3a18000000
def v961 : W := 0x7f80ff03fe0ff8d6807b055a06d8
def v962 : W := 0x7f80ff03fe0ff816807b005a06d8
def v963 : W := 0x7f871838fe0000efdb3a18b72000
def v964 : W := 0x7f871f38000000d78b7b18000000
def v965 : W := 0x7f871f38f00038ffdb7f98e1242c
def v966 : W := 0x8038000701ffc7c00d002700db43
def v967 : W := 0x7fc71ff8fe00002fd21690b72000
def v968 : W := 0x7fc71ff80000003b525790000000
def v969 : W := 0x7fc71ff80000002fd21690000000
def v970 : W := 0x7f87fff8000000fffbffd8000000
def v971 : W := 0x7f871f3bfe01f8ffdb7f9d5a06d8
def v972 : W := 0x7fc71ff800000037c25790000000
def v973 : W := 0x7fc71ff8f000383b525790e1242c
def v974 : W := 0x7fc71ff8000000ffdb7f98000000
def v975 : W := 0x7fc71ff8f1803f3fd25790e1242c
def v976 : W := 0x7fff0003fff000eddf0007b7b000
def v977 : W := 0x7fc7fff80000003ff2ffd8000000
def v978 : W := 0x7fc71ffbfe01f83fd257905a0498
def v979 : W := 0x7fc71ff8fe003837c257905a0498
def v980 : W := 0x7fff0003fff0002ddf0002b7b000
def v981 : W := 0x8000e00701ffc70004002700db43
def v982 : W := 0x7fff1ff8000000fffbffd8000000
def v983 : W := 0x7fff1ff80000003ffbd7d8000000
def v984 : W := 0x8000e00701ffc7c004282700db43
def v985 : W := 0x8038e00701ffc70024806700db43
def v986 : W := 0x8038e007007fc0c02da86f00db43
def v987 : W := 0x8038e00401fe07c02da86f00db43
def v988 : W := 0x8078e0c000000000208040000000
def v989 : W := 0x8078000701ffc70004002700db43
def v990 : W := 0x8038e0078fffffc02da86f8ddbf7
def v991 : W := 0xfc7ffffff1ffffd02de96f40df4b
def v992 : W := 0x7f871f38fe0038d78b7b185a0498
def v993 : W := 0x9c00e00771ffc7d484692752df4b
def v994 : W := 0x807fe0f8000000297b84d8000000
def v995 : W := 0x8078e0c701ffc70024806200c903
def v996 : W := 0x8078e0c401fe070024806200d903
def v997 : W := 0x8078f8fc01ffc70020a868004b43
def v998 : W := 0x8078e0c78fffff002480628dc9b7
def v999 : W := 0x8078e0c701ffc7c02da86f00db43
def v1000 : W := 0x807fe0f800000000298048000000
def v1001 : W := 0x807fe0fc01fe0700298048004801
def v1002 : W := 0x807fe0fc007e00c029a84d005a41
def v1003 : W := 0x807fe0f8000000e97bacd8000000
def v1004 : W := 0x807fe0f8000000c029a848000000
def v1005 : W := 0x807fe0fc007e00e97bacdd005a41
def v1006 : W := 0x807ff8fc01ffc7c02da86f00db43
def v1007 : W := 0x807ff8fc01ffc7002da86a00db43
def v1008 : W := 0x807fe0fc01fe07297b84d8004801
def v1009 : W := 0x9c38e00771ffc71834c16760ff4b
def v1010 : W := 0x9c38000771ffc7cc9d002732fb43
def v1011 : W := 0x9c00e007ff8fffd4846927df87fe
def v1012 : W := 0x9c380007fff1ffcc9d0027bfb1b6
def v1013 : W := 0x9c38e00701ffc7dcbde96f00db43
def v1014 : W := 0x9c38e7c4707e3f1830c5c0606c2d
def v1015 : W := 0x9c38e007ffffff1834c162ededbf
def v1016 : W := 0x9c38e007ffffc7ccbda86fb7fb43
def v1017 : W := 0x9c38e007f1ffffd83de96fe1ff6f
def v1018 : W := 0x9c38e007ffffffd4ade96f5adfdb
def v1019 : W := 0x9c3fe038000000ddbbe958000000
def v1020 : W := 0x9c78e7c471fe3f1830c5c0606c2d
def v1021 : W := 0x9fb800047e7000cd9b0005363000
def v1022 : W := 0x9c7fe0f8000000397bc5d8000000
def v1023 : W := 0x9c7f00fc707000edfb84dd323000
def v1024 : W := 0x9c7f00f8000000edfb84d8000000
def v1025 : W := 0x9c7fe0f8000000dcb9e948000000
def v1026 : W := 0x9c7fe0fc71fe07fdfbedd8e16c2d
def v1027 : W := 0x9c7fe0fc707e00397bc5d8606c09
def v1028 : W := 0x9c7fe0fc700e00fdfbeddd520648
def v1029 : W := 0x9c7ffff8000000fffbffd8000000
def v1030 : W := 0xa078e7c78fffff206484e78ddbf7
def v1031 : W := 0xfff8ffc7ffffffd6a0fb455a4ed9
def v1032 : W := 0xfff8ffc7ffffff3a70d7c0e96cbd
def v1033 : W := 0xbc00e707ff8fff10044122cd85be
def v1034 : W := 0xbc00e707f1ffff1004412740df4b
def v1035 : W := 0xbc38e704f07e383870c5c0e16c2d
def v1036 : W := 0xbc38e704f07e381830c140606c09
def v1037 : W := 0xbc40e7c7ff8fff304445a7df87fe
def v1038 : W := 0x9c78e7c471fe3f3870c5c0e16c2d
def v1039 : W := 0xbc78e7c401fe073870c5c0004801
def v1040 : W := 0xbc7807c4f1f03f28500480a12024
def v1041 : W := 0xbc780007f1ffc728540027a1fb43
def v1042 : W := 0xbc780007fff1ff28540022ada1b6
def v1043 : W := 0xbc78e0c7ffffc728748067b7fb43
def v1044 : W := 0xbc781ffcf1f1ff2a5016b0a921b6
def v1045 : W := 0xbc7807c7fff1ff285404a7bfb1b6
def v1046 : W := 0xbc78e704f1fe3838504100e12408
def v1047 : W := 0xbc78e7c0000e3f3870c5c0404c2d
def v1048 : W := 0xbc78e7c081803f3870c5c0810024
def v1049 : W := 0xbc78e7c001f0073870c5c0a16825
def v1050 : W := 0xbc78e7c38f81ff3874c5e28d81b6
def v1051 : W := 0xfffffffcf1fe3ffffbffd8404c09
def v1052 : W := 0xbc78e7c4f1f0003870c5c0a12000
def v1053 : W := 0xbc78e7c4f1fe3f1830c140606c09
def v1054 : W := 0xbc78e7c4f1fe3f1020c5c0404c2d
def v1055 : W := 0xbc78e7c4f1fe3f38504580e1242c
def v1056 : W := 0xbc78e7c4f1fe3f3060c5c0c14c2d
def v1057 : W := 0xbc78e7c4f1fe3f287084c0a16825
def v1058 : W := 0xbc78e7c4f1fe3f3870c140e16c09
def v1059 : W := 0xbc7fe7f8000000fdfbedd8000000
def v1060 : W := 0xbc78e7c7ffffff3874c5e7edffff
def v1061 : W := 0xbc78e7c7f1ffff3874c5e2e1ed2f
def v1062 : W := 0xbc78e7c4f1fe3f3874c5e2e5ed2f
def v1063 : W := 0xbc78e7c4f1fe3f3874c5e2e1fd2f
def v1064 : W := 0xbc78e7c701ffc73874c5e700db43
def v1065 : W := 0xbc78e7c7ffffff1024c1675adfdb
def v1066 : W := 0xbc78e7c7f1fffff87dedefe1ff6f
def v1067 : W := 0xbc7f00f8000000297b84d8000000
def v1068 : W := 0xbc78e7c7ffffff3874c5e7ffefff
def v1069 : W := 0xbc78e7c7ffffff3874c5e7fbffff
def v1070 : W := 0xbc78e7c7ffffff3874c5e7f7ff6f
def v1071 : W := 0xbc78e7c7ffffff3874c5e7fffdbf
def v1072 : W := 0xbc7fe7f80000003972c5d0000000
def v1073 : W := 0xbc7fe7f80000003879c5c8000000
def v1074 : W := 0xbc7f00fcf1f000297b84d8a12000
def v1075 : W := 0xbc7fe7fcf1fe3ffdfbedd8e16c2d
def v1076 : W := 0xbc7fe7fcf1fe3f3879c5c8e16c2d
def v1077 : W := 0xbc7fe7fcf00e38397bc5d8400408
def v1078 : W := 0xbf80e704fe0e38168053005a0498
def v1079 : W := 0xbc7ffffcf1fe3f3b7bffd8e16c2d
def v1080 : W := 0xbc7ffff80000003b7bffd8000000
def v1081 : W := 0xbf80e704fe0e38d6807b055a06d8
def v1082 : W := 0xbfb80004fe7000cc990005323000
def v1083 : W := 0xbfb80004fe70002dd20000b72000
def v1084 : W := 0xfffffffcfe7000fffbffddb73000
def v1085 : W := 0xc000f800000000c0002800000000
def v1086 : W := 0xbff80004fff000eddb0005b73000
def v1087 : W := 0xbff80004fff00029520000a52000
def v1088 : W := 0xbff80004fff0002cd00000b32000
def v1089 : W := 0xfffffffcfff000fffbffd8b72000
def v1090 : W := 0xbfff0004fff000eddf0007b7b000
def v1091 : W := 0xbff8e7c7ffffff3b76d7f2ededbf
def v1092 : W := 0xbfff0004fff0002ddf0002b7b000
def v1093 : W := 0xbfffe7fcf1fe3f3ffbd7d8e16c2d
def v1094 : W := 0xbfffe7f8000000fffbffd8000000
def v1095 : W := 0xbfffe7f80000003ffbd7d8000000
def v1096 : W := 0xc000000701ffc7c004002700db43
def v1097 : W := 0xc000f807018fc7c0042827008342
def v1098 : W := 0xc000f807000fc0c0042827009342
def v1099 : W := 0xc007f838000000c0092808000000
def v1100 : W := 0xc000f8078f8fffc00428278d83f6
def v1101 : W := 0xc07f18ff01f1c7c00d0027009102
def v1102 : W := 0xc078f8c701ffc7c020a845004a41
def v1103 : W := 0xc047f8f8000000c0002800000000
def v1104 : W := 0xc03ff83c007e00c029a84d005a41
def v1105 : W := 0xc03ff838000000c029a848000000
def v1106 : W := 0xc07f0000000000c0090000000000
def v1107 : W := 0xc078f8c701ffc7c024a86700db43
def v1108 : W := 0xc07f00f8000000c0298048000000
def v1109 : W := 0xc07f000701ffc7c00d002700db43
def v1110 : W := 0xc07f183f01f1c0c00d282f009342
def v1111 : W := 0xc07f1838000000c0092808000000
def v1112 : W := 0xc07f00f8000000e97b84d8000000
def v1113 : W := 0xc07f18f8000000c0090000000000
def v1114 : W := 0xc07ff8f800000000208040000000
def v1115 : W := 0xc07ff80701ffc0c00d2807009240
def v1116 : W := 0xc038f80701ffc7c02da86f00db43
def v1117 : W := 0xc07ff8f8000000c839a848000000
def v1118 : W := 0xfc7fffff01ffc7f87dedef00db43
def v1119 : W := 0xc07fffff01ffc7d22dffff00db43
def v1120 : W := 0xdc7ff8ff01ffc7dcbde96f00db43
def v1121 : W := 0xc3fff8ff0fffc7c5afa86f16db43
def v1122 : W := 0xc07ff8f8000000c029a84d001240
def v1123 : W := 0xffffffff01ffc7d6adfb6f00db43
def v1124 : W := 0xfffff8ff01ffc7edffa86f00db43
def v1125 : W := 0xc07ff8f8000000c229ba58000000
def v1126 : W := 0xc07ff8f8000000c12ba858000000
def v1127 : W := 0xc07ff8f8000000c029acd8000000
def v1128 : W := 0xc07ff8f8018007c029a848000000
def v1129 : W := 0xc07ff8f8000000e879acc8000000
def v1130 : W := 0xc07ff8f8000000e16bacd8000000
def v1131 : W := 0xc07ff8f8000000d029e948000000
def v1132 : W := 0xc07ff8f8000000e97ba848000000
def v1133 : W := 0xc07ff8f8000fc0c029a848000240
def v1134 : W := 0xc07ff8f8000e07c029a848004801
def v1135 : W := 0xc07ff8f8000e00c029a848004a41
def v1136 : W := 0xc07ff8f8007000c029a848005801
def v1137 : W := 0xc07ff8fb0001c0c029a84d000240
def v1138 : W := 0xc07ff8f801ffc7c02da86a00db43
def v1139 : W := 0xc07ff8f801f007e879acc8a16825
def v1140 : W := 0xc07ff8f801f007c029a848004801
def v1141 : W := 0xc07ff8fb0001c0c029a848000000
def v1142 : W := 0xc07ff8fc007000c029a84d001000
def v1143 : W := 0xc07ff8fc000e00c029a84d000240
def v1144 : W := 0xc07ff8fc000e00c029a848000000
def v1145 : W := 0xc07ff8fc007e00c029a848004801
def v1146 : W := 0xc07ff8ff007fc0c029a84d005a41
def v1147 : W := 0xc07ff8fc01fe07e97bacd8a16825
def v1148 : W := 0xc07ff8fc01f000c029a848000000
def v1149 : W := 0xfffffffff1ffffffffffffe1ff6f
def v1150 : W := 0xc07ff8fc01fe07c029a84d005a41
def v1151 : W := 0xc07ff8fcf1fe3fc029a848e16c2d
def v1152 : W := 0xc07ff8fc01ffc7c029a868004b43
def v1153 : W := 0xc07ff8ff000000c029a84d000000
def v1154 : W := 0xffffffffffffffffffffff5adfdb
def v1155 : W := 0xc07ff8ff000fc0e97bacdd000240
def v1156 : W := 0xc07ff8ff01ffc7c00d2827009342
def v1157 : W := 0xc07ff8ff01ffc70024a86a00cb43
def v1158 : W := 0xc07ff8ff01ffc7002d806a00d903
def v1159 : W := 0xc07ff8ff01ffc7c024a86700cb43
def v1160 : W := 0xc07ff8ff01ffc7c02d806700d903
def v1161 : W := 0xc3fff8f8000000c6a9ba48000000
def v1162 : W := 0xc07ffff8000ff8d229fb484806d8
def v1163 : W := 0xc07ffff8000000d029edc8000000
def v1164 : W := 0xc07fff0701fff8d20d7b074896d8
def v1165 : W := 0xc07ff8fffe0ff8c029a84d5a06d8
def v1166 : W := 0xc07ff8ff01ffc7c02da86a00c903
def v1167 : W := 0xc07ffff8000000c229bed8000000
def v1168 : W := 0xc07ffff8000000fb7bffd8000000
def v1169 : W := 0xc07ffff8000000d229fb48000000
def v1170 : W := 0xc07ffff8000e3fd029edc8404c2d
def v1171 : W := 0xc3bff838000000c7abba58000000
def v1172 : W := 0xc387f838000000c78b3a18000000
def v1173 : W := 0xc07fffff000ff8d229ffdd4806d8
def v1174 : W := 0xc07ffffc01fe3fd229ffd8404c2d
def v1175 : W := 0xc387f83f000fc0c78b3a1d000240
def v1176 : W := 0xc3fff8f8000000c32bba58000000
def v1177 : W := 0xc3ff1838000000c78b3a18000000
def v1178 : W := 0xc3bff83c007e00c7abba5d005a41
def v1179 : W := 0xc3fff8f8000000c5aba848000000
def v1180 : W := 0xdc7ff8f8000000d839e948000000
def v1181 : W := 0xc3fff8ff0e0fc0c7abba5d1a02d0
def v1182 : W := 0xc3fff8fb0e01c0c6a9ba4d1a02d0
def v1183 : W := 0xc3fff8f8000000effbbed8000000
def v1184 : W := 0xc3fff8fc01fe07c7abba58004801
def v1185 : W := 0xdc7ff8f8000000ccb9a848000000
def v1186 : W := 0xdc3ff838000000dcb9e948000000
def v1187 : W := 0xc3fffff8000000d7abffd8000000
def v1188 : W := 0xdc7ff8f8000000d4a9e948000000
def v1189 : W := 0xdc7ff8fc707e00d839e948606c09
def v1190 : W := 0xdc7ff8fc700e00d4a9e94d520648
def v1191 : W := 0xdc7ff8f8000000fdfbedd8000000
def v1192 : W := 0xdc7ff8fc707000ccb9a84d323000
def v1193 : W := 0xdc7ffff8000000deb9ffd8000000
def v1194 : W := 0xdc7ff8ff700fc0dcb9e94d520648
def v1195 : W := 0xdc7ff8fc71fe07dcb9e948606c09
def v1196 : W := 0xdf87f838000000d78b7b18000000
def v1197 : W := 0xe07ffff881803fe069acc8810024
def v1198 : W := 0xdfb800077e7000cc990005323000
def v1199 : W := 0xdfbf1838000000cf9b3a18000000
def v1200 : W := 0xdfbf183c707000cf9b3a1d323000
def v1201 : W := 0xdfff00077ff000cd9f000736b000
def v1202 : W := 0xdfbff83f7e0fc0dfbbfb5d5a06d8
def v1203 : W := 0xdfbff83c707e00dfbbfb58606c09
def v1204 : W := 0xdfbffff8000000dfbbffd8000000
def v1205 : W := 0xdffff8f8000000fffbffd8000000
def v1206 : W := 0xdffff8f8000000dfbbfb58000000
def v1207 : W := 0xdfff00077ff000eddf0007b7b000
def v1208 : W := 0xe07ffff8000000e069acc8000000
def v1209 : W := 0xe3fffff8000000eb7bbed8000000
def v1210 : W := 0xe3fff8f8000000e16ba848000000
def v1211 : W := 0xe3c7ffff000fc0e3423e95000240
def v1212 : W := 0xe3c7fff8000000e3423e90000000
def v1213 : W := 0xe380ff078fffffc2043a278ddbf7
def v1214 : W := 0xe3ff1ff8000000e34b1690000000
def v1215 : W := 0xe3fffff8000000c229ba48000000
def v1216 : W := 0xe3fffff8000000236296d0000000
def v1217 : W := 0xe3fffff8000000e7ebbed8000000
def v1218 : W := 0xe3fffffc01fe07236296d0004801
def v1219 : W := 0xe3fffffb8e01f8c229ba48080090
def v1220 : W := 0xe3fffff88e0038e36bbed88d00b4
def v1221 : W := 0xe3fffff8000000f36bffd8000000
def v1222 : W := 0xe3fffffc007e00e36bbedd005a41
def v1223 : W := 0xe3ffffff8e0ff8e36bbedd0802d0
def v1224 : W := 0xe3fffffc81fe3fe36bbed8814825
def v1225 : W := 0xfc00ff07f1ffffd0046927e1ff6f
def v1226 : W := 0xdf87f83c700e00d78b7b1d520648
def v1227 : W := 0xfc7ffffc707e00f879edcd607e49
def v1228 : W := 0xfc7ffff80000003870c5c0000000
def v1229 : W := 0xfc7ff8fcf1f000e879a848a12000
def v1230 : W := 0xfc7ff8f8000000e879a848000000
def v1231 : W := 0xfc7ffff8000000d029e948000000
def v1232 : W := 0xfc7ffff8000000fcf9edc8000000
def v1233 : W := 0xfc7ffff8000000fa79ffd8000000
def v1234 : W := 0xfc7ffff8000000f97bedd8000000
def v1235 : W := 0xfc7ffff8f00038f879edc8e1242c
def v1236 : W := 0xfc7ffffcf1fe3ff97bedd8e16c2d
def v1237 : W := 0xfc7ffffcf00e38d029e948400408
def v1238 : W := 0xfc7ffffcf1fe3ff879edcde17e6d
def v1239 : W := 0xfc7ffffcf1fe3ffcf9edc8e16c2d
def v1240 : W := 0xfc7ffffcf1fe3ffa79ffd8e16c2d
def v1241 : W := 0xff801f07fff1ffc6841227bfb1b6
def v1242 : W := 0xff800007ff81ffc48400279f81b6
def v1243 : W := 0xff800007ffffc7c484002712db43
def v1244 : W := 0xff80f8fffe0fc7c4a0a86d124b43
def v1245 : W := 0xff80f807fe0fc0c4802805120240
def v1246 : W := 0xff80e707fe0e38d4804105520408
def v1247 : W := 0xff80f807ffffc7c4842827b7fb43
def v1248 : W := 0xff80ff07fe0ff8c6803a051a02d0
def v1249 : W := 0xff80ff07fe0000d6807b05120000
def v1250 : W := 0xff80ff038e01f8d6807b00080090
def v1251 : W := 0xff80ff030e01c0d6807b051a02d0
def v1252 : W := 0xff80ff038f81ffd6847b228d81b6
def v1253 : W := 0xff80ff07000fc0d6807b05000240
def v1254 : W := 0xff80ff0701ffc7d6847b2700db43
def v1255 : W := 0xfffffffffe0ff8fffbffd8480498
def v1256 : W := 0xff80ff07fe0ff812007b004806d8
def v1257 : W := 0xff80ff07fe0ff8168053005a0498
def v1258 : W := 0xff80ff07ff8ffff7c67fb7df87fe
def v1259 : W := 0xff80ff07fe0ff8d68053055a0498
def v1260 : W := 0xff80ff07fe0ff8d4806905520648
def v1261 : W := 0xff80ff07fe0ff8d2007b054806d8
def v1262 : W := 0xff80ff07ff8fffd6847b275a87da
def v1263 : W := 0xff80ff07fe0ff8d6847b275e87da
def v1264 : W := 0xff80ff07fe0ff8d6847b275a97da
def v1265 : W := 0xff80ff07ffffffd6847b27ffb7fe
def v1266 : W := 0xff80ff07ffffffd6847b27dfdfff
def v1267 : W := 0xff80ff07ffffff12045322ededbf
def v1268 : W := 0xff80ff07ffffffd6847b27fbffff
def v1269 : W := 0xff871838000000c78b3a18000000
def v1270 : W := 0xff80ff07ffffffd6847b27ffffdb
def v1271 : W := 0xff80ff07ffffffd6847b27ffefff
def v1272 : W := 0xff87183ffe0000c78b3a1d120000
def v1273 : W := 0xff80ff00000ff8d6807b004806d8
def v1274 : W := 0xffbf0007fe7000cd9f000736b000
def v1275 : W := 0xff87fffffe0ff8d7abffdd5a06d8
def v1276 : W := 0xff87ff38000000ffdb7f98000000
def v1277 : W := 0xff87ff38000000d7827b10000000
def v1278 : W := 0xff87ff3cf00e38d78b7b18400408
def v1279 : W := 0xff87ff3ffe0ff8ffdb7f9d5a06d8
def v1280 : W := 0xff87ff3ffe0ff8d7827b155a06d8
def v1281 : W := 0xff87fff8000000d7abffd8000000
def v1282 : W := 0xffb80007fe7000cc900005322000
def v1283 : W := 0xffb80007fe7000c4890005121000
def v1284 : W := 0xffb80007fe7000eddb0005b73000
def v1285 : W := 0xfffffffffe7000fffbffdd323000
def v1286 : W := 0xffb8ff07ffffffd6adfb6f5adfdb
def v1287 : W := 0xffc0ffc7ff8ffff6c47fa7df87fe
def v1288 : W := 0xffbfff38000000fffbffd8000000
def v1289 : W := 0xffbfff38000000dfbbfb58000000
def v1290 : W := 0xffbf0007fe7000eddf0007b7b000
def v1291 : W := 0xffbfff3ffe0ff8dfbbfb5d5a06d8
def v1292 : W := 0xffc7fff800000033425790000000
def v1293 : W := 0xffc71ffffe0000e7c21695120000
def v1294 : W := 0xffc71ff8000000e7c21690000000
def v1295 : W := 0xffc7fff8000000d6807b00000000
def v1296 : W := 0xffc7fffc700e00f7c27f95520648
def v1297 : W := 0xffc7fff8000000ffd27f90000000
def v1298 : W := 0xffc7fff8000000f7e2ffd8000000
def v1299 : W := 0xffc7fff8000000f7cb7f98000000
def v1300 : W := 0xffc7fff8fe0038f7c27f90df04bc
def v1301 : W := 0xffc7fffcf00e3833425790400408
def v1302 : W := 0xfffffffffff000fffbffddb32000
def v1303 : W := 0xfff80007fff00028500000a12000
def v1304 : W := 0xffc7fffffe0ff8ffd27f955a06d8
def v1305 : W := 0xffc7fffffe0ff8f7e2ffdd5a06d8
def v1306 : W := 0xffc7fffffe0ff8f7cb7f9d5a06d8
def v1307 : W := 0xfff80007fff000c4800005120000
def v1308 : W := 0xfff8ffc7ffffff3a74d7e2ededbf
def v1309 : W := 0xfff80007fff000ecd90005b33000
def v1310 : W := 0xfff80007fff000edd20005b72000
def v1311 : W := 0xfff8ffc7fffffffef4ffe7ffefff
def v1312 : W := 0xfff8ffc7fffffffef4ffe7fbffff
def v1313 : W := 0xfff8ffc7ffffffd6a4fb675adfdb
def v1314 : W := 0xffff0004f1f000eddb0000a12000
def v1315 : W := 0xfffffffffffe3fffffffdff7fc2d
def v1316 : W := 0xffff0007fe0000eddb0005120000
def v1317 : W := 0xfffffffffffff8ffffffdfffb6d8
def v1318 : W := 0xffc7fffffe0ff8f7c27f95df06fc
def v1319 : W := 0xff87ff38000000d6897b08000000
def v1320 : W := 0xffff0007fff000eddf0002a5a000
def v1321 : W := 0xffff0007fff000cc9d000732b000
def v1322 : W := 0xffff0007fff0002dd60002b7a000
def v1323 : W := 0xffff0007fff000295f0002a5b000
def v1324 : W := 0xffff0007fff000c58f0007169000
def v1325 : W := 0xffff0007fff000ecdd0007b3b000
def v1326 : W := 0xffff0007fff000e95f0007a5b000
def v1327 : W := 0xffff0007fff000e5cf0007979000
def v1328 : W := 0xffff0007fff000edd60007b7a000
def v1329 : W := 0xffff1838000000eddb2808000000
def v1330 : W := 0xffff00f8000000edfb8048000000
def v1331 : W := 0xffff0007fff000eddf0007129000
def v1332 : W := 0xffff00f8000000eddb0490000000
def v1333 : W := 0xffff00fffe0000edfb84dd120000
def v1334 : W := 0xffff00fcf1f007edfb84d8a16825
def v1335 : W := 0xffff07f8000000fffbd7d8000000
def v1336 : W := 0xffff18f8000000eddb0000000000
def v1337 : W := 0xffff183cf1f000efdb3a18a12000
def v1338 : W := 0xffff1838000000efdb1210000000
def v1339 : W := 0xffff183ffe01c0efdb3a1d1a02d0
def v1340 : W := 0xffff1ff80000002b521690000000
def v1341 : W := 0xffff1f38000000ffdb7f98000000
def v1342 : W := 0xffff18f8000000effbbed8000000
def v1343 : W := 0xffffe7fcf1fe3ffdfbc5d8e16c2d
def v1344 : W := 0xffff1ff8fe0038efdb1690bf20b4
def v1345 : W := 0xffff1ff8000000ffdb5790000000
def v1346 : W := 0xffff1ff8000000effb96d8000000
def v1347 : W := 0xffff1ffc707000efdb1695323000
def v1348 : W := 0xffffe0f8000000fdfbedd8000000
def v1349 : W := 0xffff1ffffe01f8efdb16951a0090
def v1350 : W := 0xffff1ffcf1f03fefdb1690a12024
def v1351 : W := 0xffffe7f8000000fdfbc5d8000000
def v1352 : W := 0xfffff8f8000000effbba58000000
def v1353 : W := 0xfffff8f8000000c4a9a848000000
def v1354 : W := 0xfffff838000000fffbfb58000000
def v1355 : W := 0xfffff8f8000000edfbacd8000000
def v1356 : W := 0xfffff8fc707e00edfba84d327a41
def v1357 : W := 0xfffff8f8fe0000edfba848b72000
def v1358 : W := 0xfffff8f8000000fdfbe948000000
def v1359 : W := 0xfffff8fcf1fe07edfba848a16801
def v1360 : W := 0xfffffff8000000d7abfb58000000
def v1361 : W := 0xfffffff80000003b72ffd8000000
def v1362 : W := 0xffffff3ffe0ff8ffdb7b1d5a06d8
def v1363 : W := 0xffffff38000000ffdb7b18000000
def v1364 : W := 0xfffff8fffe0fc0edfba84d120240
def v1365 : W := 0xfffffff80000003ff2d7d0000000
def v1366 : W := 0xfffffff80000003b7bd7d8000000
def v1367 : W := 0xfffffff8000000d6a9ffd8000000
def v1368 : W := 0xfffffff8000000fdfbedc8000000
def v1369 : W := 0xfffffff8000000f7ebffd8000000
def v1370 : W := 0xfffffff8000000effbbed8000000
def v1371 : W := 0xfffffff8000000deb9fb48000000
def v1372 : W := 0xfffffff8000000fb7bffd8000000
def v1373 : W := 0xfffffff8000000fff2ffd0000000
def v1374 : W := 0xfffffff8000000ffdb7f90000000
def v1375 : W := 0xfffffff8000000fef9ffc8000000
def v1376 : W := 0xfffffff8000000fffbd7d0000000
def v1377 : W := 0xffff1ff8000000efdb3e98000000
def v1378 : W := 0xfffffff8000038fffbffd840042c
def v1379 : W := 0xfffffff8000000fffbffdd001240
def v1380 : W := 0xfffffff8000000fffbffd8a12024
def v1381 : W := 0xfffffff8000000fffbffd8850024
def v1382 : W := 0xfffffff8000000fffbffd8a52000
def v1383 : W := 0xfffffff8000007fffbffd8004825
def v1384 : W := 0xfffffff8000000fffbffdd121000
def v1385 : W := 0xfffffff8000000fffbffdd120240
def v1386 : W := 0xfffffff8000038fffbffd80800b4
def v1387 : W := 0xfffffff8000e00fffbffd8004a41
def v1388 : W := 0xfffffff80001c0fffbffd80802d0
def v1389 : W := 0xfffffff800003ffffbffd8000024
def v1390 : W := 0xfffffff8000038fffbffd8480498
def v1391 : W := 0xfffffff80001f8fffbffd8080090
def v1392 : W := 0xfffffff8000e07fffbffd8004801
def v1393 : W := 0xfffffff8000e00fffbffd8404c09
def v1394 : W := 0xfffffff8000e00fffbffd8400648
def v1395 : W := 0xfffffff8000e38fffbffd8400408
def v1396 : W := 0xfffffff801f007fffbffd8004801
def v1397 : W := 0xfffffff8007000fffbffd8203000
def v1398 : W := 0xfffffff8000fc0fffbffd8000240
def v1399 : W := 0xfffffff8007000fffbffd8005801
def v1400 : W := 0xfffffff8018007fffbffd8810024
def v1401 : W := 0xfffffff8018007fffbffd8000000
def v1402 : W := 0xfffffff8007000fffbffd8206801
def v1403 : W := 0xfffffff801f000fffbffd8a12000
def v1404 : W := 0xfffffff80e0000fffbffd81a0090
def v1405 : W := 0xfffffff80e0000fffbffd80c0090
def v1406 : W := 0xfffffff801fe3ffffbffd8e16c2d
def v1407 : W := 0xfffffff80e0000fffbffd8160000
def v1408 : W := 0xfffffff8700000fffbffd8602408
def v1409 : W := 0xfffffff8700000fffbffd8520408
def v1410 : W := 0xfffffff8700000fffbffd8322000
def v1411 : W := 0xfffffff8800038fffbffd8000000
def v1412 : W := 0xfffffff8fe0038fffbffd8bf20b4
def v1413 : W := 0xfffffff8f00038fffbffd8400408
def v1414 : W := 0xfffffff88e0000fffbffd8850000
def v1415 : W := 0xfffffff8818e3ffffbffd8c14c2d
def v1416 : W := 0xfffffff8818000fffbffd8810000
def v1417 : W := 0xfffffff881f03ffffbffd8a16825
def v1418 : W := 0xfffffff88f803ffffbffd88d00b4
def v1419 : W := 0xfffffff88e0038fffbffd8080090
def v1420 : W := 0xfffffff8f00000fffbffd8a12000
def v1421 : W := 0xfffffff8fe0000fffbffd8120000
def v1422 : W := 0xfffffff8f1803ffffbffd8e1242c
def v1423 : W := 0xfffffff8f00e3ffffbffd8e16c2d
def v1424 : W := 0xfffffff8f1f03ffffbffd8e16c2d
def v1425 : W := 0xfffffff8fe0038d6a9fb485a0498
def v1426 : W := 0xfffffff8fe00383b72d7d0ed24bc
def v1427 : W := 0xfffffffb0e01c0fffbffd8080090
def v1428 : W := 0xfffffff8fe0038fffbffd8ff2498
def v1429 : W := 0xfffffff8fe0038fffbffd8f7242c
def v1430 : W := 0xfffffff8fe0038fffbffd8df04bc
def v1431 : W := 0xfffffff8fe0038fffbffd8fb24bc
def v1432 : W := 0xfffffffb0001c0fffbffdd000240
def v1433 : W := 0xfffffffb0001c0fffbffd8000000
def v1434 : W := 0xfffffff8fe0ff8fffbffd85a06d8
def v1435 : W := 0xfffffffb0e0000fffbffdd120000
def v1436 : W := 0xfffffffb8e01f8fffbffd88d00b4
def v1437 : W := 0xfffffffb8e0000fffbffd8000000
def v1438 : W := 0xfffffffb0e0ff8fffbffdd5a06d8
def v1439 : W := 0xfffffffb8e0ff8fffbffd84806d8
def v1440 : W := 0xfffffffb8e01f8fffbffdd1a02d0
def v1441 : W := 0xfffffffb8f81fffffbffd88900b4
def v1442 : W := 0xfffffff8800038fffbffd8810024
def v1443 : W := 0xfffffff8000000fffbfb48000000
def v1444 : W := 0xfffffffc01fe07fffbffdd005a41
def v1445 : W := 0xfffffffc007e00fffbffd8004801
def v1446 : W := 0xfffffffc000e00fffbffdd000240
def v1447 : W := 0xfffffffc000e00fffbffd8000000
def v1448 : W := 0xfffffffbfe01f8fffbffdd5a06d8
def v1449 : W := 0xfffffffc007000fffbffdd001000
def v1450 : W := 0xfffffffc01f000fffbffd8000000
def v1451 : W := 0xfffffffc01fe07fffbffd8a16825
def v1452 : W := 0xfffffffc700ff8fffbffdd5a06d8
def v1453 : W := 0xfffffffc700e00fffbffd8400408
def v1454 : W := 0xfffffffc700000fffbffdd120000
def v1455 : W := 0xfffffffc01fe3ffffbffd8404c2d
def v1456 : W := 0xfffffffc707e003b72d7d0606c09
def v1457 : W := 0xfffffffc707000fffbffd8202000
def v1458 : W := 0xfffffffc707e00d6a9fb4d525e49
def v1459 : W := 0xfffffffc81fe3ffffbffd8814825
def v1460 : W := 0xfffffffc707e00fffbffdd726e49
def v1461 : W := 0xfffffffc707e00fffbffdd607e49
def v1462 : W := 0xfffffffc707e00fffbffdd525e49
def v1463 : W := 0xfffffffc707e00fffbffdd327a41
def v1464 : W := 0xfffffffc707e00fffbffdd723648
def v1465 : W := 0xfffffffc71fe07fffbffd8606c09
def v1466 : W := 0xfffffffc707e3ffffbffd8606c2d
def v1467 : W := 0xfffffffc707e00fffbffdd727c09
def v1468 : W := 0xfffffffc71fe07fffbffd8e16c2d
def v1469 : W := 0xfffffffcf00e3ffffbffd8404c2d
def v1470 : W := 0xfffffffcf00e38fffbffd8e1242c
def v1471 : W := 0xfffffffcf00000fffbffd8000000
def v1472 : W := 0xfffffffcf00e38fffbffdd520648
def v1473 : W := 0xfffffffcf07e38fffbffd8e16c2d
def v1474 : W := 0xfffffffcf07e38fffbffd8606c09
def v1475 : W := 0xfffffffcf00ff8fffbffd84806d8
def v1476 : W := 0xfffffffcf18e3ffffbffd8c1042c
def v1477 : W := 0xfffffffcf1fe3ffffbffdde17e6d
def v1478 : W := 0xfffffffcf1fe3f3b7bd7d8e16c2d
def v1479 : W := 0xfffffffcf1fe00fffbffd8e16c09
def v1480 : W := 0xfffffffcf1f038fffbffd8e1242c
def v1481 : W := 0xfffffffcf1f007fffbffd8a16825
def v1482 : W := 0xfffffffcf1f000fffbffddb33000
def v1483 : W := 0xfffffffcf1f03ffffbffd8a12024
def v1484 : W := 0xfffffffcf1fe38fffbffd8e12408
def v1485 : W := 0xfffffffcf1fe07fffbffd8a16801
def v1486 : W := 0xfffffffcf1fe3f3b72ffd8e16c2d
def v1487 : W := 0xfffffffcf1fe3ffef9ffc8e16c2d
def v1488 : W := 0xfffffffcf1fe3ffb7bffd8e16c2d
def v1489 : W := 0xfffffffcf1fe3fd6a9fb48404c09
def v1490 : W := 0xfffffffcf1fe3f3ff2d7d0e16c2d
def v1491 : W := 0xfffffffcf1fe3ffdfbedc8e16c2d
def v1492 : W := 0xfffffffcf1fe3ffffbd7d0e16c2d
def v1493 : W := 0xfffffffcf1fe3ffff2ffd0e16c2d
def v1494 : W := 0xfffffffcfffe3ffffbffd8f76c2d
def v1495 : W := 0xfffffffcfe0e38fffbffdd5a06d8
def v1496 : W := 0xfffffffcf1fffffffbffd8e96efd
def v1497 : W := 0xfffffffcf1fe3ffffbffddf37c2d
def v1498 : W := 0xfffffffcf1fe3ffffbffddf36e6d
def v1499 : W := 0xfffffffcfe0e38fffbffd85a0498
def v1500 : W := 0xfffffffcfffe3f3b72d7d0ed6cbd
def v1501 : W := 0xfffffffcfffe3ffffbffd8ed6cbd
def v1502 : W := 0xffffffff007fc0fffbffdd005a41
def v1503 : W := 0xffffffff000000fffbffdd000000
def v1504 : W := 0xfffffffcfffe3ffffbffd8fb6cbd
def v1505 : W := 0xffffffff000ff8fffbffdd4806d8
def v1506 : W := 0xffffffff700fc0fffbffdd520648
def v1507 : W := 0xffffffff0e0fc0fffbffdd1a02d0
def v1508 : W := 0xffffffff01ffc7fffbffdd004a41
def v1509 : W := 0xffffffff7e0fc0fffbffdd5a06d8
def v1510 : W := 0xfffffffffe0ff8fffbfb4d5a06d8
def v1511 : W := 0xfffffffffe0fc0fffbffdd120240
def v1512 : W := 0xfffffffffe0038fffbffdd5a0498
def v1513 : W := 0xfffffffff1fffffffbffdde16e6d
def v1514 : W := 0xfffffffff00ff8fffbffdd400648
def v1515 : W := 0xfffffffffe0000fffbffddb72000
def v1516 : W := 0xfffffffffe0e00fffbffdd520648
def v1517 : W := 0xfffffffffe01f8fffbffdd1a0090
def v1518 : W := 0xfffffffffe01c0fffbffdd1a02d0
def v1519 : W := 0xfffffffffe0e38fffbffdd520408
def v1520 : W := 0xfffffffffe0ff8deb9fb4d5a06d8
def v1521 : W := 0xfffffffffe0ff8d6a9ffdd5a06d8
def v1522 : W := 0xfffffffffe0ff83b72d7d0480498
def v1523 : W := 0xfffffffffe0ff8d7abfb5d5a06d8
def v1524 : W := 0xfffffffffe0ff8ffdb7f955a06d8
def v1525 : W := 0xfffffffffe0ff8fef9ffcd5a06d8
def v1526 : W := 0xfffffffffe0ff8f7ebffdd5a06d8
def v1527 : W := 0xfffffffffe0ff8fff2ffd55a06d8
def v1528 : W := 0xfffffffffe7ff8fffbffdd7a36d8
def v1529 : W := 0xfffffffffe0ff8fffbffddff26d8
def v1530 : W := 0xfffffffffe0ff8fffbffdddf06fc
def v1531 : W := 0xfffffffffe0ff8fffbffddfb26fc
def v1532 : W := 0xfffffffffe7ff8d6a9fb4d5a5ed9
def v1533 : W := 0xfffffffffe0ffffffbffdd5a4efd
def v1534 : W := 0xfffffffffe7ff8fffbffdd5a5ed9
def v1535 : W := 0xfffffffffffff8fffbffddfb26d8
def v1536 : W := 0xffffffffff8ffffffbffdddb06fc
def v1537 : W := 0xfffffffffe7ff8fffbffdd7a6ed9
def v1538 : W := 0xfffffffffffe3ffffbffddf36c2d
def v1539 : W := 0xfffffffffffffffef9ffcdfb6efd
def v1540 : W := 0xfffffffffffffffff2ffd5fb6efd
def v1541 : W := 0xffff00c7fff007eddf0487b7b024
def v1542 : W := 0xffff0007fff000eddf0497b7b024
def v1543 : W := 0xffff0007fff000eddf0487b7b024
def v1544 : W := 0xfffffffffffffffffbffdd5a4ed9
def v1545 : W := 0xffff0007fff000eddf280fb7b240
def v1546 : W := 0xffff0007fff000eddf2807b7b240
def v1547 : W := 0xffff003ffff000eddf0037b7b102
def v1548 : W := 0xffff003ffff000eddf002fb7b102
def v1549 : W := 0xffff00c7fff007eddf0007b7b000
def v1550 : W := 0xffff00fffff007eddf0027b7b102
def v1551 : W := 0xffff0707fff038eddf0487b7b024
def v1552 : W := 0xffff0707fff038eddf0007b7b000
def v1553 : W := 0xffff1807fff1c0eddf0007b7b000
def v1554 : W := 0xffff07fffff03feddf04b7b7b126
def v1555 : W := 0xffff1807fff1c0eddf2807b7b240
def v1556 : W := 0xfffffffffffffffffbffd8e96cbd
def v1557 : W := 0xffffffff8e0ff8fffbffdd0802d0
def v1558 : W := 0xfffff8ffffffc7eddf2827b7b342
def v1559 : W := 0xffff18fffff1c7eddf282fb7b342
def v1560 : W := 0xffff18fffff1c7eddf04b7b7b126
def v1561 : W := 0xffffe007fffe00eddf2807b7b240
def v1562 : W := 0xffffe007fffe00eddf0007b7b000
def v1563 : W := 0xffff1ffffff1ffeddf04a7b7b126
def v1564 : W := 0xfffff83fffffc0eddf282fb7b342
def v1565 : W := 0xff80ff07fffff8d6847b07ffb6d8
def v1566 : W := 0xff80ff07fe0ff8d6897b0d5a16d8
def v1567 : W := 0xff80ff07fe0ff8d6897b055a16d8
def v1568 : W := 0xff80ff07ffffffd6807b05fb6efd
def v1569 : W := 0xffc0ffc7ff8fffd6807b055a06d8
def v1570 : W := 0xffb8ff07fe7ff8d6897b055a16d8
def v1571 : W := 0xfffff8ff01ffc7c4ada86f00db43
def v1572 : W := 0xc3fff8ff0fffc7c4ada86f12db43
def v1573 : W := 0xfff8ff07fffff8d6807b055a06d8
def v1574 : W := 0xc07ff8ff0fffc7c02da86f16db43
def v1575 : W := 0xc07ff8ff01ffc7c4ada86f12db43
def v1576 : W := 0xc07ff8ffffffc7c02da86f12db43
def v1577 : W := 0xe3fff8ff8fffc7c02da86f00db43
def v1578 : W := 0xe07fffff81ffffc02da86f00db43
def v1579 : W := 0xdc7ff8ff71ffc7c4ada86f12db43
def v1580 : W := 0xfc7ff8fff1ffc7c02da86f00db43
def v1581 : W := 0xbc78e7c4f1fe3f3972c5c0e56c2d
def v1582 : W := 0xbc78e7c7fffe3f3874c5c7f7fc2d
def v1583 : W := 0xbc78e7c4f1fe3f3972c5d0e56c2d
def v1584 : W := 0xbc78e7c7ffffff3870c5c5fb6efd
def v1585 : W := 0x63ff1ffb8ff1ff2b5616b2ada1b6
def v1586 : W := 0xfc78ffc7f1ffff3870c5c0e16c2d
def v1587 : W := 0xbff8e7c4fffe3f3972c5c0e56c2d
def v1588 : W := 0xfff8e7c7fffe3f3870c5c0e16c2d
def v1589 : W := 0x63c71ffb8ff1ff234616b2adb1b6
def v1590 : W := 0x63c71ffb8f81ff2b5616b2ada1b6
def v1591 : W := 0x63c71ffffff1ff234616b2ada1b6
def v1592 : W := 0xffb8ff07fe7ff8d6a9fb4d5a5ed9
def v1593 : W := 0xdc7ff8ff71ffc7d4ade96f52df4b
def v1594 : W := 0x7fc71ffbff81ff2b5616b2ada1b6
def v1595 : W := 0x9c38e004707e00dcb9e94d727e49
def v1596 : W := 0x9c38e004707e00dcb9e94d525e49
def v1597 : W := 0xe3ff1fff8ff1ff234616b28d81b6
def v1598 : W := 0xe3c7ffff8f8fff234616b28d81b6
def v1599 : W := 0xffc71fffff81ff234616b28d81b6
def v1600 : W := 0xffff1ffb8f81ff2b5616b28d81b6
def v1601 : W := 0xffff183ffff1c0eddf0027b7b102
def v1602 : W := 0xfffffffbfe01f8fffbffd85a0498
def v1603 : W := 0xfc78ffc7f1fffff874ede7e1ff6f
def v1604 : W := 0x0
def v1605 : W := 0x28500480a12024
def v1606 : W := 0x21420490850024
def v1607 : W := 0x29520000a52000
def v1608 : W := 0xc4802805120240
def v1609 : W := 0xc009280d001240
def v1610 : W := 0xc4890005121000
def v1611 : W := 0xe3f00000000404c2d
def v1612 : W := 0xff8000000004806d8
def v1613 : W := 0xfe000000000000b72000
def v1614 : W := 0xf0003800000000e1242c
def v1615 : W := 0xfe0038000000005a0498
def v1616 : W := 0x4700e0000000005520648
def v1617 : W := 0x4f1f00000000000a12000
def v1618 : W := 0x4707e0000000000606c09
def v1619 : W := 0x470700000000005323000
def v1620 : W := 0x4f00e3800000000400408
def v1621 : W := 0x7fe000000000005120000
def v1622 : W := 0x7fffe3f00040007f7fc2d
def v1623 : W := 0x7ffffff00000005fb6efd
def v1624 : W := 0x7fffff800040007ffb6d8
def v1625 : W := 0xc0000007002084c0004825
def v1626 : W := 0xf800000700208068004903
def v1627 : W := 0xf8000007000004b0000126
def v1628 : W := 0x700000038020016900800b4
def v1629 : W := 0x70000000012005790000000
def v1630 : W := 0x18380001c002001230080192
def v1631 : W := 0x7c000003f00000480000024
def v1632 : W := 0x70000003812005300480498
def v1633 : W := 0x18000001c002003a000802d0
def v1634 : W := 0x18380001c000002828000342
def v1635 : W := 0x1f000001f802001200080090
def v1636 : W := 0x18f80001c700000020000102
def v1637 : W := 0x7000000381000458040042c
def v1638 : W := 0xe0c0000e0700208040004801
def v1639 : W := 0xe000000e000020a848004a41
def v1640 : W := 0xe0000000001020e948000000
def v1641 : W := 0xe000000e001020c140404c09
def v1642 : W := 0xe000000e0010006900400648
def v1643 : W := 0xe7c00000001020c5c0000000
def v1644 : W := 0xe700000e3810004100400408
def v1645 : W := 0xf800000fc000002800000240
def v1646 : W := 0xff0000000012007b00000000
def v1647 : W := 0xfff8000fff0220bef8084bf7
def v1648 : W := 0xfff8000fc71220fff8004b43
def v1649 : W := 0xfff80001ff1220fff80801b6
def v1650 : W := 0xfff8000fff12007fb04807fe
def v1651 : W := 0xfff8000fff1020ede8404f6f
def v1652 : W := 0x70038000000000d002a009102
def v1653 : W := 0x70000000000010f0002049000
def v1654 : W := 0x7003800000001060032048102
def v1655 : W := 0x4000c001800720400480810024
def v1656 : W := 0x38000000700008308040206801
def v1657 : W := 0x38000000700008190000203000
def v1658 : W := 0x4000c001800700000000000000
def v1659 : W := 0x47000001800021460002858000
def v1660 : W := 0x4700f801800700040022008102
def v1661 : W := 0x78000001f00028500000a12000
def v1662 : W := 0x7800c001f00700208040004801
def v1663 : W := 0x78e7c001fe3f3870c5c0e16c2d
def v1664 : W := 0x7f0007fff000295f0007b7b000
def v1665 : W := 0x7f00f801f007216f84fa85d927
def v1666 : W := 0x7f00f801f007287d84eaa1f927
def v1667 : W := 0x7f00f801f007297f806aa5f903
def v1668 : W := 0x1c0000000000001c904100000000
def v1669 : W := 0x38000000e0000030212100c0090
def v1670 : W := 0x38000000e0000068012001a0090
def v1671 : W := 0x38000000e000005820000160000
def v1672 : W := 0x2000070080003800000000000000
def v1673 : W := 0x1c00000070000014804100520408
def v1674 : W := 0x1c0000007000000c900000322000
def v1675 : W := 0x1c00000070000018104100602408
def v1676 : W := 0x2040000081800020400000810000
def v1677 : W := 0x2000070080003820400480810024
def v1678 : W := 0x204707f881803f214604b2858126
def v1679 : W := 0x238000008e000021420000850000
def v1680 : W := 0x207807c081f03f287084c0a16825
def v1681 : W := 0x238007008e003802001200080090
def v1682 : W := 0x3c000000f0000028500000a12000
def v1683 : W := 0x23c007c08f803f234216908d00b4
def v1684 : W := 0x23801ff88e01ff234216b08d01b6
def v1685 : W := 0x23c707f88f803f234616b28d81b6
def v1686 : W := 0x3c000700f0003810004100400408
def v1687 : W := 0x3c00070000000038504580000000
def v1688 : W := 0x3f800000fe000004800000120000
def v1689 : W := 0x3c4007c0f1803f38504580e1242c
def v1690 : W := 0x3c00e7c0f00e3f3870c5c0e16c2d
def v1691 : W := 0x3f8000000000002dd20000000000
def v1692 : W := 0x3c7807c0f1f03f3870c5c0e16c2d
def v1693 : W := 0x3f80070000000016805300000000
def v1694 : W := 0x3f800700fe003837c25790df04bc
def v1695 : W := 0x3f800700fe00382fd21690bf20b4
def v1696 : W := 0x3f800700fe00383dd24580f7242c
def v1697 : W := 0x3f800700fe00383fd25300ff2498
def v1698 : W := 0x400018030001c0c0002805000240
def v1699 : W := 0x3f80fff80000003ff2ffd8000000
def v1700 : W := 0x400018030001c000000000000000
def v1701 : W := 0x4007183b0001c000040022008102
def v1702 : W := 0x40070003000000c00d0007009000
def v1703 : W := 0x4047000301800000040002008000
def v1704 : W := 0x438018030e01c002001200080090
def v1705 : W := 0x404718fb0181c7c00d282f009342
def v1706 : W := 0x404718fb0181c7214604b2858126
def v1707 : W := 0x438000030e0000c4800005120000
def v1708 : W := 0x407f18fb01f1c7002d806a00d903
def v1709 : W := 0x407f18fb01f1c7c02da86f00db43
def v1710 : W := 0x43870007fff000c58f0007b7b000
def v1711 : W := 0x4380ff030e0ff8d6807b055a06d8
def v1712 : W := 0x38000000700000298048005801
def v1713 : W := 0x4387183b0e01c0c7863a371e83d2
def v1714 : W := 0x4387183b0e01c0c78f12371e9192
def v1715 : W := 0x43c718fb0f81c7030612320c8192
def v1716 : W := 0x43ff00030ff000eddf0007b7b000
def v1717 : W := 0x43c718fb0f81c7234616b28d81b6
def v1718 : W := 0x60471ffb8181ff204404a2818126
def v1719 : W := 0x638000038e000000000000000000
def v1720 : W := 0x4387183b0e01c0c30f3a3f0c93d2
def v1721 : W := 0x63801f038e01f8234216908d00b4
def v1722 : W := 0x63871f3b8e01f8030612320c8192
def v1723 : W := 0x63801f038e01f8c6803a051a02d0
def v1724 : W := 0x6380ff038e0ff812007b004806d8
def v1725 : W := 0x63871f3b8e01f8234616b28d81b6
def v1726 : W := 0x63c70007fff00021460007b7b000
def v1727 : W := 0x63c700038f8000e5cf0007979000
def v1728 : W := 0x63c707038f8038234616928d80b4
def v1729 : W := 0x63c7183b8f81c0234612328d8192
def v1730 : W := 0x63c71f038f81f8234612028d8090
def v1731 : W := 0x63c7fffb8f8fff33467fb2cd87fe
def v1732 : W := 0x63c71ffb8f81ffe7c63eb79f83f6
def v1733 : W := 0x63c71ffb8f81ffe34f3ebf8d93f6
def v1734 : W := 0x63c71ffb8f81ffe7cf16b79f91b6
def v1735 : W := 0x63c7fffb8f8fff2366befa8dcbf7
def v1736 : W := 0x63ff1ffb8ff1ff236f96fa8dd9b7
def v1737 : W := 0x63ff00038ff000295f0002a5b000
def v1738 : W := 0x7f801f03fe01f8168053005a0498
def v1739 : W := 0x7f870003fe0000eddf0007b7b000
def v1740 : W := 0x7f801f03fe01f8d6807b055a06d8
def v1741 : W := 0x80380004007000c0090005001000
def v1742 : W := 0x7fc70003ff80002dd60002b7a000
def v1743 : W := 0x7fc71ffbff81ff37c657b2df85be
def v1744 : W := 0x7fc71ffbff81ff2fd616b2bfa1b6
def v1745 : W := 0x8000e004000e00c0002805000240
def v1746 : W := 0x8000e004000e0000000000000000
def v1747 : W := 0x8038e004007e0000208040004801
def v1748 : W := 0x8078000401f00000000000000000
def v1749 : W := 0x8038f8fc007fc7c029a86d005b43
def v1750 : W := 0x8078e0c401fe07287084c0a16825
def v1751 : W := 0x8078e0c401fe07c029a84d005a41
def v1752 : W := 0x9c00e000000000d4806900000000
def v1753 : W := 0x807fe0fc01fe07002d806a00d903
def v1754 : W := 0x8078e7c401fe3f1020c5c0404c2d
def v1755 : W := 0x9c000004700000c4800005120000
def v1756 : W := 0x807fe0fc01fe07c02da86f00db43
def v1757 : W := 0x9c00e004700e0010004100400408
def v1758 : W := 0x9c38e0000000001830c140000000
def v1759 : W := 0x9c38000470700008100000202000
def v1760 : W := 0x9c00ff04700ff8d6807b055a06d8
def v1761 : W := 0x9c380000000000cc990000000000
def v1762 : W := 0x9c7f000471f000eddf0007b7b000
def v1763 : W := 0x9c38e004707e00dc996905723648
def v1764 : W := 0x9c38e004707e00ccb9a84d327a41
def v1765 : W := 0x9c38e004707e00d839e94d607e49
def v1766 : W := 0x9c38e004707e00dcb9c145727c09
def v1767 : W := 0x9c38fff8000000deb9ffd8000000
def v1768 : W := 0x9c78e0c471fe073870c5c0e16c2d
def v1769 : W := 0x9c78e0c471fe071830c140606c09
def v1770 : W := 0xbc000004f0000000000000000000
def v1771 : W := 0xa078e7c481fe3f206084c0814825
def v1772 : W := 0xbc00e70000000010004100000000
def v1773 : W := 0xbc00e704f00e38d4806905520648
def v1774 : W := 0xbc00e704f00e3838504580e1242c
def v1775 : W := 0xbc00ff04f00ff812007b004806d8
def v1776 : W := 0xbc00e7c4f00e3f1020c5c0404c2d
def v1777 : W := 0xbc78000000000028500000000000
def v1778 : W := 0xbc40e7c4f18e3f30404580c1042c
def v1779 : W := 0xbc780704f1f03838504580e1242c
def v1780 : W := 0xbc7800c4f1f007287084c0a16825
def v1781 : W := 0xbc78e0c4f1fe0728708040a16801
def v1782 : W := 0xbc78e7c0000000fcf9edc8000000
def v1783 : W := 0xbc78e7c4f1fe3ffcf0edc5f36e6d
def v1784 : W := 0xbc78e7c4f1fe3ff879edcde17e6d
def v1785 : W := 0xbc7fe7c4f1fe3f397fc5c2e5fc2d
def v1786 : W := 0xbc78fffcf1ffff3870ede8e16f6f
def v1787 : W := 0xbc78fff80000003a70ffd8000000
def v1788 : W := 0xbc7f0004f1f000295f0002a5b000
def v1789 : W := 0xbc7fe7fcf1fe3f387dc5eae1fd2f
def v1790 : W := 0xbfb8e700000000fffbffd8000000
def v1791 : W := 0xbc78e7c4f1fe3ffcf9c5c5f37c2d
def v1792 : W := 0xbff8e7c00000003ff2d7d0000000
def v1793 : W := 0xc0000007000000c0000005000000
def v1794 : W := 0xbff8e7c4fffe3f3ef0d7c0fb6cbd
def v1795 : W := 0xc038f807007fc0c029a84d005a41
def v1796 : W := 0xc007f83f000fc0c00d282f009342
def v1797 : W := 0xc047f8ff018fc7c0042827008342
def v1798 : W := 0xc03ff83f007fc0c02da86f00db43
def v1799 : W := 0xc07f0007fff000c00d0007b7b000
def v1800 : W := 0xc07f000701f000e95f0007a5b000
def v1801 : W := 0xc07fe00701fe00c02da84f00da41
def v1802 : W := 0xc07f00ff01f007c02d806f00d903
def v1803 : W := 0xc07fe0c701fe07c02d804700d801
def v1804 : W := 0xc07ff8ff01ffc7e16facff85db67
def v1805 : W := 0xc07ff8ff01ffc7e97fa86fa5fb43
def v1806 : W := 0xc07ff8ff01ffc7e87dacefa1fb67
def v1807 : W := 0xc07fffff01ffffd02dedef40df6f
def v1808 : W := 0xc07fffff01ffffc22dbeff08dbf7
def v1809 : W := 0xdc7ff8ff71ffc7ccbda86f32fb43
def v1810 : W := 0xc3ff00070ff000c58f0007169000
def v1811 : W := 0xc380f8070e0fc0c6803a051a02d0
def v1812 : W := 0xc3fff8ff0fffc7c32fba7f0cdbd3
def v1813 : W := 0xdc00f807700fc0d4806905520648
def v1814 : W := 0xdc7f000771f000cc9d000732b000
def v1815 : W := 0xdc7ff8ff71ffc7d83de96f60ff4b
def v1816 : W := 0xdf80f8077e0fc0d6807b055a06d8
def v1817 : W := 0xe3c7ffff8f8fffe3463eb78d83f6
def v1818 : W := 0xe380ff078e0ff8c2003a050802d0
def v1819 : W := 0xe07fffff81ffffe06dacef81db67
def v1820 : W := 0xe3ff1fff8ff1ffe34f16b78d91b6
def v1821 : W := 0xe3ff00078ff000e14f0007859000
def v1822 : W := 0xfc7f0007f1f000e85d0007a1b000
def v1823 : W := 0xfc78ffc7f1fffff870edc5e16e6d
def v1824 : W := 0xfc00ff07f00ff8d0006905400648
def v1825 : W := 0xfc7ff8fff1ffc7e87da86fa1fb43
def v1826 : W := 0xfc7fe7c7f1fe3ff87dc5c7e1fc2d
def v1827 : W := 0xe3fff8ff8fffc7e16fa86f85db43
def v1828 : W := 0xff801807fe01c0c6803a051a02d0
def v1829 : W := 0xff800000000000c4800000000000
def v1830 : W := 0xff80e007fe0e00d4806905520648
def v1831 : W := 0xff801f07fe01f8c68012051a0090
def v1832 : W := 0xff80ff00000000ffd27f90000000
def v1833 : W := 0xff80ff07fe0ff8ffd27b05ff26d8
def v1834 : W := 0xff80ff07fe0ff8fed07f85fb26fc
def v1835 : W := 0xff80ff07fe0ff8f7c27f95df06fc
def v1836 : W := 0xff80fff8000000d6a0ffd8000000
def v1837 : W := 0xff80fffffe0fffd6807fb55a07fe
def v1838 : W := 0xffb8ff07fe7ff8deb0fb457a6ed9
def v1839 : W := 0xff87ff07fe0ff8d78f7b075e96d8
def v1840 : W := 0xff87ff3ffe0ff8d7867b375e87da
def v1841 : W := 0xffb8ff00000000deb9fb48000000
def v1842 : W := 0xffc7ff07ff8ff8f7c67b07df86d8
def v1843 : W := 0xffc70007ff8000e5c60007978000
def v1844 : W := 0xffc0ffc7ff8ffff6c07f85db06fc
def v1845 : W := 0xffc71fffff81ffe7c616b79f81b6
def v1846 : W := 0xfff8ffc0000000fef0ffc0000000
def v1847 : W := 0xffff000001f000eddf0002a5b000
def v1848 : W := 0xffff00030e0000eddf0007169000
def v1849 : W := 0xff870007fe0000c58f0007169000
def v1850 : W := 0xffff000701f000eddf0007009000
def v1851 : W := 0xffff00c7fff007edff84c7b7f825
def v1852 : W := 0xffff0007fffe3feddf0007f7fc2d
def v1853 : W := 0xffff0007fffff8eddf0007ffb6d8
def v1854 : W := 0xffff0700000000ffdb5790000000
def v1855 : W := 0xffff00fffff007edff806fb7f903
def v1856 : W := 0xffff0707fff038efdf1697bfb0b4
def v1857 : W := 0xffff0707fff000ffdf5797b7b000
def v1858 : W := 0xffff0707fff038ffdf5307ffb498
def v1859 : W := 0xffff1807fff1c0efdf3a07bfb2d0
def v1860 : W := 0xffff183ffff1c0efdf1237bfb192
def v1861 : W := 0xffff1f07fff1f8efdf1207bfb090
def v1862 : W := 0xffffe007fff000fdffe94fb7b000
def v1863 : W := 0xffffe000000000fdfbe948000000
def v1864 : W := 0xffffe007fffe00fdffc147f7fc09
def v1865 : W := 0xffffe007fffe00fddf6907f7b648
def v1866 : W := 0xffffe007fffe00edffa84fb7fa41
def v1867 : W := 0xffffe707fffe38fddf4107f7b408
def v1868 : W := 0xffffe0c7fffe07edff8047b7f801
def v1869 : W := 0xffff0707fff038fddf4587f7b42c
def v1870 : W := 0xffffe7c7fff000fdffc5c7b7b000
def v1871 : W := 0xffffff00000000ffdb7b00000000
def v1872 : W := 0xffffff07fff000ffdf7b07b7b000
def v1873 : W := 0xffffffc7ffffffffffffc7fffefd
def v1874 : W := 0xfffffff801f007fffffffa00d903
def v1875 : W := 0xfffffff80001fffffbfff80801b6
def v1876 : W := 0xfffffff8018007fffffffa858126
def v1877 : W := 0xfffffff8000fc7fffbfff8004b43
def v1878 : W := 0xfffffff801f000ffffffdaa5b000
def v1879 : W := 0xfffffffb0181c7fffffffa008102
def v1880 : W := 0xfffffffb0001c0ffffffff009342
def v1881 : W := 0xfffffffb0e01c0fffffffa0c8192
def v1882 : W := 0xfffffffb0e0000ffffffdf169000
def v1883 : W := 0xfffffffb8f8000ffffffda858000
def v1884 : W := 0xffffe7c0000000fdfbc5c0000000
def v1885 : W := 0xffffffff01f000ffffffdf009000
def v1886 : W := 0xffffffff8fffffffffffff8ddbf7
def v1887 : W := 0xffffffffffffc7ffffffffb7fb43
def v1888 : W := 0xfffffffffff1ffffffffffbfb1b6
def v1889 : W := 0xfffffffffffffffff6fff7ffefff
def v1890 : W := 0xfffffffffffffffdffedeff7ff6f
def v1891 : W := 0xfffffffffffffff7efffffdfdfff
def v1892 : W := 0xffffffffffffffefffbeffbffbf7
def v1893 : W := 0xfffffffffffffffb7fffffedffff
def v1894 : W := 0xffffffffffffffffdf7fb7ffb7fe
def v1895 : W := 0xfffffffffffffffefdffeffbffff
def v1896 : W := 0xffffffffffffffffffd7f7fffdbf
def v1897 : W := 0xfffffffffffffffffffb6fffffdb
def v1898 : W := 0xffff00038f8000eddf0002858000

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (4007717024 * 2 ^ 32 + 4005619840) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v0,v6,v7,v8] (.node [v9,v0,v2,v8] (.node [v10,v0,v7,v4] (.node [v10,v11,v2,v4] .nil .nil) .nil) (.node [v0,v12,v13,v4] (.node [v11,v6,v2,v8] .nil .nil) .nil)) (.node [v14,v1,v15,v4] (.node [v16,v17,v2,v4] (.node [v0,v1,v18,v19] .nil .nil) .nil) (.node [v2,v3,v20,v21] (.node [v14,v22,v3,v4] .nil .nil) .nil)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4llll : BinaryTree (List W) := (.node [v23,v16,v1,v2,v4] (.node [v23,v24,v0,v1,v2] (.node [v25,v0,v12,v3,v4] (.node [v26,v27,v0,v1,v4] (.node [v28,v16,v1,v2,v4] .nil .nil) (.node [v29,v27,v0,v1,v4] .nil .nil)) (.node [v30,v2,v31,v3,v4] (.node [v32,v14,v1,v3,v4] .nil .nil) .nil)) (.node [v23,v10,v0,v2,v4] (.node [v23,v27,v0,v1,v4] (.node [v23,v33,v0,v1,v3] .nil .nil) (.node [v23,v34,v0,v2,v3] .nil .nil)) (.node [v23,v35,v1,v2,v3] (.node [v23,v0,v12,v3,v4] .nil .nil) .nil))) (.node [v36,v27,v0,v1,v4] (.node [v37,v16,v1,v2,v4] (.node [v23,v2,v31,v3,v4] (.node [v23,v14,v1,v3,v4] .nil .nil) (.node [v38,v0,v12,v3,v4] .nil .nil)) (.node [v36,v33,v0,v1,v3] (.node [v36,v24,v0,v1,v2] .nil .nil) .nil)) (.node [v36,v0,v12,v3,v4] (.node [v36,v10,v0,v2,v4] (.node [v36,v34,v0,v2,v3] .nil .nil) .nil) (.node [v36,v16,v1,v2,v4] (.node [v36,v35,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llll : everyKey (rowOK 3 tree_3) tree_4llll = true := by decide +kernel
def tree_4lllr : BinaryTree (List W) := (.node [v39,v11,v1,v2,v3] (.node [v40,v33,v0,v1,v3] (.node [v41,v0,v12,v3,v4] (.node [v42,v2,v31,v3,v4] (.node [v36,v2,v31,v3,v4] .nil .nil) (.node [v43,v14,v1,v3,v4] .nil .nil)) (.node [v44,v35,v1,v2,v3] (.node [v45,v16,v1,v2,v4] .nil .nil) .nil)) (.node [v46,v27,v0,v1,v5] (.node [v47,v27,v0,v1,v4] (.node [v48,v2,v31,v3,v4] .nil .nil) .nil) (.node [v39,v10,v0,v2,v5] (.node [v49,v2,v31,v3,v5] .nil .nil) .nil))) (.node [v50,v0,v1,v2,v3] (.node [v51,v11,v1,v2,v3] (.node [v52,v2,v31,v3,v5] (.node [v39,v0,v1,v7,v3] .nil .nil) (.node [v53,v27,v0,v1,v5] .nil .nil)) (.node [v54,v0,v1,v2,v3] (.node [v51,v0,v1,v7,v3] .nil .nil) .nil)) (.node [v55,v0,v1,v2,v3] (.node [v56,v10,v0,v2,v4] (.node [v57,v0,v1,v2,v3] .nil .nil) .nil) (.node [v58,v59,v17,v2,v4] (.node [v60,v16,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lllr : everyKey (rowOK 3 tree_3) tree_4lllr = true := by decide +kernel
def tree_4lll : BinaryTree (List W) := .node [v36,v14,v1,v3,v4] tree_4llll tree_4lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by
  change (_ && everyKey _ tree_4llll && everyKey _ tree_4lllr) = true
  rw [ok_tree_4llll, ok_tree_4lllr]
  decide +kernel
def tree_4llrl : BinaryTree (List W) := (.node [v61,v14,v1,v3,v4] (.node [v61,v27,v0,v1,v4] (.node [v62,v27,v0,v1,v4] (.node [v63,v64,v0,v2,v4] (.node [v58,v65,v1,v2,v4] .nil .nil) (.node [v66,v0,v1,v2,v4] .nil .nil)) (.node [v61,v33,v0,v1,v3] (.node [v61,v24,v0,v1,v2] .nil .nil) .nil)) (.node [v61,v0,v12,v3,v4] (.node [v61,v10,v0,v2,v4] (.node [v61,v34,v0,v2,v3] .nil .nil) .nil) (.node [v61,v16,v1,v2,v4] (.node [v61,v35,v1,v2,v3] .nil .nil) .nil))) (.node [v67,v2,v31,v4,v5] (.node [v68,v69,v0,v2,v4] (.node [v70,v71,v0,v1,v4] (.node [v61,v2,v31,v3,v4] .nil .nil) (.node [v70,v72,v0,v1,v4] .nil .nil)) (.node [v67,v0,v73,v2,v4] (.node [v67,v0,v17,v2,v4] .nil .nil) .nil)) (.node [v74,v0,v75,v2,v4] (.node [v74,v11,v1,v2,v4] (.node [v74,v76,v0,v2,v4] .nil .nil) .nil) (.node [v77,v0,v1,v2,v4] (.node [v78,v0,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llrl : everyKey (rowOK 3 tree_3) tree_4llrl = true := by decide +kernel
def tree_4llrr : BinaryTree (List W) := (.node [v79,v80,v3,v81,v5] (.node [v24,v0,v1,v2,v82] (.node [v24,v0,v1,v83,v2] (.node [v24,v84,v0,v1,v2] (.node [v24,v85,v0,v1,v2] .nil .nil) (.node [v24,v86,v0,v1,v2] .nil .nil)) (.node [v24,v0,v1,v2,v5] (.node [v24,v0,v1,v2,v87] .nil .nil) .nil)) (.node [v24,v0,v1,v2,v88] (.node [v24,v0,v1,v2,v89] (.node [v24,v0,v1,v2,v90] .nil .nil) .nil) (.node [v79,v80,v91,v4,v5] (.node [v24,v0,v1,v92,v5] .nil .nil) .nil))) (.node [v93,v94,v0,v3,v4] (.node [v95,v2,v3,v4,v96] (.node [v97,v2,v3,v4,v98] (.node [v79,v2,v3,v4,v21] .nil .nil) (.node [v99,v1,v2,v3,v4] .nil .nil)) (.node [v100,v94,v0,v13,v4] (.node [v101,v102,v1,v3,v4] .nil .nil) .nil)) (.node [v103,v0,v1,v3,v4] (.node [v104,v11,v1,v3,v4] (.node [v105,v31,v3,v4,v5] .nil .nil) .nil) (.node [v106,v0,v1,v3,v4] (.node [v107,v0,v1,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llrr : everyKey (rowOK 3 tree_3) tree_4llrr = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := .node [v108,v24,v0,v1,v5] tree_4llrl tree_4llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by
  change (_ && everyKey _ tree_4llrl && everyKey _ tree_4llrr) = true
  rw [ok_tree_4llrl, ok_tree_4llrr]
  decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v58,v109,v1,v2,v4] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrll : BinaryTree (List W) := (.node [v27,v84,v0,v1,v4] (.node [v33,v0,v1,v3,v90] (.node [v33,v0,v1,v3,v110] (.node [v33,v0,v1,v83,v3] (.node [v33,v86,v0,v1,v3] .nil .nil) (.node [v33,v0,v1,v111,v3] .nil .nil)) (.node [v33,v0,v1,v3,v112] (.node [v33,v0,v1,v3,v5] .nil .nil) .nil)) (.node [v113,v27,v0,v1,v5] (.node [v114,v0,v1,v2,v3] (.node [v33,v0,v1,v3,v88] .nil .nil) (.node [v115,v27,v0,v1,v5] .nil .nil)) (.node [v116,v27,v0,v1,v4] (.node [v117,v27,v0,v1,v4] .nil .nil) .nil))) (.node [v27,v0,v1,v118,v5] (.node [v27,v0,v119,v4,v5] (.node [v27,v86,v0,v1,v4] (.node [v27,v120,v0,v4,v5] .nil .nil) (.node [v27,v121,v1,v4,v5] .nil .nil)) (.node [v27,v0,v1,v122,v4] (.node [v27,v0,v1,v83,v4] .nil .nil) .nil)) (.node [v27,v0,v1,v4,v123] (.node [v27,v0,v1,v4,v5] (.node [v27,v0,v1,v4,v124] .nil .nil) .nil) (.node [v27,v0,v1,v4,v125] (.node [v27,v0,v1,v4,v90] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrll : everyKey (rowOK 3 tree_3) tree_4lrll = true := by decide +kernel
def tree_4lrlr : BinaryTree (List W) := (.node [v84,v34,v0,v2,v3] (.node [v126,v127,v1,v3,v4] (.node [v128,v0,v12,v3,v4] (.node [v27,v129,v1,v4,v5] (.node [v27,v0,v1,v18,v5] .nil .nil) (.node [v130,v0,v1,v2,v4] .nil .nil)) (.node [v131,v14,v1,v3,v4] (.node [v94,v0,v132,v3,v4] .nil .nil) .nil)) (.node [v126,v133,v22,v3,v4] (.node [v126,v1,v133,v15,v4] (.node [v126,v1,v134,v3,v4] .nil .nil) .nil) (.node [v135,v2,v31,v3,v4] (.node [v136,v0,v2,v3,v4] .nil .nil) .nil))) (.node [v137,v138,v2,v3,v4] (.node [v84,v16,v1,v2,v4] (.node [v84,v0,v12,v3,v4] (.node [v84,v10,v0,v2,v4] .nil .nil) (.node [v84,v35,v1,v2,v3] .nil .nil)) (.node [v84,v2,v31,v3,v4] (.node [v84,v14,v1,v3,v4] .nil .nil) .nil)) (.node [v120,v0,v2,v139,v4] (.node [v120,v0,v2,v13,v4] (.node [v137,v2,v140,v3,v4] .nil .nil) .nil) (.node [v76,v0,v2,v141,v4] (.node [v76,v0,v7,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrlr : everyKey (rowOK 3 tree_3) tree_4lrlr = true := by decide +kernel
def tree_4lrl : BinaryTree (List W) := .node [v27,v0,v1,v4,v88] tree_4lrll tree_4lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by
  change (_ && everyKey _ tree_4lrll && everyKey _ tree_4lrlr) = true
  rw [ok_tree_4lrll, ok_tree_4lrlr]
  decide +kernel
def tree_4lrrl : BinaryTree (List W) := (.node [v10,v142,v0,v2,v4] (.node [v34,v0,v2,v3,v5] (.node [v34,v86,v0,v2,v3] (.node [v143,v34,v2,v3,v5] (.node [v144,v0,v2,v3,v4] .nil .nil) (.node [v34,v145,v0,v2,v3] .nil .nil)) (.node [v34,v0,v2,v3,v146] (.node [v34,v0,v83,v2,v3] .nil .nil) .nil)) (.node [v34,v0,v2,v3,v90] (.node [v34,v0,v2,v3,v147] (.node [v34,v0,v2,v3,v148] .nil .nil) .nil) (.node [v34,v2,v3,v149,v5] (.node [v34,v0,v2,v3,v88] .nil .nil) .nil))) (.node [v10,v0,v2,v4,v5] (.node [v10,v0,v83,v2,v4] (.node [v10,v0,v150,v2,v4] (.node [v10,v86,v0,v2,v4] .nil .nil) (.node [v10,v0,v151,v2,v4] .nil .nil)) (.node [v10,v0,v2,v8,v5] (.node [v10,v0,v2,v152,v4] .nil .nil) .nil)) (.node [v10,v0,v2,v4,v153] (.node [v10,v0,v2,v4,v154] (.node [v10,v0,v2,v4,v155] .nil .nil) .nil) (.node [v10,v0,v2,v4,v90] (.node [v10,v0,v2,v4,v156] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrrl : everyKey (rowOK 3 tree_3) tree_4lrrl = true := by decide +kernel
def tree_4lrrr : BinaryTree (List W) := (.node [v86,v2,v31,v3,v4] (.node [v157,v1,v2,v158,v4] (.node [v159,v2,v3,v4,v96] (.node [v9,v0,v2,v160,v4] (.node [v10,v0,v2,v4,v161] .nil .nil) (.node [v162,v14,v1,v3,v4] .nil .nil)) (.node [v163,v1,v2,v164,v4] (.node [v163,v1,v2,v165,v4] .nil .nil) .nil)) (.node [v86,v35,v1,v2,v3] (.node [v86,v0,v12,v3,v4] (.node [v166,v1,v2,v3,v4] .nil .nil) .nil) (.node [v86,v14,v1,v3,v4] (.node [v86,v16,v1,v2,v4] .nil .nil) .nil))) (.node [v167,v1,v2,v3,v168] (.node [v169,v170,v2,v3,v4] (.node [v169,v1,v2,v91,v4] (.node [v171,v2,v31,v3,v4] .nil .nil) (.node [v169,v1,v2,v172,v4] .nil .nil)) (.node [v173,v1,v2,v174,v4] (.node [v175,v1,v176,v3,v4] .nil .nil) .nil)) (.node [v167,v1,v2,v3,v177] (.node [v167,v1,v2,v3,v20] (.node [v167,v1,v2,v3,v178] .nil .nil) .nil) (.node [v167,v1,v2,v179,v4] (.node [v167,v1,v2,v180,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrrr : everyKey (rowOK 3 tree_3) tree_4lrrr = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := .node [v10,v0,v2,v4,v88] tree_4lrrl tree_4lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by
  change (_ && everyKey _ tree_4lrrl && everyKey _ tree_4lrrr) = true
  rw [ok_tree_4lrrl, ok_tree_4lrrr]
  decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v181,v0,v2,v3,v4] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v33,v84,v0,v1,v3] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rlll : BinaryTree (List W) := (.node [v11,v1,v2,v3,v4] (.node [v182,v1,v2,v3,v4] (.node [v121,v1,v2,v139,v4] (.node [v121,v119,v183,v4,v5] (.node [v184,v1,v2,v3,v4] .nil .nil) (.node [v121,v1,v183,v118,v5] .nil .nil)) (.node [v121,v1,v2,v158,v4] (.node [v121,v1,v2,v15,v4] .nil .nil) .nil)) (.node [v11,v1,v2,v185,v4] (.node [v11,v6,v2,v160,v4] (.node [v186,v1,v2,v3,v4] .nil .nil) (.node [v11,v1,v7,v3,v4] .nil .nil)) (.node [v11,v1,v2,v3,v187] (.node [v11,v1,v2,v3,v8] .nil .nil) .nil))) (.node [v0,v12,v188,v3,v4] (.node [v0,v12,v189,v3,v5] (.node [v0,v190,v12,v3,v4] (.node [v191,v1,v2,v3,v4] .nil .nil) (.node [v0,v12,v192,v3,v4] .nil .nil)) (.node [v0,v12,v193,v3,v4] (.node [v0,v12,v83,v3,v4] .nil .nil) .nil)) (.node [v0,v12,v3,v4,v194] (.node [v0,v12,v3,v4,v195] (.node [v0,v12,v3,v4,v5] .nil .nil) .nil) (.node [v0,v12,v3,v4,v88] (.node [v0,v12,v3,v4,v90] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlll : everyKey (rowOK 3 tree_3) tree_4rlll = true := by decide +kernel
def tree_4rllr : BinaryTree (List W) := (.node [v0,v196,v1,v2,v4] (.node [v0,v197,v1,v2,v4] (.node [v0,v198,v199,v3,v4] (.node [v0,v200,v201,v3,v4] (.node [v0,v202,v2,v3,v4] .nil .nil) (.node [v0,v200,v203,v3,v4] .nil .nil)) (.node [v0,v204,v1,v2,v3] (.node [v0,v205,v1,v3,v4] .nil .nil) .nil)) (.node [v0,v6,v2,v8,v161] (.node [v0,v6,v7,v160,v4] (.node [v0,v206,v1,v3,v4] .nil .nil) .nil) (.node [v0,v207,v2,v3,v4] (.node [v0,v208,v2,v160,v4] .nil .nil) .nil))) (.node [v0,v1,v209,v2,v15] (.node [v0,v210,v7,v3,v4] (.node [v0,v211,v1,v2,v3] (.node [v0,v212,v2,v15,v4] .nil .nil) (.node [v0,v213,v2,v3,v4] .nil .nil)) (.node [v0,v214,v215,v3,v4] (.node [v0,v119,v215,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v189,v2,v13] (.node [v0,v1,v216,v2,v3] (.node [v0,v1,v217,v2,v15] .nil .nil) .nil) (.node [v0,v1,v218,v2,v3] (.node [v0,v1,v219,v2,v13] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rllr : everyKey (rowOK 3 tree_3) tree_4rllr = true := by decide +kernel
def tree_4rll : BinaryTree (List W) := .node [v0,v12,v3,v220,v5] tree_4rlll tree_4rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by
  change (_ && everyKey _ tree_4rlll && everyKey _ tree_4rllr) = true
  rw [ok_tree_4rlll, ok_tree_4rllr]
  decide +kernel
def tree_4rlrl : BinaryTree (List W) := (.node [v0,v1,v221,v3,v4] (.node [v0,v1,v222,v3,v177] (.node [v0,v1,v223,v4,v224] (.node [v0,v1,v225,v3,v4] (.node [v0,v1,v226,v4,v227] .nil .nil) (.node [v0,v1,v228,v4,v224] .nil .nil)) (.node [v0,v1,v222,v3,v220] (.node [v0,v1,v222,v3,v229] .nil .nil) .nil)) (.node [v0,v1,v230,v3,v4] (.node [v0,v1,v231,v3,v4] (.node [v0,v1,v222,v3,v18] .nil .nil) .nil) (.node [v0,v1,v232,v3,v4] (.node [v0,v1,v215,v233,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v234,v4] (.node [v0,v1,v7,v3,v4] (.node [v0,v1,v7,v3,v8] (.node [v0,v1,v235,v3,v4] .nil .nil) (.node [v0,v1,v7,v3,v187] .nil .nil)) (.node [v0,v1,v2,v236,v3] (.node [v0,v1,v237,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v238] (.node [v0,v1,v2,v3,v239] (.node [v0,v1,v2,v240,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v241] (.node [v0,v1,v2,v3,v242] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlrl : everyKey (rowOK 3 tree_3) tree_4rlrl = true := by decide +kernel
def tree_4rlrr : BinaryTree (List W) := (.node [v0,v1,v2,v15,v4] (.node [v0,v1,v2,v243,v4] (.node [v0,v1,v2,v13,v4] (.node [v0,v1,v2,v3,v244] (.node [v0,v1,v2,v3,v245] .nil .nil) (.node [v0,v1,v2,v246,v4] .nil .nil)) (.node [v0,v1,v2,v13,v220] (.node [v0,v1,v2,v13,v247] .nil .nil) .nil)) (.node [v0,v1,v2,v139,v8] (.node [v0,v1,v2,v139,v248] (.node [v0,v1,v2,v249,v4] .nil .nil) .nil) (.node [v0,v1,v2,v139,v118] (.node [v0,v1,v2,v139,v250] .nil .nil) .nil))) (.node [v0,v1,v2,v251,v227] (.node [v0,v1,v2,v252,v4] (.node [v0,v1,v2,v15,v177] (.node [v0,v1,v2,v15,v253] .nil .nil) (.node [v0,v1,v2,v254,v4] .nil .nil)) (.node [v0,v1,v2,v4,v255] (.node [v0,v1,v2,v4,v256] .nil .nil) .nil)) (.node [v0,v1,v2,v257,v258] (.node [v0,v1,v2,v259,v260] (.node [v0,v1,v2,v18,v227] .nil .nil) .nil) (.node [v0,v1,v139,v4,v92] (.node [v0,v1,v261,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlrr : everyKey (rowOK 3 tree_3) tree_4rlrr = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v262] tree_4rlrl tree_4rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by
  change (_ && everyKey _ tree_4rlrl && everyKey _ tree_4rlrr) = true
  rw [ok_tree_4rlrl, ok_tree_4rlrr]
  decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v0,v1,v183,v4,v19] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrll : BinaryTree (List W) := (.node [v0,v17,v2,v3,v178] (.node [v0,v263,v2,v3,v4] (.node [v0,v1,v92,v260,v89] (.node [v0,v1,v18,v125,v224] (.node [v0,v1,v264,v92,v5] .nil .nil) (.node [v0,v1,v18,v88,v224] .nil .nil)) (.node [v0,v1,v265,v266,v88] (.node [v0,v1,v92,v260,v88] .nil .nil) .nil)) (.node [v0,v17,v2,v3,v267] (.node [v0,v268,v2,v3,v4] (.node [v0,v269,v222,v3,v4] .nil .nil) (.node [v0,v17,v2,v3,v248] .nil .nil)) (.node [v0,v17,v2,v3,v270] (.node [v0,v17,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v73,v2,v3,v81] (.node [v0,v73,v80,v3,v4] (.node [v0,v271,v2,v3,v4] (.node [v0,v272,v2,v3,v4] .nil .nil) (.node [v0,v73,v189,v2,v3] .nil .nil)) (.node [v0,v73,v2,v3,v250] (.node [v0,v73,v2,v3,v8] .nil .nil) .nil)) (.node [v0,v209,v2,v22,v3] (.node [v0,v273,v2,v22,v4] (.node [v0,v73,v2,v139,v4] .nil .nil) .nil) (.node [v0,v274,v275,v3,v4] (.node [v0,v217,v2,v22,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrll : everyKey (rowOK 3 tree_3) tree_4rrll = true := by decide +kernel
def tree_4rrlr : BinaryTree (List W) := (.node [v0,v2,v3,v20,v98] (.node [v0,v2,v22,v15,v4] (.node [v0,v2,v22,v3,v4] (.node [v0,v80,v199,v3,v4] (.node [v0,v80,v22,v3,v4] .nil .nil) (.node [v0,v2,v276,v3,v4] .nil .nil)) (.node [v0,v2,v22,v3,v177] (.node [v0,v2,v22,v3,v253] .nil .nil) .nil)) (.node [v0,v2,v3,v4,v277] (.node [v0,v2,v278,v3,v4] (.node [v0,v2,v279,v3,v4] .nil .nil) .nil) (.node [v0,v2,v3,v280,v98] (.node [v0,v2,v3,v4,v281] .nil .nil) .nil))) (.node [v35,v1,v83,v2,v3] (.node [v282,v35,v1,v2,v3] (.node [v0,v2,v3,v283,v284] (.node [v0,v2,v3,v285,v286] .nil .nil) (.node [v287,v1,v2,v3,v4] .nil .nil)) (.node [v288,v14,v1,v3,v4] (.node [v289,v16,v1,v2,v4] .nil .nil) .nil)) (.node [v35,v1,v2,v3,v290] (.node [v35,v1,v2,v3,v5] (.node [v35,v1,v2,v3,v291] .nil .nil) .nil) (.node [v35,v1,v2,v3,v88] (.node [v35,v1,v2,v3,v90] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrlr : everyKey (rowOK 3 tree_3) tree_4rrlr = true := by decide +kernel
def tree_4rrl : BinaryTree (List W) := .node [v0,v222,v292,v3,v4] tree_4rrll tree_4rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by
  change (_ && everyKey _ tree_4rrll && everyKey _ tree_4rrlr) = true
  rw [ok_tree_4rrll, ok_tree_4rrlr]
  decide +kernel
def tree_4rrrl : BinaryTree (List W) := (.node [v16,v1,v2,v4,v88] (.node [v16,v1,v2,v248,v5] (.node [v293,v16,v1,v2,v4] (.node [v294,v1,v2,v3,v4] (.node [v295,v1,v7,v3,v4] .nil .nil) (.node [v296,v1,v2,v3,v4] .nil .nil)) (.node [v16,v1,v83,v2,v4] (.node [v16,v297,v1,v2,v4] .nil .nil) .nil)) (.node [v16,v1,v2,v4,v298] (.node [v16,v1,v2,v4,v5] (.node [v16,v1,v2,v299,v4] .nil .nil) .nil) (.node [v16,v1,v2,v4,v90] (.node [v16,v1,v2,v4,v300] .nil .nil) .nil))) (.node [v14,v1,v3,v4,v5] (.node [v14,v1,v83,v3,v4] (.node [v301,v1,v2,v3,v4] (.node [v16,v1,v2,v178,v5] .nil .nil) (.node [v14,v1,v209,v3,v5] .nil .nil)) (.node [v14,v1,v302,v3,v4] (.node [v14,v1,v303,v3,v4] .nil .nil) .nil)) (.node [v14,v1,v3,v4,v304] (.node [v14,v1,v3,v4,v305] (.node [v14,v1,v3,v4,v306] .nil .nil) .nil) (.node [v14,v1,v3,v4,v88] (.node [v14,v1,v3,v4,v90] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrrl : everyKey (rowOK 3 tree_3) tree_4rrrl = true := by decide +kernel
def tree_4rrrr : BinaryTree (List W) := (.node [v2,v31,v3,v4,v307] (.node [v2,v308,v31,v3,v5] (.node [v309,v2,v3,v149,v5] (.node [v1,v3,v149,v92,v5] (.node [v310,v1,v2,v3,v5] .nil .nil) (.node [v73,v2,v3,v4,v149] .nil .nil)) (.node [v80,v31,v3,v4,v5] (.node [v83,v2,v31,v3,v4] .nil .nil) .nil)) (.node [v2,v311,v31,v3,v4] (.node [v2,v312,v31,v3,v4] (.node [v2,v313,v31,v3,v5] .nil .nil) .nil) (.node [v2,v31,v3,v81,v5] (.node [v2,v31,v91,v4,v5] .nil .nil) .nil))) (.node [v2,v3,v314,v149,v5] (.node [v2,v31,v3,v4,v90] (.node [v2,v31,v3,v4,v315] (.node [v2,v31,v3,v4,v5] .nil .nil) (.node [v2,v31,v3,v4,v316] .nil .nil)) (.node [v2,v31,v3,v20,v5] (.node [v2,v31,v3,v4,v88] .nil .nil) .nil)) (.node [v2,v3,v149,v286,v147] (.node [v2,v3,v20,v90,v96] (.node [v2,v3,v20,v315,v96] .nil .nil) .nil) (.node [v2,v3,v317,v318,v90] (.node [v2,v3,v149,v286,v90] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrrr : everyKey (rowOK 3 tree_3) tree_4rrrr = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := .node [v14,v1,v3,v177,v5] tree_4rrrl tree_4rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by
  change (_ && everyKey _ tree_4rrrl && everyKey _ tree_4rrrr) = true
  rw [ok_tree_4rrrl, ok_tree_4rrrr]
  decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v319,v1,v2,v3,v4] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v1,v320,v92,v5] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v321,v1,v2,v3,v4] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5llllll : BinaryTree (List W) := (.node [v322,v323,v0,v1,v2,v3] (.node [v28,v0,v1,v2,v324,v4] (.node [v325,v0,v1,v2,v3,v326] (.node [v327,v0,v1,v226,v3,v4] (.node [v328,v0,v1,v2,v3,v4] (.node [v329,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v330,v97,v1,v2,v3,v4] .nil .nil)) (.node [v28,v58,v59,v1,v2,v4] (.node [v331,v0,v1,v2,v3,v4] (.node [v332,v0,v1,v2,v3,v333] .nil .nil) .nil) (.node [v28,v167,v1,v2,v3,v4] .nil .nil))) (.node [v28,v0,v1,v2,v3,v178] (.node [v28,v0,v1,v2,v3,v4] (.node [v28,v0,v1,v2,v3,v334] (.node [v28,v0,v1,v2,v3,v248] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v168] .nil .nil)) (.node [v335,v0,v1,v2,v3,v4] (.node [v28,v336,v1,v2,v3,v4] (.node [v28,v0,v1,v2,v180,v4] .nil .nil) .nil) (.node [v337,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v338,v0,v1,v2,v3,v4] (.node [v26,v0,v1,v2,v339,v4] (.node [v26,v340,v0,v1,v3,v4] (.node [v26,v70,v341,v0,v1,v4] (.node [v342,v76,v0,v2,v3,v4] .nil .nil) .nil) (.node [v26,v0,v1,v215,v3,v4] .nil .nil)) (.node [v343,v0,v1,v2,v3,v4] (.node [v26,v0,v1,v2,v233,v4] (.node [v26,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v344,v0,v1,v2,v3,v4] .nil .nil))) (.node [v345,v0,v1,v2,v3,v4] (.node [v346,v0,v1,v2,v3,v4] (.node [v347,v0,v1,v2,v3,v4] (.node [v347,v67,v0,v1,v2,v4] .nil .nil) .nil) (.node [v345,v108,v0,v1,v3,v4] .nil .nil)) (.node [v348,v0,v1,v176,v3,v4] (.node [v349,v0,v1,v2,v3,v4] (.node [v350,v0,v170,v2,v3,v4] .nil .nil) .nil) (.node [v351,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllll : everyKey (rowOK 4 tree_4) tree_5llllll = true := by decide +kernel
def tree_5lllllr : BinaryTree (List W) := (.node [v32,v0,v1,v2,v3,v177] (.node [v25,v0,v269,v2,v3,v4] (.node [v25,v0,v1,v222,v3,v4] (.node [v25,v0,v352,v2,v3,v4] (.node [v25,v353,v0,v1,v3,v4] (.node [v25,v100,v94,v0,v3,v4] .nil .nil) .nil) (.node [v25,v0,v1,v189,v2,v3] .nil .nil)) (.node [v25,v0,v1,v2,v3,v229] (.node [v25,v0,v1,v2,v3,v4] (.node [v25,v0,v1,v2,v3,v354] .nil .nil) .nil) (.node [v25,v0,v1,v2,v3,v220] .nil .nil))) (.node [v32,v0,v1,v209,v2,v3] (.node [v32,v126,v1,v133,v3,v4] (.node [v355,v0,v1,v2,v3,v4] (.node [v356,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v32,v175,v1,v2,v3,v4] .nil .nil)) (.node [v32,v0,v1,v2,v3,v4] (.node [v32,v0,v1,v2,v3,v357] (.node [v32,v0,v1,v176,v3,v4] .nil .nil) .nil) (.node [v32,v0,v1,v2,v3,v358] .nil .nil)))) (.node [v359,v74,v0,v1,v2,v4] (.node [v360,v0,v1,v2,v3,v4] (.node [v361,v0,v1,v2,v3,v4] (.node [v32,v362,v1,v2,v3,v4] (.node [v32,v0,v1,v363,v3,v4] .nil .nil) .nil) (.node [v364,v0,v1,v2,v3,v4] .nil .nil)) (.node [v365,v0,v1,v2,v3,v4] (.node [v366,v0,v1,v2,v3,v4] (.node [v367,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v368,v369,v0,v1,v2,v3] .nil .nil))) (.node [v30,v0,v170,v2,v3,v4] (.node [v30,v0,v370,v2,v3,v4] (.node [v30,v169,v1,v2,v3,v4] (.node [v30,v137,v371,v2,v3,v4] .nil .nil) .nil) (.node [v30,v0,v1,v2,v3,v4] .nil .nil)) (.node [v372,v0,v1,v2,v3,v4] (.node [v373,v0,v1,v2,v3,v4] (.node [v30,v374,v1,v2,v3,v4] .nil .nil) .nil) (.node [v375,v120,v0,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllr : everyKey (rowOK 4 tree_4) tree_5lllllr = true := by decide +kernel
def tree_5lllll : BinaryTree (List W) := .node [v376,v0,v1,v2,v3,v4] tree_5llllll tree_5lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by
  change (_ && everyKey _ tree_5llllll && everyKey _ tree_5lllllr) = true
  rw [ok_tree_5llllll, ok_tree_5lllllr]
  decide +kernel
def tree_5llllrl : BinaryTree (List W) := (.node [v23,v377,v378,v0,v1,v2] (.node [v379,v0,v1,v2,v3,v4] (.node [v380,v0,v1,v2,v3,v4] (.node [v381,v143,v1,v2,v3,v4] (.node [v382,v0,v1,v2,v3,v4] (.node [v383,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v381,v0,v1,v2,v3,v4] .nil .nil)) (.node [v384,v0,v1,v2,v180,v4] (.node [v385,v0,v1,v2,v3,v4] (.node [v386,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v387,v0,v1,v2,v3,v4] .nil .nil))) (.node [v388,v121,v1,v2,v3,v4] (.node [v389,v0,v1,v2,v3,v4] (.node [v390,v0,v1,v2,v3,v4] (.node [v391,v0,v1,v2,v3,v392] .nil .nil) .nil) (.node [v393,v0,v1,v2,v3,v4] .nil .nil)) (.node [v23,v394,v395,v0,v2,v3] (.node [v23,v396,v397,v1,v2,v3] (.node [v388,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v398,v399,v0,v1,v3] .nil .nil)))) (.node [v23,v400,v401,v1,v3,v4] (.node [v23,v63,v69,v0,v2,v4] (.node [v23,v53,v0,v1,v2,v3] (.node [v23,v52,v0,v1,v2,v3] (.node [v23,v39,v0,v1,v2,v3] .nil .nil) .nil) (.node [v23,v58,v59,v1,v2,v4] .nil .nil)) (.node [v23,v108,v0,v1,v3,v4] (.node [v23,v67,v0,v1,v2,v4] (.node [v23,v70,v341,v0,v1,v4] .nil .nil) .nil) (.node [v23,v79,v2,v3,v4,v96] .nil .nil))) (.node [v23,v137,v371,v2,v3,v4] (.node [v23,v113,v0,v1,v2,v3] (.node [v23,v105,v0,v1,v3,v4] (.node [v23,v100,v94,v0,v3,v4] .nil .nil) .nil) (.node [v23,v126,v1,v133,v3,v4] .nil .nil)) (.node [v23,v163,v1,v2,v174,v4] (.node [v23,v143,v1,v2,v3,v4] (.node [v23,v120,v0,v2,v3,v4] .nil .nil) .nil) (.node [v23,v402,v1,v2,v3,v317] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrl : everyKey (rowOK 4 tree_4) tree_5llllrl = true := by decide +kernel
def tree_5llllrr : BinaryTree (List W) := (.node [v23,v0,v1,v2,v403,v260] (.node [v23,v0,v200,v275,v3,v4] (.node [v23,v404,v1,v2,v3,v4] (.node [v23,v169,v1,v2,v3,v4] (.node [v23,v405,v1,v2,v3,v4] (.node [v23,v406,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v175,v1,v2,v3,v4] .nil .nil)) (.node [v23,v407,v1,v2,v3,v4] (.node [v23,v167,v1,v2,v3,v4] (.node [v23,v408,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v121,v1,v2,v3,v4] .nil .nil))) (.node [v23,v0,v1,v189,v2,v3] (.node [v23,v0,v119,v2,v3,v4] (.node [v23,v0,v409,v2,v3,v286] (.node [v23,v0,v6,v2,v160,v4] .nil .nil) .nil) (.node [v23,v0,v1,v209,v2,v3] .nil .nil)) (.node [v23,v0,v1,v80,v3,v4] (.node [v23,v0,v1,v410,v3,v265] (.node [v23,v0,v1,v183,v4,v224] .nil .nil) .nil) (.node [v23,v0,v1,v2,v313,v3] .nil .nil)))) (.node [v23,v0,v1,v2,v3,v168] (.node [v23,v0,v1,v2,v3,v411] (.node [v23,v0,v1,v2,v3,v8] (.node [v23,v0,v1,v2,v3,v248] (.node [v23,v0,v1,v2,v91,v4] .nil .nil) .nil) (.node [v23,v0,v1,v2,v3,v357] .nil .nil)) (.node [v23,v0,v1,v2,v3,v118] (.node [v23,v0,v1,v2,v3,v81] (.node [v23,v0,v1,v2,v3,v334] .nil .nil) .nil) (.node [v23,v0,v1,v2,v3,v4] .nil .nil))) (.node [v23,v0,v1,v2,v3,v220] (.node [v23,v0,v1,v2,v3,v178] (.node [v23,v0,v1,v2,v3,v358] (.node [v23,v0,v1,v2,v3,v412] .nil .nil) .nil) (.node [v23,v0,v1,v2,v3,v20] .nil .nil)) (.node [v23,v0,v1,v3,v4,v92] (.node [v23,v0,v1,v2,v3,v18] (.node [v23,v0,v1,v2,v3,v177] .nil .nil) .nil) (.node [v23,v362,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrr : everyKey (rowOK 4 tree_4) tree_5llllrr = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := .node [v23,v86,v1,v2,v3,v4] tree_5llllrl tree_5llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by
  change (_ && everyKey _ tree_5llllrl && everyKey _ tree_5llllrr) = true
  rw [ok_tree_5llllrl, ok_tree_5llllrr]
  decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v375,v0,v1,v2,v3,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrll : BinaryTree (List W) := (.node [v413,v0,v1,v2,v3,v4] (.node [v23,v1,v2,v3,v4,v149] (.node [v23,v414,v1,v2,v3,v4] (.node [v23,v415,v1,v2,v3,v4] (.node [v23,v416,v1,v2,v3,v4] (.node [v23,v417,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v319,v1,v2,v3,v4] .nil .nil)) (.node [v23,v129,v1,v2,v3,v4] (.node [v23,v418,v1,v2,v3,v4] (.node [v23,v336,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v374,v1,v2,v3,v4] .nil .nil))) (.node [v419,v0,v1,v2,v3,v4] (.node [v420,v0,v1,v2,v3,v4] (.node [v421,v0,v1,v2,v3,v4] (.node [v422,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v423,v0,v1,v2,v3,v4] .nil .nil)) (.node [v424,v0,v1,v2,v3,v4] (.node [v425,v0,v1,v2,v3,v4] (.node [v426,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v427,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v428,v144,v0,v2,v3,v4] (.node [v429,v0,v269,v2,v3,v4] (.node [v430,v0,v1,v2,v3,v4] (.node [v431,v0,v1,v2,v3,v4] (.node [v432,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v433,v175,v1,v2,v3,v4] .nil .nil)) (.node [v428,v84,v0,v2,v3,v4] (.node [v434,v0,v1,v2,v3,v4] (.node [v435,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v428,v76,v0,v2,v3,v4] .nil .nil))) (.node [v436,v0,v1,v2,v233,v4] (.node [v437,v0,v1,v2,v3,v4] (.node [v428,v0,v170,v2,v3,v4] (.node [v428,v0,v269,v2,v3,v4] .nil .nil) .nil) (.node [v438,v0,v1,v2,v3,v4] .nil .nil)) (.node [v439,v0,v1,v2,v3,v4] (.node [v440,v0,v1,v2,v3,v4] (.node [v441,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v442,v0,v1,v2,v3,v443] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrll : everyKey (rowOK 4 tree_4) tree_5lllrll = true := by decide +kernel
def tree_5lllrlr : BinaryTree (List W) := (.node [v36,v444,v0,v1,v3,v4] (.node [v36,v52,v0,v1,v2,v3] (.node [v36,v396,v397,v1,v2,v3] (.node [v445,v0,v1,v80,v3,v4] (.node [v446,v0,v1,v2,v3,v4] (.node [v447,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v445,v0,v1,v2,v3,v4] .nil .nil)) (.node [v36,v377,v378,v0,v1,v2] (.node [v36,v398,v399,v0,v1,v3] (.node [v36,v394,v395,v0,v2,v3] .nil .nil) .nil) (.node [v36,v39,v0,v1,v2,v3] .nil .nil))) (.node [v36,v67,v0,v1,v2,v4] (.node [v36,v63,v69,v0,v2,v4] (.node [v36,v58,v59,v1,v2,v4] (.node [v36,v53,v0,v1,v2,v3] .nil .nil) .nil) (.node [v36,v70,v341,v0,v1,v4] .nil .nil)) (.node [v36,v400,v401,v1,v3,v4] (.node [v36,v79,v2,v3,v4,v96] (.node [v36,v108,v0,v1,v3,v4] .nil .nil) .nil) (.node [v36,v100,v94,v0,v3,v4] .nil .nil)))) (.node [v36,v120,v0,v2,v3,v4] (.node [v36,v340,v0,v1,v3,v4] (.node [v36,v448,v0,v1,v3,v4] (.node [v36,v353,v0,v1,v3,v4] (.node [v36,v449,v0,v1,v3,v4] .nil .nil) .nil) (.node [v36,v105,v0,v1,v3,v4] .nil .nil)) (.node [v36,v126,v1,v133,v3,v4] (.node [v36,v113,v0,v1,v2,v3] (.node [v36,v106,v0,v1,v3,v4] .nil .nil) .nil) (.node [v36,v137,v371,v2,v3,v4] .nil .nil))) (.node [v36,v0,v200,v275,v3,v4] (.node [v36,v402,v1,v2,v3,v317] (.node [v36,v163,v1,v2,v174,v4] (.node [v36,v143,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v121,v1,v2,v3,v4] .nil .nil)) (.node [v36,v0,v119,v2,v3,v4] (.node [v36,v0,v409,v2,v3,v286] (.node [v36,v0,v6,v2,v160,v4] .nil .nil) .nil) (.node [v36,v0,v1,v209,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlr : everyKey (rowOK 4 tree_4) tree_5lllrlr = true := by decide +kernel
def tree_5lllrl : BinaryTree (List W) := .node [v450,v0,v1,v2,v3,v4] tree_5lllrll tree_5lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by
  change (_ && everyKey _ tree_5lllrll && everyKey _ tree_5lllrlr) = true
  rw [ok_tree_5lllrll, ok_tree_5lllrlr]
  decide +kernel
def tree_5lllrrl : BinaryTree (List W) := (.node [v36,v0,v1,v2,v3,v354] (.node [v36,v0,v1,v215,v3,v4] (.node [v36,v0,v1,v451,v3,v4] (.node [v36,v0,v1,v83,v3,v4] (.node [v36,v0,v1,v410,v3,v265] (.node [v36,v0,v1,v183,v4,v224] .nil .nil) .nil) (.node [v36,v0,v1,v452,v3,v4] .nil .nil)) (.node [v36,v0,v1,v176,v3,v4] (.node [v36,v0,v1,v453,v3,v4] (.node [v36,v0,v1,v454,v3,v4] .nil .nil) .nil) (.node [v36,v0,v1,v222,v3,v4] .nil .nil))) (.node [v36,v0,v1,v2,v91,v4] (.node [v36,v0,v1,v2,v313,v3] (.node [v36,v0,v1,v80,v3,v4] (.node [v36,v0,v1,v455,v3,v4] .nil .nil) .nil) (.node [v36,v0,v1,v2,v403,v260] .nil .nil)) (.node [v36,v0,v1,v2,v3,v456] (.node [v36,v0,v1,v2,v3,v8] (.node [v36,v0,v1,v2,v3,v248] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v357] .nil .nil)))) (.node [v36,v0,v1,v2,v3,v177] (.node [v36,v0,v1,v2,v3,v358] (.node [v36,v0,v1,v2,v3,v4] (.node [v36,v0,v1,v2,v3,v118] (.node [v36,v0,v1,v2,v3,v81] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v229] .nil .nil)) (.node [v36,v0,v1,v2,v3,v20] (.node [v36,v0,v1,v2,v3,v178] (.node [v36,v0,v1,v2,v3,v457] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v220] .nil .nil))) (.node [v36,v0,v1,v458,v3,v4] (.node [v36,v0,v1,v459,v3,v4] (.node [v36,v0,v1,v363,v3,v4] (.node [v36,v0,v1,v2,v3,v18] .nil .nil) .nil) (.node [v36,v0,v1,v460,v3,v4] .nil .nil)) (.node [v36,v1,v2,v3,v4,v149] (.node [v36,v129,v1,v2,v3,v4] (.node [v36,v0,v1,v3,v4,v92] .nil .nil) .nil) (.node [v461,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrl : everyKey (rowOK 4 tree_4) tree_5lllrrl = true := by decide +kernel
def tree_5lllrrr : BinaryTree (List W) := (.node [v462,v0,v1,v2,v3,v4] (.node [v463,v0,v1,v2,v3,v4] (.node [v464,v0,v1,v2,v3,v4] (.node [v465,v0,v1,v2,v3,v4] (.node [v466,v0,v1,v2,v3,v4] (.node [v467,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v468,v0,v1,v2,v3,v4] .nil .nil)) (.node [v469,v0,v1,v2,v3,v4] (.node [v470,v0,v1,v2,v3,v4] (.node [v471,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v472,v0,v1,v2,v3,v4] .nil .nil))) (.node [v473,v0,v1,v2,v3,v4] (.node [v474,v0,v1,v2,v3,v4] (.node [v475,v0,v1,v2,v3,v4] (.node [v476,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v477,v0,v1,v2,v3,v4] .nil .nil)) (.node [v43,v126,v1,v133,v3,v4] (.node [v478,v0,v1,v2,v3,v4] (.node [v479,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v43,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v480,v0,v1,v2,v3,v4] (.node [v481,v61,v0,v1,v2,v4] (.node [v41,v0,v200,v275,v3,v4] (.node [v482,v0,v1,v2,v3,v4] (.node [v483,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v4] .nil .nil)) (.node [v481,v0,v1,v2,v180,v4] (.node [v481,v77,v0,v1,v2,v4] (.node [v481,v74,v0,v1,v2,v4] .nil .nil) .nil) (.node [v481,v0,v1,v2,v233,v4] .nil .nil))) (.node [v45,v163,v1,v2,v174,v4] (.node [v484,v0,v1,v2,v3,v4] (.node [v485,v0,v1,v2,v3,v4] (.node [v486,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v487,v0,v1,v2,v3,v4] .nil .nil)) (.node [v488,v489,v0,v1,v2,v3] (.node [v45,v0,v1,v2,v3,v4] .nil .nil) (.node [v488,v369,v0,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrr : everyKey (rowOK 4 tree_4) tree_5lllrrr = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := .node [v490,v0,v1,v2,v3,v4] tree_5lllrrl tree_5lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by
  change (_ && everyKey _ tree_5lllrrl && everyKey _ tree_5lllrrr) = true
  rw [ok_tree_5lllrrl, ok_tree_5lllrrr]
  decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v36,v0,v1,v189,v2,v3] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v23,v491,v1,v2,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrlll : BinaryTree (List W) := (.node [v48,v52,v0,v1,v2,v3] (.node [v492,v0,v1,v2,v3,v4] (.node [v493,v0,v1,v2,v3,v178] (.node [v488,v0,v1,v2,v3,v443] (.node [v488,v0,v1,v2,v3,v392] (.node [v488,v57,v0,v1,v2,v3] .nil .nil) .nil) (.node [v493,v0,v1,v2,v3,v4] .nil .nil)) (.node [v494,v0,v1,v2,v3,v220] (.node [v494,v0,v1,v2,v3,v4] (.node [v495,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v496,v0,v1,v2,v3,v4] .nil .nil))) (.node [v44,v0,v1,v2,v3,v4] (.node [v497,v1,v2,v3,v4,v149] (.node [v497,v0,v1,v2,v3,v4] (.node [v492,v0,v1,v2,v3,v177] .nil .nil) .nil) (.node [v44,v402,v1,v2,v3,v317] .nil .nil)) (.node [v40,v0,v1,v410,v3,v265] (.node [v498,v0,v1,v3,v4,v92] (.node [v498,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v40,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v47,v121,v1,v2,v3,v4] (.node [v48,v0,v1,v2,v91,v4] (.node [v48,v105,v0,v1,v3,v4] (.node [v48,v79,v2,v3,v4,v96] (.node [v48,v67,v0,v1,v2,v4] .nil .nil) .nil) (.node [v48,v0,v1,v80,v3,v4] .nil .nil)) (.node [v47,v53,v0,v1,v2,v3] (.node [v48,v0,v1,v2,v3,v4] (.node [v48,v0,v1,v2,v3,v81] .nil .nil) .nil) (.node [v47,v120,v0,v2,v3,v4] .nil .nil))) (.node [v47,v129,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v3,v118] (.node [v47,v0,v1,v183,v4,v224] (.node [v47,v0,v119,v2,v3,v4] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3,v4] .nil .nil)) (.node [v499,v0,v1,v2,v3,v4] (.node [v500,v0,v1,v2,v3,v4] (.node [v501,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v502,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlll : everyKey (rowOK 4 tree_4) tree_5llrlll = true := by decide +kernel
def tree_5llrllr : BinaryTree (List W) := (.node [v396,v397,v1,v2,v3,v90] (.node [v503,v0,v504,v1,v2,v3] (.node [v505,v0,v1,v2,v506,v3] (.node [v507,v0,v1,v2,v3,v4] (.node [v508,v0,v1,v2,v3,v4] (.node [v509,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v510,v0,v1,v2,v3,v4] .nil .nil)) (.node [v511,v0,v512,v1,v2,v3] (.node [v513,v0,v1,v2,v3,v4] (.node [v514,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v515,v0,v1,v2,v3,v4] .nil .nil))) (.node [v396,v282,v397,v1,v2,v3] (.node [v396,v86,v397,v1,v2,v3] (.node [v396,v84,v397,v1,v2,v3] (.node [v396,v61,v397,v1,v2,v3] .nil .nil) .nil) (.node [v396,v167,v1,v2,v3,v4] .nil .nil)) (.node [v396,v397,v1,v2,v3,v5] (.node [v396,v397,v1,v83,v2,v3] (.node [v396,v516,v1,v2,v3,v5] .nil .nil) .nil) (.node [v396,v397,v1,v2,v3,v290] .nil .nil)))) (.node [v394,v395,v84,v0,v2,v3] (.node [v396,v1,v2,v3,v149,v5] (.node [v396,v517,v1,v2,v3,v5] (.node [v396,v35,v1,v2,v3,v5] (.node [v396,v397,v1,v2,v3,v88] .nil .nil) .nil) (.node [v396,v1,v2,v3,v81,v5] .nil .nil)) (.node [v518,v0,v1,v2,v3,v4] (.node [v519,v0,v1,v2,v3,v4] (.node [v520,v86,v1,v2,v3,v4] .nil .nil) .nil) (.node [v394,v61,v395,v0,v2,v3] .nil .nil))) (.node [v394,v395,v0,v2,v3,v148] (.node [v394,v395,v0,v2,v3,v146] (.node [v394,v395,v0,v83,v2,v3] (.node [v394,v395,v86,v0,v2,v3] .nil .nil) .nil) (.node [v394,v395,v0,v2,v3,v5] .nil .nil)) (.node [v394,v521,v0,v2,v3,v5] (.node [v394,v395,v0,v2,v3,v88] (.node [v394,v395,v0,v2,v3,v90] .nil .nil) .nil) (.node [v394,v34,v0,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllr : everyKey (rowOK 4 tree_4) tree_5llrllr = true := by decide +kernel
def tree_5llrll : BinaryTree (List W) := .node [v522,v0,v1,v2,v3,v4] tree_5llrlll tree_5llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by
  change (_ && everyKey _ tree_5llrlll && everyKey _ tree_5llrllr) = true
  rw [ok_tree_5llrlll, ok_tree_5llrllr]
  decide +kernel
def tree_5llrlrl : BinaryTree (List W) := (.node [v398,v33,v0,v1,v3,v5] (.node [v523,v524,v0,v1,v2,v3] (.node [v525,v0,v1,v2,v3,v5] (.node [v394,v0,v2,v3,v4,v98] (.node [v394,v0,v526,v2,v3,v5] (.node [v394,v0,v527,v2,v3,v5] .nil .nil) .nil) (.node [v528,v0,v1,v2,v3,v5] .nil .nil)) (.node [v529,v0,v1,v2,v3,v4] (.node [v530,v84,v0,v2,v3,v4] (.node [v531,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v532,v0,v1,v2,v3,v4] .nil .nil))) (.node [v398,v399,v0,v1,v111,v3] (.node [v398,v399,v86,v0,v1,v3] (.node [v398,v399,v84,v0,v1,v3] (.node [v398,v61,v399,v0,v1,v3] .nil .nil) .nil) (.node [v398,v399,v0,v1,v83,v3] .nil .nil)) (.node [v398,v399,v0,v1,v3,v90] (.node [v398,v399,v0,v1,v3,v112] (.node [v398,v399,v0,v1,v3,v5] .nil .nil) .nil) (.node [v398,v399,v0,v1,v3,v88] .nil .nil)))) (.node [v377,v378,v0,v1,v83,v2] (.node [v398,v0,v1,v3,v92,v5] (.node [v398,v0,v1,v533,v3,v5] (.node [v398,v0,v1,v534,v3,v5] (.node [v398,v0,v1,v222,v3,v4] .nil .nil) .nil) (.node [v398,v0,v1,v3,v118,v5] .nil .nil)) (.node [v377,v378,v84,v0,v1,v2] (.node [v377,v378,v61,v0,v1,v2] (.node [v535,v0,v1,v83,v3,v4] .nil .nil) .nil) (.node [v377,v378,v86,v0,v1,v2] .nil .nil))) (.node [v377,v378,v0,v1,v2,v88] (.node [v377,v378,v0,v1,v2,v82] (.node [v377,v378,v0,v1,v2,v5] (.node [v377,v378,v0,v1,v2,v87] .nil .nil) .nil) (.node [v377,v378,v0,v1,v2,v90] .nil .nil)) (.node [v377,v0,v1,v2,v536,v5] (.node [v377,v24,v0,v1,v2,v5] (.node [v377,v537,v0,v1,v2,v5] .nil .nil) .nil) (.node [v377,v0,v1,v2,v538,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrl : everyKey (rowOK 4 tree_4) tree_5llrlrl = true := by decide +kernel
def tree_5llrlrr : BinaryTree (List W) := (.node [v39,v0,v1,v2,v3,v161] (.node [v39,v61,v0,v1,v2,v3] (.node [v539,v0,v1,v2,v3,v4] (.node [v540,v0,v1,v2,v3,v5] (.node [v541,v0,v1,v2,v3,v5] (.node [v377,v1,v2,v3,v149,v5] .nil .nil) .nil) (.node [v542,v0,v1,v2,v3,v4] .nil .nil)) (.node [v543,v0,v1,v2,v3,v5] (.node [v544,v0,v1,v2,v3,v5] (.node [v545,v61,v0,v1,v2,v4] .nil .nil) .nil) (.node [v39,v56,v0,v1,v2,v3] .nil .nil))) (.node [v39,v0,v1,v2,v3,v546] (.node [v39,v0,v6,v2,v160,v5] (.node [v39,v86,v0,v1,v2,v3] (.node [v39,v84,v0,v1,v2,v3] .nil .nil) .nil) (.node [v39,v0,v1,v83,v2,v3] .nil .nil)) (.node [v39,v0,v1,v2,v3,v90] (.node [v39,v0,v1,v2,v3,v547] (.node [v39,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v39,v0,v1,v2,v3,v88] .nil .nil)))) (.node [v52,v84,v0,v1,v2,v3] (.node [v489,v0,v1,v2,v506,v3] (.node [v489,v0,v504,v1,v2,v3] (.node [v489,v524,v0,v1,v2,v3] (.node [v489,v57,v0,v1,v2,v3] .nil .nil) .nil) (.node [v489,v0,v512,v1,v2,v3] .nil .nil)) (.node [v52,v79,v2,v3,v5,v96] (.node [v52,v67,v0,v1,v2,v5] (.node [v52,v61,v0,v1,v2,v3] .nil .nil) .nil) (.node [v52,v105,v0,v1,v3,v5] .nil .nil))) (.node [v52,v0,v1,v2,v3,v307] (.node [v52,v0,v1,v80,v3,v5] (.node [v52,v0,v1,v83,v2,v3] (.node [v52,v86,v0,v1,v2,v3] .nil .nil) .nil) (.node [v52,v0,v1,v2,v91,v5] .nil .nil)) (.node [v52,v0,v1,v2,v3,v88] (.node [v52,v0,v1,v2,v3,v90] (.node [v52,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v53,v61,v0,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrr : everyKey (rowOK 4 tree_4) tree_5llrlrr = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := .node [v377,v0,v1,v2,v4,v227] tree_5llrlrl tree_5llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by
  change (_ && everyKey _ tree_5llrlrl && everyKey _ tree_5llrlrr) = true
  rw [ok_tree_5llrlrl, ok_tree_5llrlrr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v394,v0,v1,v3,v92,v5] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrll : BinaryTree (List W) := (.node [v548,v0,v1,v2,v3,v5] (.node [v53,v0,v1,v2,v3,v88] (.node [v53,v0,v1,v183,v5,v224] (.node [v53,v121,v1,v2,v3,v5] (.node [v53,v86,v0,v1,v2,v3] (.node [v53,v120,v0,v2,v3,v5] .nil .nil) .nil) (.node [v53,v0,v119,v2,v3,v5] .nil .nil)) (.node [v53,v0,v1,v2,v3,v5] (.node [v53,v0,v1,v2,v3,v124] (.node [v53,v0,v1,v83,v2,v3] .nil .nil) .nil) (.node [v53,v0,v1,v2,v3,v90] .nil .nil))) (.node [v51,v0,v1,v2,v3,v161] (.node [v51,v0,v1,v2,v3,v90] (.node [v51,v0,v1,v2,v3,v5] (.node [v53,v129,v1,v2,v3,v5] .nil .nil) .nil) (.node [v51,v0,v1,v2,v3,v88] .nil .nil)) (.node [v549,v0,v1,v2,v3,v5] (.node [v550,v0,v1,v2,v3,v5] (.node [v551,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v549,v0,v1,v2,v3,v90] .nil .nil)))) (.node [v56,v0,v6,v2,v160,v4] (.node [v57,v0,v1,v2,v3,v4] (.node [v57,v0,v1,v2,v3] (.node [v552,v0,v1,v2,v3,v5] (.node [v548,v0,v1,v2,v3,v88] .nil .nil) .nil) (.node [v57,v0,v1,v2,v3,v553] .nil .nil)) (.node [v554,v0,v1,v2,v3,v4] (.node [v57,v0,v1,v2,v3,v555] (.node [v57,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v556,v0,v1,v2,v3,v4] .nil .nil))) (.node [v56,v0,v1,v2,v3,v4] (.node [v56,v0,v1,v2,v3,v8] (.node [v56,v0,v557,v1,v2,v4] (.node [v56,v0,v558,v2,v3,v4] .nil .nil) .nil) (.node [v56,v0,v1,v2,v3,v250] .nil .nil)) (.node [v56,v0,v73,v2,v3,v4] (.node [v56,v0,v1,v2,v139,v4] (.node [v56,v0,v1,v2,v3,v559] .nil .nil) .nil) (.node [v560,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrll : everyKey (rowOK 4 tree_4) tree_5llrrll = true := by decide +kernel
def tree_5llrrlr : BinaryTree (List W) := (.node [v60,v0,v1,v2,v3,v267] (.node [v561,v0,v1,v2,v3,v4] (.node [v562,v157,v1,v2,v3,v4] (.node [v563,v0,v1,v2,v3,v8] (.node [v564,v0,v1,v2,v3,v4] (.node [v565,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v563,v0,v1,v2,v3,v4] .nil .nil)) (.node [v566,v0,v1,v2,v3,v4] (.node [v567,v0,v1,v2,v3,v4] (.node [v568,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v569,v0,v1,v2,v3,v4] .nil .nil))) (.node [v60,v58,v59,v1,v2,v4] (.node [v570,v0,v1,v2,v3,v4] (.node [v571,v0,v1,v2,v3,v4] (.node [v572,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v573,v0,v1,v2,v3,v4] .nil .nil)) (.node [v60,v0,v574,v2,v3,v4] (.node [v60,v0,v575,v1,v2,v4] (.node [v60,v157,v1,v2,v3,v4] .nil .nil) .nil) (.node [v60,v0,v1,v2,v3,v248] .nil .nil)))) (.node [v576,v0,v1,v2,v3,v4] (.node [v60,v0,v17,v2,v3,v4] (.node [v60,v0,v1,v2,v3,v178] (.node [v60,v0,v1,v2,v3,v270] (.node [v60,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v60,v0,v1,v2,v158,v4] .nil .nil)) (.node [v577,v0,v1,v2,v3,v4] (.node [v578,v0,v1,v2,v3,v4] (.node [v60,v579,v1,v2,v3,v4] .nil .nil) .nil) (.node [v580,v0,v1,v2,v3,v4] .nil .nil))) (.node [v58,v157,v1,v2,v3,v4] (.node [v58,v74,v0,v1,v2,v4] (.node [v58,v61,v59,v1,v2,v4] (.node [v581,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v58,v84,v59,v1,v2,v4] .nil .nil)) (.node [v58,v0,v1,v2,v180,v4] (.node [v58,v167,v1,v2,v3,v4] (.node [v58,v86,v59,v1,v2,v4] .nil .nil) .nil) (.node [v58,v0,v1,v2,v139,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrlr : everyKey (rowOK 4 tree_4) tree_5llrrlr = true := by decide +kernel
def tree_5llrrl : BinaryTree (List W) := .node [v582,v0,v1,v2,v3,v4] tree_5llrrll tree_5llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by
  change (_ && everyKey _ tree_5llrrll && everyKey _ tree_5llrrlr) = true
  rw [ok_tree_5llrrll, ok_tree_5llrrlr]
  decide +kernel
def tree_5llrrrl : BinaryTree (List W) := (.node [v63,v69,v84,v0,v2,v4] (.node [v58,v59,v1,v2,v178,v5] (.node [v58,v59,v1,v2,v248,v5] (.node [v58,v583,v1,v2,v4,v5] (.node [v58,v289,v59,v1,v2,v4] (.node [v58,v0,v17,v2,v3,v4] .nil .nil) .nil) (.node [v58,v59,v1,v83,v2,v4] .nil .nil)) (.node [v58,v59,v1,v2,v4,v90] (.node [v58,v59,v1,v2,v4,v300] (.node [v58,v59,v1,v2,v4,v5] .nil .nil) .nil) (.node [v58,v59,v1,v2,v4,v88] .nil .nil))) (.node [v584,v0,v1,v2,v3,v248] (.node [v585,v0,v1,v2,v3,v4] (.node [v586,v86,v1,v2,v3,v4] (.node [v58,v16,v1,v2,v4,v5] .nil .nil) .nil) (.node [v587,v397,v1,v2,v3,v5] .nil .nil)) (.node [v588,v0,v1,v2,v3,v4] (.node [v589,v0,v73,v2,v3,v4] (.node [v584,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v63,v61,v69,v0,v2,v4] .nil .nil)))) (.node [v63,v76,v0,v2,v3,v4] (.node [v63,v69,v0,v2,v4,v5] (.node [v63,v69,v0,v83,v2,v4] (.node [v63,v69,v0,v151,v2,v4] (.node [v63,v69,v86,v0,v2,v4] .nil .nil) .nil) (.node [v63,v69,v0,v2,v152,v4] .nil .nil)) (.node [v63,v69,v0,v2,v4,v90] (.node [v63,v69,v0,v2,v4,v154] (.node [v63,v69,v0,v2,v4,v155] .nil .nil) .nil) (.node [v63,v69,v0,v2,v4,v88] .nil .nil))) (.node [v590,v0,v1,v2,v3,v4] (.node [v63,v0,v75,v2,v4,v5] (.node [v63,v0,v1,v2,v4,v227] (.node [v63,v10,v0,v2,v4,v5] .nil .nil) .nil) (.node [v63,v0,v73,v2,v3,v4] .nil .nil)) (.node [v591,v84,v0,v2,v3,v4] (.node [v592,v0,v1,v2,v3,v4] (.node [v593,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v594,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrl : everyKey (rowOK 4 tree_4) tree_5llrrrl = true := by decide +kernel
def tree_5llrrrr : BinaryTree (List W) := (.node [v595,v0,v1,v2,v3,v4] (.node [v62,v596,v0,v1,v2,v4] (.node [v378,v0,v1,v2,v139,v4] (.node [v378,v24,v0,v1,v2,v5] (.node [v597,v0,v1,v3,v265,v5] (.node [v598,v0,v1,v2,v3,v599] .nil .nil) .nil) (.node [v378,v0,v1,v600,v2,v5] .nil .nil)) (.node [v601,v0,v1,v2,v4,v88] (.node [v602,v0,v1,v2,v3,v4] (.node [v378,v0,v1,v3,v92,v5] .nil .nil) .nil) (.node [v62,v70,v341,v0,v1,v4] .nil .nil))) (.node [v603,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v2,v4,v227] (.node [v62,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v226,v3,v4] .nil .nil) .nil) (.node [v62,v0,v1,v604,v3,v4] .nil .nil)) (.node [v605,v0,v1,v2,v3,v4] (.node [v606,v0,v1,v2,v3,v4] (.node [v607,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v608,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v61,v100,v94,v0,v3,v4] (.node [v61,v67,v0,v1,v2,v4] (.node [v609,v0,v1,v2,v3,v4] (.node [v610,v0,v1,v2,v3,v4] (.node [v610,v67,v0,v1,v2,v4] .nil .nil) .nil) (.node [v61,v70,v341,v0,v1,v4] .nil .nil)) (.node [v61,v79,v2,v3,v4,v96] (.node [v61,v108,v0,v1,v3,v4] (.node [v61,v77,v0,v1,v2,v4] .nil .nil) .nil) (.node [v61,v400,v401,v1,v3,v4] .nil .nil))) (.node [v61,v611,v0,v1,v2,v4] (.node [v61,v113,v0,v1,v2,v3] (.node [v61,v596,v0,v1,v2,v4] (.node [v61,v105,v0,v1,v3,v4] .nil .nil) .nil) (.node [v61,v126,v1,v133,v3,v4] .nil .nil)) (.node [v61,v120,v0,v2,v3,v4] (.node [v61,v137,v371,v2,v3,v4] .nil .nil) (.node [v61,v143,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrr : everyKey (rowOK 4 tree_4) tree_5llrrrr = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := .node [v612,v0,v1,v2,v3,v4] tree_5llrrrl tree_5llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by
  change (_ && everyKey _ tree_5llrrrl && everyKey _ tree_5llrrrr) = true
  rw [ok_tree_5llrrrl, ok_tree_5llrrrr]
  decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v58,v0,v1,v2,v158,v4] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v53,v84,v0,v1,v2,v3] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v488,v323,v0,v1,v2,v3] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrllll : BinaryTree (List W) := (.node [v61,v0,v1,v2,v313,v3] (.node [v61,v0,v409,v2,v3,v286] (.node [v61,v0,v200,v275,v3,v4] (.node [v61,v121,v1,v2,v3,v4] (.node [v61,v402,v1,v2,v3,v317] (.node [v61,v613,v0,v1,v2,v4] .nil .nil) .nil) (.node [v61,v614,v1,v2,v3,v4] .nil .nil)) (.node [v61,v0,v557,v1,v2,v4] (.node [v61,v0,v6,v2,v160,v4] (.node [v61,v0,v575,v1,v2,v4] .nil .nil) .nil) (.node [v61,v0,v574,v2,v3,v4] .nil .nil))) (.node [v61,v0,v1,v189,v2,v3] (.node [v61,v0,v615,v2,v3,v4] (.node [v61,v0,v119,v2,v3,v4] (.node [v61,v0,v616,v2,v3,v4] .nil .nil) .nil) (.node [v61,v0,v1,v209,v2,v3] .nil .nil)) (.node [v61,v0,v1,v410,v3,v265] (.node [v61,v0,v1,v617,v2,v4] (.node [v61,v0,v1,v183,v4,v224] .nil .nil) .nil) (.node [v61,v0,v1,v80,v3,v4] .nil .nil)))) (.node [v61,v0,v1,v2,v3,v618] (.node [v61,v0,v1,v2,v3,v267] (.node [v61,v0,v1,v2,v91,v4] (.node [v61,v0,v1,v2,v619,v4] (.node [v61,v0,v1,v2,v403,v260] .nil .nil) .nil) (.node [v61,v0,v1,v2,v3,v248] .nil .nil)) (.node [v61,v0,v1,v2,v3,v81] (.node [v61,v0,v1,v2,v3,v250] (.node [v61,v0,v1,v2,v3,v8] .nil .nil) .nil) (.node [v61,v0,v1,v2,v3,v118] .nil .nil))) (.node [v61,v0,v1,v2,v3,v178] (.node [v61,v0,v1,v2,v3,v559] (.node [v61,v0,v1,v2,v3,v620] (.node [v61,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v61,v0,v1,v2,v3,v270] .nil .nil)) (.node [v61,v0,v1,v2,v3,v177] (.node [v61,v0,v1,v2,v3,v220] (.node [v61,v0,v1,v2,v3,v20] .nil .nil) .nil) (.node [v61,v0,v1,v2,v3,v18] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllll : everyKey (rowOK 4 tree_4) tree_5lrllll = true := by decide +kernel
def tree_5lrlllr : BinaryTree (List W) := (.node [v621,v0,v1,v2,v3,v4] (.node [v61,v0,v622,v2,v3,v4] (.node [v61,v0,v1,v2,v623,v4] (.node [v61,v0,v1,v2,v624,v4] (.node [v61,v0,v1,v2,v139,v4] (.node [v61,v0,v1,v2,v625,v4] .nil .nil) .nil) (.node [v61,v0,v1,v2,v158,v4] .nil .nil)) (.node [v61,v0,v1,v2,v4,v88] (.node [v61,v0,v1,v2,v4,v227] (.node [v61,v0,v1,v2,v4,v626] .nil .nil) .nil) (.node [v61,v0,v1,v3,v4,v92] .nil .nil))) (.node [v61,v1,v2,v3,v4,v149] (.node [v61,v627,v1,v2,v3,v4] (.node [v61,v0,v17,v2,v3,v4] (.node [v61,v0,v628,v2,v3,v4] .nil .nil) .nil) (.node [v61,v129,v1,v2,v3,v4] .nil .nil)) (.node [v629,v0,v1,v2,v3,v4] (.node [v630,v0,v1,v2,v3,v4] (.node [v631,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v621,v0,v1,v2,v91,v4] .nil .nil)))) (.node [v632,v0,v1,v2,v3,v4] (.node [v633,v0,v1,v2,v3,v4] (.node [v634,v0,v1,v2,v3,v4] (.node [v635,v0,v1,v2,v3,v4] (.node [v636,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v637,v0,v1,v2,v3,v4] .nil .nil)) (.node [v638,v0,v1,v2,v3,v4] (.node [v639,v0,v1,v2,v4,v88] (.node [v640,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v641,v0,v1,v2,v4,v88] .nil .nil))) (.node [v70,v341,v0,v1,v4,v5] (.node [v70,v341,v0,v1,v83,v4] (.node [v70,v341,v86,v0,v1,v4] (.node [v70,v341,v84,v0,v1,v4] .nil .nil) .nil) (.node [v70,v341,v0,v1,v122,v4] .nil .nil)) (.node [v70,v341,v0,v1,v4,v88] (.node [v70,v341,v0,v1,v4,v90] (.node [v70,v341,v0,v1,v4,v123] .nil .nil) .nil) (.node [v70,v27,v0,v1,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllr : everyKey (rowOK 4 tree_4) tree_5lrlllr = true := by decide +kernel
def tree_5lrlll : BinaryTree (List W) := .node [v61,v0,v1,v2,v642,v4] tree_5lrllll tree_5lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by
  change (_ && everyKey _ tree_5lrllll && everyKey _ tree_5lrlllr) = true
  rw [ok_tree_5lrllll, ok_tree_5lrlllr]
  decide +kernel
def tree_5lrllrl : BinaryTree (List W) := (.node [v74,v69,v0,v1,v2,v4] (.node [v67,v84,v0,v1,v2,v4] (.node [v70,v0,v1,v3,v18,v5] (.node [v70,v0,v1,v2,v4,v227] (.node [v70,v0,v1,v2,v233,v4] (.node [v70,v0,v1,v215,v3,v4] .nil .nil) .nil) (.node [v70,v0,v1,v643,v4,v5] .nil .nil)) (.node [v67,v79,v2,v4,v5,v96] (.node [v68,v0,v1,v2,v3,v4] (.node [v644,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v67,v105,v0,v1,v4,v5] .nil .nil))) (.node [v67,v0,v1,v2,v4,v307] (.node [v67,v0,v1,v80,v4,v5] (.node [v67,v0,v1,v83,v2,v4] (.node [v67,v86,v0,v1,v2,v4] .nil .nil) .nil) (.node [v67,v0,v1,v2,v81,v5] .nil .nil)) (.node [v67,v0,v1,v2,v4,v88] (.node [v67,v0,v1,v2,v4,v90] (.node [v67,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v645,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v646,v0,v1,v2,v4,v90] (.node [v74,v0,v1,v2,v4,v161] (.node [v74,v0,v1,v2,v160,v4] (.node [v74,v0,v1,v2,v3,v4] (.node [v74,v163,v0,v1,v2,v4] .nil .nil) .nil) (.node [v74,v0,v1,v2,v4,v88] .nil .nil)) (.node [v647,v0,v1,v2,v4,v88] (.node [v648,v0,v1,v2,v4,v5] (.node [v649,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v646,v0,v1,v2,v4,v5] .nil .nil))) (.node [v77,v0,v1,v2,v3,v4] (.node [v650,v0,v1,v83,v3,v4] (.node [v651,v0,v1,v2,v3,v4] (.node [v652,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v77,v0,v1,v2,v653,v4] .nil .nil)) (.node [v77,v0,v1,v2,v4,v88] (.node [v77,v0,v1,v2,v4,v5] (.node [v77,v0,v1,v2,v4] .nil .nil) .nil) (.node [v654,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrl : everyKey (rowOK 4 tree_4) tree_5lrllrl = true := by decide +kernel
def tree_5lrllrr : BinaryTree (List W) := (.node [v24,v0,v1,v2,v4,v5] (.node [v108,v86,v0,v1,v3,v4] (.node [v655,v108,v0,v1,v3,v4] (.node [v656,v0,v1,v2,v3,v4] (.node [v657,v0,v1,v2,v3,v4] (.node [v658,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v659,v0,v1,v2,v3,v4] .nil .nil)) (.node [v108,v85,v0,v1,v3,v4] (.node [v660,v0,v1,v2,v3,v4] (.node [v655,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v108,v84,v0,v1,v3,v4] .nil .nil))) (.node [v108,v0,v1,v3,v4,v89] (.node [v108,v0,v1,v3,v4,v5] (.node [v108,v0,v1,v403,v260,v5] (.node [v108,v0,v1,v83,v3,v4] .nil .nil) .nil) (.node [v108,v0,v1,v3,v4,v90] .nil .nil)) (.node [v24,v0,v1,v2,v403,v5] (.node [v661,v0,v1,v3,v4,v5] (.node [v108,v0,v1,v3,v4,v88] .nil .nil) .nil) (.node [v24,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v662,v0,v1,v2,v3,v4] (.node [v85,v0,v1,v2,v3,v4] (.node [v663,v0,v1,v2,v3,v4] (.node [v24,v0,v1,v2,v5] (.node [v24,v0,v1,v2,v260,v5] .nil .nil) .nil) (.node [v85,v0,v1,v2,v403,v260] .nil .nil)) (.node [v664,v0,v1,v2,v3,v4] (.node [v665,v0,v1,v2,v3,v4] (.node [v85,v0,v1,v3,v4,v92] .nil .nil) .nil) (.node [v666,v0,v198,v1,v3,v4] .nil .nil))) (.node [v667,v0,v1,v2,v3,v4] (.node [v668,v0,v1,v2,v3,v4] (.node [v669,v0,v1,v2,v3,v4] (.node [v670,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v671,v0,v1,v2,v3,v4] .nil .nil)) (.node [v672,v0,v2,v3,v4,v98] (.node [v673,v0,v1,v2,v3,v4] (.node [v674,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v79,v105,v3,v4,v5,v96] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrr : everyKey (rowOK 4 tree_4) tree_5lrllrr = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := .node [v675,v0,v1,v2,v3,v4] tree_5lrllrl tree_5lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by
  change (_ && everyKey _ tree_5lrllrl && everyKey _ tree_5lrllrr) = true
  rw [ok_tree_5lrllrl, ok_tree_5lrllrr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v70,v0,v1,v226,v3,v4] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrll : BinaryTree (List W) := (.node [v97,v135,v1,v2,v3,v4] (.node [v79,v2,v91,v4,v5,v96] (.node [v79,v83,v2,v3,v4,v96] (.node [v79,v0,v170,v2,v3,v4] (.node [v79,v167,v1,v2,v3,v4] (.node [v79,v86,v2,v3,v4,v96] .nil .nil) .nil) (.node [v79,v0,v2,v3,v4,v98] .nil .nil)) (.node [v79,v2,v311,v3,v4,v96] (.node [v79,v2,v313,v3,v5,v96] (.node [v79,v80,v3,v4,v5,v96] .nil .nil) .nil) (.node [v79,v2,v31,v3,v4,v5] .nil .nil))) (.node [v79,v2,v3,v4,v90,v96] (.node [v79,v2,v3,v4,v5,v96] (.node [v79,v2,v3,v4,v307,v96] (.node [v79,v2,v3,v81,v5,v96] .nil .nil) .nil) (.node [v79,v2,v3,v4,v315,v96] .nil .nil)) (.node [v676,v0,v1,v2,v3,v4] (.node [v79,v2,v3,v20,v5,v96] (.node [v79,v2,v3,v4,v88,v96] .nil .nil) .nil) (.node [v677,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v678,v0,v1,v2,v3,v4] (.node [v97,v1,v2,v3,v4,v96] (.node [v97,v0,v1,v2,v3,v4] (.node [v97,v86,v1,v2,v3,v4] (.node [v97,v137,v1,v2,v3,v4] .nil .nil) .nil) (.node [v97,v415,v1,v2,v3,v4] .nil .nil)) (.node [v679,v397,v1,v2,v3,v5] (.node [v680,v0,v1,v2,v3,v4] (.node [v681,v84,v0,v2,v3,v4] .nil .nil) .nil) (.node [v682,v395,v0,v2,v3,v5] .nil .nil))) (.node [v683,v0,v102,v1,v3,v4] (.node [v684,v0,v1,v2,v3,v4] (.node [v685,v0,v1,v2,v3,v4] (.node [v95,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v686,v0,v1,v2,v3,v4] .nil .nil)) (.node [v400,v0,v102,v1,v3,v4] (.node [v400,v86,v401,v1,v3,v4] (.node [v400,v84,v401,v1,v3,v4] .nil .nil) .nil) (.node [v400,v0,v198,v1,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrll : everyKey (rowOK 4 tree_4) tree_5lrlrll = true := by decide +kernel
def tree_5lrlrlr : BinaryTree (List W) := (.node [v101,v401,v1,v2,v3,v4] (.node [v400,v401,v1,v3,v4,v88] (.node [v400,v401,v1,v303,v3,v4] (.node [v400,v687,v1,v3,v4,v5] (.node [v400,v288,v401,v1,v3,v4] (.node [v400,v0,v1,v222,v3,v4] .nil .nil) .nil) (.node [v400,v401,v1,v83,v3,v4] .nil .nil)) (.node [v400,v401,v1,v3,v4,v305] (.node [v400,v401,v1,v3,v4,v306] (.node [v400,v401,v1,v3,v4,v5] .nil .nil) .nil) (.node [v400,v401,v1,v3,v4,v90] .nil .nil))) (.node [v101,v131,v1,v2,v3,v4] (.node [v688,v0,v1,v2,v3,v4] (.node [v689,v0,v1,v2,v3,v4] (.node [v400,v14,v1,v3,v4,v5] .nil .nil) .nil) (.node [v690,v0,v1,v2,v3,v4] .nil .nil)) (.node [v101,v0,v1,v2,v3,v4] (.node [v101,v86,v1,v2,v3,v4] (.node [v101,v126,v1,v2,v3,v4] .nil .nil) .nil) (.node [v101,v691,v1,v2,v3,v4] .nil .nil)))) (.node [v100,v94,v86,v0,v3,v4] (.node [v692,v0,v1,v2,v3,v4] (.node [v693,v0,v1,v2,v3,v4] (.node [v694,v0,v1,v2,v3,v4] (.node [v101,v415,v1,v2,v3,v4] .nil .nil) .nil) (.node [v695,v0,v1,v2,v3,v4] .nil .nil)) (.node [v100,v128,v94,v0,v3,v4] (.node [v696,v0,v1,v2,v3,v4] (.node [v697,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v100,v94,v84,v0,v3,v4] .nil .nil))) (.node [v100,v94,v0,v3,v4,v195] (.node [v100,v94,v0,v193,v3,v4] (.node [v100,v94,v0,v83,v3,v4] (.node [v100,v94,v0,v189,v3,v5] .nil .nil) .nil) (.node [v100,v94,v0,v3,v4,v5] .nil .nil)) (.node [v100,v94,v0,v3,v220,v5] (.node [v100,v94,v0,v3,v4,v88] (.node [v100,v94,v0,v3,v4,v90] .nil .nil) .nil) (.node [v100,v0,v12,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlr : everyKey (rowOK 4 tree_4) tree_5lrlrlr = true := by decide +kernel
def tree_5lrlrl : BinaryTree (List W) := .node [v400,v0,v1,v176,v3,v4] tree_5lrlrll tree_5lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by
  change (_ && everyKey _ tree_5lrlrll && everyKey _ tree_5lrlrlr) = true
  rw [ok_tree_5lrlrll, ok_tree_5lrlrlr]
  decide +kernel
def tree_5lrlrrl : BinaryTree (List W) := (.node [v341,v27,v0,v1,v4,v5] (.node [v399,v698,v0,v1,v3,v5] (.node [v699,v84,v0,v2,v3,v4] (.node [v700,v0,v1,v2,v3,v4] (.node [v100,v0,v2,v3,v4,v98] (.node [v100,v0,v701,v3,v4,v5] .nil .nil) .nil) (.node [v699,v128,v0,v2,v3,v4] .nil .nil)) (.node [v702,v0,v1,v2,v3,v4] (.node [v703,v0,v1,v2,v3,v4] (.node [v704,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v399,v33,v0,v1,v3,v5] .nil .nil))) (.node [v705,v0,v1,v2,v3,v4] (.node [v399,v1,v2,v3,v149,v5] (.node [v399,v0,v1,v706,v3,v5] (.node [v399,v707,v0,v1,v3,v5] .nil .nil) .nil) (.node [v708,v0,v1,v2,v3,v4] .nil .nil)) (.node [v444,v0,v198,v1,v3,v4] (.node [v444,v0,v102,v1,v3,v4] (.node [v444,v106,v0,v1,v3,v4] .nil .nil) .nil) (.node [v444,v0,v1,v226,v3,v4] .nil .nil)))) (.node [v105,v0,v1,v3,v4,v307] (.node [v105,v86,v0,v1,v3,v4] (.node [v341,v0,v1,v2,v158,v4] (.node [v341,v0,v1,v2,v139,v4] (.node [v341,v0,v1,v222,v3,v4] .nil .nil) .nil) (.node [v105,v84,v0,v1,v3,v4] .nil .nil)) (.node [v105,v0,v1,v91,v4,v5] (.node [v105,v0,v1,v709,v3,v4] (.node [v105,v0,v1,v83,v3,v4] .nil .nil) .nil) (.node [v105,v0,v1,v3,v81,v5] .nil .nil))) (.node [v710,v0,v1,v83,v3,v4] (.node [v105,v0,v1,v3,v4,v90] (.node [v105,v0,v1,v3,v4,v711] (.node [v105,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v105,v0,v1,v3,v4,v88] .nil .nil)) (.node [v104,v0,v1,v3,v4,v5] (.node [v712,v0,v1,v3,v4,v90] (.node [v712,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v104,v0,v1,v3,v4,v90] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrl : everyKey (rowOK 4 tree_4) tree_5lrlrrl = true := by decide +kernel
def tree_5lrlrrr : BinaryTree (List W) := (.node [v713,v0,v1,v83,v2,v4] (.node [v714,v0,v1,v2,v3,v4] (.node [v106,v0,v1,v83,v3,v4] (.node [v715,v0,v1,v2,v3,v4] (.node [v716,v0,v1,v3,v4,v5] (.node [v104,v0,v1,v3,v4,v161] .nil .nil) .nil) (.node [v717,v0,v1,v2,v3,v4] .nil .nil)) (.node [v106,v0,v1,v3,v4,v5] (.node [v106,v0,v1,v3,v4] (.node [v106,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v106,v0,v1,v3,v4,v718] .nil .nil))) (.node [v33,v0,v1,v2,v3,v5] (.node [v719,v0,v1,v2,v3,v4] (.node [v720,v0,v1,v2,v3,v4] (.node [v721,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v33,v0,v1,v410,v3,v5] .nil .nil)) (.node [v33,v0,v1,v3,v5] (.node [v33,v0,v1,v3,v265,v5] (.node [v33,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v722,v0,v1,v2,v4,v88] .nil .nil)))) (.node [v113,v0,v1,v83,v2,v3] (.node [v723,v0,v1,v2,v3,v5] (.node [v724,v0,v1,v2,v3,v5] (.node [v725,v0,v1,v2,v3,v4] (.node [v713,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v726,v0,v1,v2,v3,v4] .nil .nil)) (.node [v113,v86,v0,v1,v2,v3] (.node [v113,v84,v0,v1,v2,v3] (.node [v113,v116,v0,v1,v2,v3] .nil .nil) .nil) (.node [v113,v0,v1,v183,v5,v224] .nil .nil))) (.node [v727,v0,v1,v83,v2,v3] (.node [v113,v0,v1,v2,v3,v125] (.node [v113,v0,v1,v2,v3,v90] (.node [v113,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v113,v0,v1,v2,v3,v88] .nil .nil)) (.node [v728,v0,v1,v2,v3,v4] (.node [v727,v0,v1,v2,v3,v5] .nil .nil) (.node [v729,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrr : everyKey (rowOK 4 tree_4) tree_5lrlrrr = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := .node [v104,v0,v1,v3,v4,v88] tree_5lrlrrl tree_5lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by
  change (_ && everyKey _ tree_5lrlrrl && everyKey _ tree_5lrlrrr) = true
  rw [ok_tree_5lrlrrl, ok_tree_5lrlrrr]
  decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v100,v0,v1,v215,v3,v4] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v79,v84,v2,v3,v4,v96] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrlll : BinaryTree (List W) := (.node [v128,v0,v1,v219,v2,v3] (.node [v730,v0,v1,v2,v3,v4] (.node [v27,v0,v1,v183,v4,v5] (.node [v731,v0,v1,v2,v3,v4] (.node [v116,v0,v1,v2,v3,v18] (.node [v116,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v732,v0,v1,v2,v3,v4] .nil .nil)) (.node [v27,v0,v1,v4,v5] (.node [v27,v0,v1,v3,v4,v5] (.node [v27,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v27,v0,v1,v4,v5,v224] .nil .nil))) (.node [v733,v0,v1,v2,v3,v4] (.node [v734,v0,v1,v2,v3,v4] (.node [v735,v0,v1,v2,v3,v4] (.node [v736,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v737,v0,v1,v2,v3,v4] .nil .nil)) (.node [v128,v0,v1,v738,v2,v4] (.node [v128,v0,v198,v1,v3,v4] (.node [v739,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v128,v0,v1,v189,v2,v3] .nil .nil)))) (.node [v740,v0,v1,v2,v3,v4] (.node [v128,v0,v1,v741,v3,v4] (.node [v128,v0,v1,v2,v3,v220] (.node [v128,v0,v1,v2,v3,v247] (.node [v128,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v128,v0,v1,v2,v13,v4] .nil .nil)) (.node [v742,v0,v1,v2,v3,v4] (.node [v743,v0,v1,v2,v3,v4] (.node [v128,v0,v2,v199,v3,v4] .nil .nil) .nil) (.node [v744,v0,v1,v2,v3,v4] .nil .nil))) (.node [v94,v0,v1,v222,v3,v4] (.node [v94,v0,v12,v3,v4,v5] (.node [v94,v76,v0,v2,v3,v4] (.node [v745,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v94,v0,v198,v1,v3,v4] .nil .nil)) (.node [v94,v0,v73,v2,v3,v4] (.node [v94,v0,v269,v2,v3,v4] (.node [v94,v0,v1,v2,v13,v4] .nil .nil) .nil) (.node [v94,v0,v2,v199,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlll : everyKey (rowOK 4 tree_4) tree_5lrrlll = true := by decide +kernel
def tree_5lrrllr : BinaryTree (List W) := (.node [v746,v0,v1,v2,v3,v4] (.node [v131,v0,v1,v217,v2,v3] (.node [v131,v126,v1,v133,v3,v4] (.node [v747,v0,v1,v189,v2,v3] (.node [v748,v0,v1,v2,v3,v4] (.node [v749,v0,v1,v83,v3,v4] .nil .nil) .nil) (.node [v747,v0,v1,v2,v3,v4] .nil .nil)) (.node [v131,v0,v1,v273,v2,v4] (.node [v131,v0,v212,v2,v3,v4] (.node [v131,v0,v102,v1,v3,v4] .nil .nil) .nil) (.node [v131,v0,v1,v209,v2,v3] .nil .nil))) (.node [v131,v0,v1,v750,v3,v4] (.node [v131,v0,v1,v2,v3,v177] (.node [v131,v0,v1,v2,v3,v253] (.node [v131,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v131,v0,v1,v2,v15,v4] .nil .nil)) (.node [v751,v0,v1,v2,v3,v4] (.node [v131,v1,v2,v752,v3,v4] (.node [v131,v0,v2,v22,v3,v4] .nil .nil) .nil) (.node [v753,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v126,v0,v1,v222,v3,v4] (.node [v126,v175,v1,v2,v3,v4] (.node [v126,v157,v1,v2,v3,v4] (.node [v126,v84,v1,v133,v3,v4] (.node [v754,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v126,v86,v1,v133,v3,v4] .nil .nil)) (.node [v126,v0,v198,v1,v3,v4] (.node [v126,v0,v102,v1,v3,v4] (.node [v126,v167,v1,v2,v3,v4] .nil .nil) .nil) (.node [v126,v0,v1,v176,v3,v4] .nil .nil))) (.node [v126,v1,v83,v133,v3,v4] (.node [v126,v14,v1,v3,v4,v5] (.node [v126,v0,v2,v22,v3,v4] (.node [v126,v0,v1,v2,v15,v4] .nil .nil) .nil) (.node [v126,v1,v209,v133,v3,v5] .nil .nil)) (.node [v126,v1,v755,v3,v4,v5] (.node [v126,v1,v756,v3,v4,v5] (.node [v126,v1,v302,v133,v3,v4] .nil .nil) .nil) (.node [v126,v1,v133,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllr : everyKey (rowOK 4 tree_4) tree_5lrrllr = true := by decide +kernel
def tree_5lrrll : BinaryTree (List W) := .node [v94,v0,v757,v3,v4,v5] tree_5lrrlll tree_5lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by
  change (_ && everyKey _ tree_5lrrlll && everyKey _ tree_5lrrllr) = true
  rw [ok_tree_5lrrlll, ok_tree_5lrrllr]
  decide +kernel
def tree_5lrrlrl : BinaryTree (List W) := (.node [v69,v0,v2,v3,v4,v98] (.node [v758,v0,v1,v2,v3,v4] (.node [v759,v0,v1,v2,v3,v4] (.node [v760,v86,v1,v2,v3,v4] (.node [v126,v1,v133,v3,v177,v5] (.node [v126,v1,v133,v3,v4,v88] .nil .nil) .nil) (.node [v761,v0,v1,v83,v3,v4] .nil .nil)) (.node [v762,v0,v1,v209,v2,v3] (.node [v763,v0,v1,v2,v3,v4] (.node [v764,v397,v1,v2,v3,v5] .nil .nil) .nil) (.node [v762,v0,v1,v2,v3,v4] .nil .nil))) (.node [v765,v0,v1,v3,v4,v5] (.node [v766,v0,v1,v2,v3,v4] (.node [v767,v0,v1,v2,v3,v4] (.node [v768,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v769,v0,v1,v3,v4,v5] .nil .nil)) (.node [v69,v10,v0,v2,v4,v5] (.node [v770,v0,v1,v2,v3,v4] (.node [v771,v0,v1,v2,v139,v4] .nil .nil) .nil) (.node [v69,v0,v1,v2,v139,v4] .nil .nil)))) (.node [v395,v0,v73,v2,v3,v4] (.node [v772,v0,v1,v2,v3,v4] (.node [v773,v0,v1,v2,v3,v4] (.node [v774,v0,v1,v2,v3,v4] (.node [v69,v0,v2,v141,v4,v5] .nil .nil) .nil) (.node [v775,v0,v1,v2,v3,v4] .nil .nil)) (.node [v776,v1,v2,v3,v317,v5] (.node [v777,v0,v1,v2,v3,v778] (.node [v779,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v395,v34,v0,v2,v3,v5] .nil .nil))) (.node [v135,v0,v780,v2,v3,v4] (.node [v781,v0,v2,v3,v4,v90] (.node [v782,v0,v1,v2,v3,v4] (.node [v395,v1,v2,v3,v149,v5] .nil .nil) .nil) (.node [v135,v137,v371,v2,v3,v4] .nil .nil)) (.node [v135,v783,v1,v2,v3,v4] (.node [v135,v0,v2,v3,v4,v98] (.node [v135,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v784,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrl : everyKey (rowOK 4 tree_4) tree_5lrrlrl = true := by decide +kernel
def tree_5lrrlrr : BinaryTree (List W) := (.node [v84,v0,v409,v2,v3,v286] (.node [v84,v144,v0,v2,v3,v4] (.node [v785,v0,v1,v2,v3,v4] (.node [v786,v0,v1,v2,v3,v4] (.node [v787,v0,v1,v2,v3,v4] (.node [v788,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v785,v120,v0,v2,v3,v4] .nil .nil)) (.node [v84,v137,v371,v2,v3,v4] (.node [v789,v0,v1,v2,v3,v4] (.node [v790,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v84,v120,v0,v2,v3,v4] .nil .nil))) (.node [v84,v0,v200,v275,v3,v4] (.node [v84,v402,v1,v2,v3,v317] (.node [v84,v163,v1,v2,v174,v4] (.node [v84,v143,v1,v2,v3,v4] .nil .nil) .nil) (.node [v84,v121,v1,v2,v3,v4] .nil .nil)) (.node [v84,v0,v6,v2,v160,v4] (.node [v84,v0,v780,v2,v3,v4] (.node [v84,v0,v791,v2,v3,v4] .nil .nil) .nil) (.node [v84,v0,v558,v2,v3,v4] .nil .nil)))) (.node [v84,v0,v1,v792,v3,v4] (.node [v84,v0,v1,v189,v2,v3] (.node [v84,v0,v1,v738,v2,v4] (.node [v84,v0,v119,v2,v3,v4] (.node [v84,v0,v793,v2,v3,v4] .nil .nil) .nil) (.node [v84,v0,v1,v209,v2,v3] .nil .nil)) (.node [v84,v0,v1,v410,v3,v265] (.node [v84,v0,v1,v183,v4,v224] (.node [v84,v0,v1,v219,v2,v3] .nil .nil) .nil) (.node [v84,v0,v1,v80,v3,v4] .nil .nil))) (.node [v84,v0,v1,v2,v794,v4] (.node [v84,v0,v1,v2,v795,v4] (.node [v84,v0,v1,v2,v403,v260] (.node [v84,v0,v1,v2,v313,v3] .nil .nil) .nil) (.node [v84,v0,v1,v2,v91,v4] .nil .nil)) (.node [v84,v0,v1,v2,v3,v8] (.node [v84,v0,v1,v2,v3,v248] .nil .nil) (.node [v84,v0,v1,v2,v3,v250] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrr : everyKey (rowOK 4 tree_4) tree_5lrrlrr = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := .node [v796,v0,v1,v2,v3,v4] tree_5lrrlrl tree_5lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by
  change (_ && everyKey _ tree_5lrrlrl && everyKey _ tree_5lrrlrr) = true
  rw [ok_tree_5lrrlrl, ok_tree_5lrrlrr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v126,v1,v133,v3,v4,v90] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrll : BinaryTree (List W) := (.node [v84,v0,v797,v2,v3,v4] (.node [v84,v0,v1,v2,v3,v177] (.node [v84,v0,v1,v2,v3,v559] (.node [v84,v0,v1,v2,v3,v4] (.node [v84,v0,v1,v2,v3,v118] (.node [v84,v0,v1,v2,v3,v798] .nil .nil) .nil) (.node [v84,v0,v1,v2,v3,v799] .nil .nil)) (.node [v84,v0,v1,v2,v3,v247] (.node [v84,v0,v1,v2,v3,v20] (.node [v84,v0,v1,v2,v3,v178] .nil .nil) .nil) (.node [v84,v0,v1,v2,v3,v220] .nil .nil))) (.node [v84,v0,v1,v800,v3,v4] (.node [v84,v0,v1,v2,v801,v4] (.node [v84,v0,v1,v2,v802,v4] (.node [v84,v0,v1,v2,v3,v18] .nil .nil) .nil) (.node [v84,v0,v1,v2,v13,v4] .nil .nil)) (.node [v84,v0,v803,v2,v3,v4] (.node [v84,v0,v804,v2,v3,v4] (.node [v84,v0,v1,v3,v4,v92] .nil .nil) .nil) (.node [v84,v0,v73,v2,v3,v4] .nil .nil)))) (.node [v805,v0,v1,v2,v3,v4] (.node [v84,v0,v2,v3,v4,v90] (.node [v84,v0,v2,v3,v4,v806] (.node [v84,v0,v2,v3,v807,v4] (.node [v84,v0,v2,v199,v3,v4] .nil .nil) .nil) (.node [v84,v0,v2,v3,v4,v98] .nil .nil)) (.node [v808,v0,v1,v2,v3,v4] (.node [v84,v1,v2,v3,v4,v149] (.node [v84,v129,v1,v2,v3,v4] .nil .nil) .nil) (.node [v809,v0,v1,v2,v3,v4] .nil .nil))) (.node [v810,v0,v1,v2,v3,v4] (.node [v811,v0,v1,v2,v3,v4] (.node [v812,v0,v1,v2,v3,v4] (.node [v812,v0,v119,v2,v3,v4] .nil .nil) .nil) (.node [v813,v0,v1,v2,v3,v4] .nil .nil)) (.node [v814,v0,v1,v2,v3,v4] (.node [v815,v0,v1,v2,v3,v4] (.node [v816,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v817,v0,v2,v3,v4,v90] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrll : everyKey (rowOK 4 tree_4) tree_5lrrrll = true := by decide +kernel
def tree_5lrrrlr : BinaryTree (List W) := (.node [v120,v0,v83,v2,v3,v4] (.node [v137,v371,v2,v3,v4,v316] (.node [v137,v169,v1,v2,v3,v4] (.node [v137,v86,v371,v2,v3,v4] (.node [v818,v0,v1,v2,v3,v4] (.node [v819,v0,v2,v3,v4,v90] .nil .nil) .nil) (.node [v137,v171,v371,v2,v3,v4] .nil .nil)) (.node [v137,v371,v83,v2,v3,v4] (.node [v137,v0,v2,v3,v4,v98] (.node [v137,v0,v170,v2,v3,v4] .nil .nil) .nil) (.node [v137,v371,v2,v3,v4,v5] .nil .nil))) (.node [v137,v2,v31,v3,v4,v5] (.node [v137,v820,v2,v3,v4,v5] (.node [v137,v371,v2,v3,v4,v88] (.node [v137,v371,v2,v3,v4,v90] .nil .nil) .nil) (.node [v137,v1,v2,v3,v20,v5] .nil .nil)) (.node [v120,v121,v2,v3,v4,v5] (.node [v120,v86,v0,v2,v3,v4] (.node [v64,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v120,v0,v183,v4,v5,v224] .nil .nil)))) (.node [v76,v0,v1,v2,v3,v4] (.node [v120,v0,v2,v3,v4,v88] (.node [v120,v0,v2,v3,v4,v5] (.node [v120,v0,v2,v3,v4,v124] (.node [v120,v0,v2,v3,v118,v5] .nil .nil) .nil) (.node [v120,v0,v2,v3,v4,v90] .nil .nil)) (.node [v821,v0,v1,v2,v3,v4] (.node [v822,v0,v1,v2,v3,v4] (.node [v120,v129,v2,v3,v4,v5] .nil .nil) .nil) (.node [v76,v0,v200,v2,v3,v4] .nil .nil))) (.node [v823,v0,v2,v3,v4,v5] (.node [v76,v0,v2,v3,v4,v161] (.node [v76,v0,v2,v3,v4,v90] (.node [v76,v0,v2,v3,v160,v4] .nil .nil) .nil) (.node [v824,v0,v2,v3,v4,v5] .nil .nil)) (.node [v825,v0,v2,v3,v4,v88] (.node [v825,v0,v2,v3,v4,v5] (.node [v826,v0,v2,v3,v4,v90] .nil .nil) .nil) (.node [v827,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrlr : everyKey (rowOK 4 tree_4) tree_5lrrrlr = true := by decide +kernel
def tree_5lrrrl : BinaryTree (List W) := .node [v828,v0,v1,v2,v3,v4] tree_5lrrrll tree_5lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by
  change (_ && everyKey _ tree_5lrrrll && everyKey _ tree_5lrrrlr) = true
  rw [ok_tree_5lrrrll, ok_tree_5lrrrlr]
  decide +kernel
def tree_5lrrrrl : BinaryTree (List W) := (.node [v829,v1,v2,v3,v4,v5] (.node [v830,v0,v1,v2,v3,v4] (.node [v144,v0,v2,v3,v4,v90] (.node [v144,v0,v2,v3,v4] (.node [v144,v0,v1,v2,v3,v4] (.node [v144,v0,v831,v2,v3,v4] .nil .nil) .nil) (.node [v144,v0,v2,v3,v4,v5] .nil .nil)) (.node [v832,v0,v1,v2,v3,v4] (.node [v833,v0,v1,v2,v3,v4] (.node [v834,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v830,v143,v1,v2,v3,v4] .nil .nil))) (.node [v143,v1,v83,v2,v3,v4] (.node [v143,v86,v1,v2,v3,v4] (.node [v143,v145,v1,v2,v3,v4] (.node [v835,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v143,v409,v2,v3,v286,v5] .nil .nil)) (.node [v143,v1,v2,v3,v4,v90] (.node [v143,v1,v2,v3,v4,v147] (.node [v143,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v143,v1,v2,v3,v4,v88] .nil .nil)))) (.node [v836,v0,v1,v2,v3,v4] (.node [v34,v0,v2,v3,v5] (.node [v34,v0,v2,v3,v4,v5] (.node [v34,v0,v1,v2,v3,v5] (.node [v34,v0,v409,v2,v3,v5] .nil .nil) .nil) (.node [v34,v0,v2,v3,v286,v5] .nil .nil)) (.node [v837,v0,v1,v2,v3,v4] (.node [v838,v0,v1,v2,v3,v4] (.node [v839,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v840,v0,v1,v2,v3,v4] .nil .nil))) (.node [v841,v0,v1,v2,v3,v4] (.node [v145,v1,v2,v3,v4,v149] (.node [v145,v0,v1,v2,v3,v4] (.node [v145,v0,v409,v2,v3,v286] .nil .nil) .nil) (.node [v842,v0,v1,v2,v3,v4] .nil .nil)) (.node [v843,v0,v1,v2,v3,v4] (.node [v844,v0,v1,v2,v3,v4] (.node [v845,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v846,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrrl = true := by decide +kernel
def tree_5lrrrrr : BinaryTree (List W) := (.node [v847,v0,v1,v2,v3,v4] (.node [v848,v0,v1,v2,v3,v4] (.node [v10,v0,v2,v3,v4,v5] (.node [v10,v0,v6,v2,v4,v5] (.node [v849,v1,v2,v3,v4,v5] (.node [v850,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v10,v0,v1,v2,v4,v5] .nil .nil)) (.node [v851,v0,v1,v2,v3,v4] (.node [v10,v0,v2,v4,v5] (.node [v10,v0,v2,v160,v4,v5] .nil .nil) .nil) (.node [v852,v0,v1,v2,v3,v4] .nil .nil))) (.node [v853,v0,v1,v2,v3,v4] (.node [v142,v0,v1,v2,v3,v4] (.node [v142,v0,v6,v2,v160,v4] (.node [v854,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v855,v0,v1,v2,v3,v4] .nil .nil)) (.node [v856,v0,v1,v2,v3,v4] (.node [v857,v0,v1,v2,v3,v4] (.node [v858,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v159,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v163,v1,v2,v299,v174,v4] (.node [v163,v0,v1,v2,v139,v4] (.node [v163,v169,v1,v2,v3,v4] (.node [v163,v86,v1,v2,v174,v4] (.node [v859,v0,v1,v2,v158,v4] .nil .nil) .nil) (.node [v163,v0,v1,v2,v180,v4] .nil .nil)) (.node [v163,v297,v1,v2,v174,v4] (.node [v163,v16,v1,v2,v4,v5] (.node [v163,v0,v1,v2,v158,v4] .nil .nil) .nil) (.node [v163,v1,v83,v2,v174,v4] .nil .nil))) (.node [v163,v1,v2,v174,v4,v90] (.node [v163,v1,v2,v174,v4,v5] (.node [v163,v1,v2,v179,v4,v5] (.node [v163,v1,v2,v860,v4,v5] .nil .nil) .nil) (.node [v163,v1,v2,v174,v4,v298] .nil .nil)) (.node [v861,v0,v1,v2,v3,v4] (.node [v163,v1,v2,v174,v4,v88] .nil .nil) (.node [v862,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrrr = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := .node [v863,v0,v1,v2,v3,v4] tree_5lrrrrl tree_5lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by
  change (_ && everyKey _ tree_5lrrrrl && everyKey _ tree_5lrrrrr) = true
  rw [ok_tree_5lrrrrl, ok_tree_5lrrrrr]
  decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v864,v86,v1,v2,v3,v4] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v84,v0,v1,v2,v3,v81] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v116,v0,v1,v183,v4,v224] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v61,v163,v1,v2,v174,v4] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rlllll : BinaryTree (List W) := (.node [v865,v0,v1,v2,v3,v283] (.node [v866,v0,v1,v2,v3,v4] (.node [v867,v0,v1,v2,v3,v4] (.node [v157,v415,v1,v2,v3,v4] (.node [v157,v401,v1,v2,v3,v4] (.node [v157,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v157,v1,v2,v3,v174,v4] .nil .nil)) (.node [v868,v0,v1,v2,v3,v4] (.node [v869,v86,v1,v2,v3,v4] (.node [v870,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v871,v0,v1,v2,v3,v4] .nil .nil))) (.node [v872,v0,v1,v2,v3,v4] (.node [v873,v0,v1,v2,v3,v4] (.node [v874,v0,v1,v2,v3,v4] (.node [v875,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v876,v0,v1,v2,v3,v4] .nil .nil)) (.node [v877,v86,v1,v2,v3,v4] (.node [v878,v1,v2,v3,v4,v5] (.node [v879,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v880,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v881,v0,v1,v2,v3,v4] (.node [v402,v1,v2,v3,v149,v5] (.node [v402,v1,v83,v2,v3,v317] (.node [v402,v35,v1,v2,v3,v5] (.node [v402,v86,v1,v2,v3,v317] .nil .nil) .nil) (.node [v402,v1,v2,v3,v291,v317] .nil .nil)) (.node [v402,v1,v2,v3,v317,v88] (.node [v402,v1,v2,v3,v317,v90] (.node [v402,v1,v2,v3,v317,v5] .nil .nil) .nil) (.node [v882,v86,v1,v2,v3,v4] .nil .nil))) (.node [v883,v0,v1,v2,v3,v4] (.node [v884,v0,v1,v2,v3,v4] (.node [v885,v1,v2,v3,v317,v5] (.node [v886,v1,v2,v3,v317,v5] .nil .nil) .nil) (.node [v887,v0,v1,v2,v3,v4] .nil .nil)) (.node [v888,v0,v1,v2,v3,v4] (.node [v888,v121,v1,v2,v3,v4] (.node [v889,v1,v2,v3,v317,v5] .nil .nil) .nil) (.node [v86,v121,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllll : everyKey (rowOK 4 tree_4) tree_5rlllll = true := by decide +kernel
def tree_5rllllr : BinaryTree (List W) := (.node [v86,v0,v1,v2,v3,v8] (.node [v86,v0,v1,v189,v2,v3] (.node [v86,v0,v409,v2,v3,v286] (.node [v86,v0,v574,v2,v3,v4] (.node [v86,v0,v6,v2,v160,v4] (.node [v86,v0,v890,v2,v3,v4] .nil .nil) .nil) (.node [v86,v0,v212,v2,v3,v4] .nil .nil)) (.node [v86,v0,v1,v209,v2,v3] (.node [v86,v0,v1,v273,v2,v4] (.node [v86,v0,v119,v2,v3,v4] .nil .nil) .nil) (.node [v86,v0,v1,v217,v2,v3] .nil .nil))) (.node [v86,v0,v1,v2,v891,v3] (.node [v86,v0,v1,v80,v3,v4] (.node [v86,v0,v1,v410,v3,v265] (.node [v86,v0,v1,v183,v4,v224] .nil .nil) .nil) (.node [v86,v0,v1,v2,v313,v3] .nil .nil)) (.node [v86,v0,v1,v2,v3,v248] (.node [v86,v0,v1,v2,v91,v4] (.node [v86,v0,v1,v2,v403,v260] .nil .nil) .nil) (.node [v86,v0,v1,v2,v3,v267] .nil .nil)))) (.node [v86,v0,v1,v2,v3,v177] (.node [v86,v0,v1,v2,v3,v178] (.node [v86,v0,v1,v2,v3,v4] (.node [v86,v0,v1,v2,v3,v118] (.node [v86,v0,v1,v2,v3,v81] .nil .nil) .nil) (.node [v86,v0,v1,v2,v3,v270] .nil .nil)) (.node [v86,v0,v1,v2,v3,v220] (.node [v86,v0,v1,v2,v3,v20] (.node [v86,v0,v1,v2,v3,v280] .nil .nil) .nil) (.node [v86,v0,v1,v2,v3,v253] .nil .nil))) (.node [v86,v0,v2,v22,v3,v4] (.node [v86,v0,v1,v3,v4,v92] (.node [v86,v0,v1,v2,v15,v4] (.node [v86,v0,v1,v2,v3,v18] .nil .nil) .nil) (.node [v86,v0,v17,v2,v3,v4] .nil .nil)) (.node [v86,v892,v1,v2,v3,v4] (.node [v86,v783,v1,v2,v3,v4] (.node [v86,v0,v2,v3,v4,v284] .nil .nil) .nil) (.node [v86,v579,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllr : everyKey (rowOK 4 tree_4) tree_5rllllr = true := by decide +kernel
def tree_5rllll : BinaryTree (List W) := .node [v86,v0,v200,v275,v3,v4] tree_5rlllll tree_5rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by
  change (_ && everyKey _ tree_5rlllll && everyKey _ tree_5rllllr) = true
  rw [ok_tree_5rlllll, ok_tree_5rllllr]
  decide +kernel
def tree_5rlllrl : BinaryTree (List W) := (.node [v893,v0,v1,v2,v3,v4] (.node [v86,v1,v2,v3,v4,v894] (.node [v86,v1,v2,v752,v3,v4] (.node [v86,v129,v1,v2,v3,v4] (.node [v86,v319,v1,v2,v3,v4] (.node [v86,v895,v1,v2,v3,v4] .nil .nil) .nil) (.node [v86,v896,v1,v2,v3,v4] .nil .nil)) (.node [v86,v1,v2,v3,v4,v149] (.node [v86,v1,v2,v3,v4,v897] (.node [v86,v1,v2,v3,v898,v4] .nil .nil) .nil) (.node [v86,v1,v2,v3,v4,v899] .nil .nil))) (.node [v900,v0,v1,v2,v3,v4] (.node [v901,v0,v1,v2,v3,v4] (.node [v902,v0,v1,v2,v3,v4] (.node [v903,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v904,v0,v1,v2,v3,v4] .nil .nil)) (.node [v905,v0,v1,v2,v3,v4] (.node [v906,v129,v1,v2,v3,v4] (.node [v906,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v907,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v908,v0,v1,v2,v3,v4] (.node [v909,v0,v1,v2,v3,v4] (.node [v910,v0,v1,v2,v3,v4] (.node [v171,v0,v1,v2,v3,v4] (.node [v911,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v912,v0,v1,v2,v3,v4] .nil .nil)) (.node [v913,v0,v1,v2,v3,v4] (.node [v914,v0,v1,v2,v3,v4] (.node [v915,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v916,v0,v1,v2,v3,v4] .nil .nil))) (.node [v169,v1,v2,v3,v4,v96] (.node [v169,v59,v1,v2,v3,v4] (.node [v169,v0,v1,v2,v3,v4] (.node [v917,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v169,v1,v2,v3,v4,v894] .nil .nil)) (.node [v918,v0,v1,v2,v3,v4] (.node [v919,v0,v1,v2,v3,v4] (.node [v169,v1,v2,v3,v4,v920] .nil .nil) .nil) (.node [v921,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrl : everyKey (rowOK 4 tree_4) tree_5rlllrl = true := by decide +kernel
def tree_5rlllrr : BinaryTree (List W) := (.node [v922,v1,v2,v3,v4,v88] (.node [v167,v0,v1,v2,v3,v4] (.node [v923,v0,v1,v2,v3,v4] (.node [v924,v0,v1,v2,v3,v4] (.node [v175,v1,v2,v3,v4,v894] (.node [v175,v401,v1,v2,v3,v4] .nil .nil) .nil) (.node [v925,v0,v1,v2,v3,v4] .nil .nil)) (.node [v926,v0,v1,v2,v3,v4] (.node [v927,v1,v2,v3,v4,v5] (.node [v928,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v173,v0,v1,v2,v3,v4] .nil .nil))) (.node [v167,v1,v2,v3,v4,v894] (.node [v167,v1,v2,v3,v174,v4] (.node [v167,v371,v1,v2,v3,v4] (.node [v167,v401,v1,v2,v3,v4] .nil .nil) .nil) (.node [v167,v1,v2,v3,v4,v317] .nil .nil)) (.node [v929,v0,v1,v2,v3,v4] (.node [v930,v0,v1,v2,v3,v4] (.node [v167,v1,v2,v3,v4,v931] .nil .nil) .nil) (.node [v922,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v932,v1,v2,v3,v4,v5] (.node [v121,v1,v2,v3,v4,v124] (.node [v121,v1,v83,v2,v3,v4] (.node [v121,v1,v183,v4,v5,v224] (.node [v121,v119,v2,v3,v4,v5] .nil .nil) .nil) (.node [v121,v1,v2,v3,v118,v5] .nil .nil)) (.node [v121,v1,v2,v3,v4,v88] (.node [v121,v1,v2,v3,v4,v90] (.node [v121,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v614,v1,v2,v3,v4,v5] .nil .nil))) (.node [v11,v1,v2,v3,v160,v4] (.node [v933,v1,v2,v3,v4,v5] (.node [v934,v1,v2,v3,v4,v5] (.node [v935,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v11,v0,v1,v2,v3,v4] .nil .nil)) (.node [v11,v1,v2,v3,v4,v90] (.node [v11,v1,v2,v3,v4,v5] (.node [v11,v1,v2,v3,v4] .nil .nil) .nil) (.node [v11,v1,v2,v3,v4,v88] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrr : everyKey (rowOK 4 tree_4) tree_5rlllrr = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := .node [v175,v0,v1,v2,v3,v4] tree_5rlllrl tree_5rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by
  change (_ && everyKey _ tree_5rlllrl && everyKey _ tree_5rlllrr) = true
  rw [ok_tree_5rlllrl, ok_tree_5rlllrr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v86,v936,v1,v2,v3,v4] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrll : BinaryTree (List W) := (.node [v0,v289,v1,v2,v3,v4] (.node [v0,v282,v1,v2,v3,v4] (.node [v0,v937,v1,v2,v3,v4] (.node [v938,v1,v2,v3,v4,v88] (.node [v938,v1,v2,v3,v4,v5] (.node [v939,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v940,v1,v2,v3,v4] .nil .nil)) (.node [v0,v941,v1,v2,v3,v4] (.node [v0,v942,v1,v2,v3,v4] (.node [v0,v943,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v944,v1,v2,v3,v4] .nil .nil))) (.node [v0,v945,v1,v2,v3,v4] (.node [v0,v946,v1,v2,v3,v4] (.node [v0,v947,v1,v2,v3,v4] (.node [v0,v948,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v949,v1,v2,v3,v4] .nil .nil)) (.node [v0,v950,v1,v2,v3,v4] (.node [v0,v951,v1,v2,v3,v4] (.node [v0,v952,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v953,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v12,v3,v4,v5] (.node [v0,v954,v1,v2,v3,v4] (.node [v0,v955,v1,v2,v3,v4] (.node [v0,v956,v1,v2,v3,v4] (.node [v0,v957,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v958,v1,v2,v3,v4] .nil .nil)) (.node [v0,v12,v2,v3,v4,v5] (.node [v0,v12,v1,v3,v4,v5] (.node [v0,v12,v200,v3,v4,v5] .nil .nil) .nil) (.node [v0,v12,v275,v3,v4,v5] .nil .nil))) (.node [v0,v959,v1,v2,v3,v4] (.node [v0,v960,v1,v2,v3,v4] (.node [v0,v961,v1,v2,v4,v5] (.node [v0,v962,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v963,v1,v2,v3,v4] .nil .nil)) (.node [v0,v192,v1,v2,v3,v4] (.node [v0,v192,v200,v275,v3,v4] (.node [v0,v964,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v965,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrll : everyKey (rowOK 4 tree_4) tree_5rllrll = true := by decide +kernel
def tree_5rllrlr : BinaryTree (List W) := (.node [v0,v966,v1,v2,v3,v4] (.node [v0,v967,v1,v2,v3,v4] (.node [v0,v968,v1,v2,v3,v4] (.node [v0,v969,v1,v2,v3,v4] (.node [v0,v970,v1,v2,v3,v4] (.node [v0,v971,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v972,v1,v2,v3,v4] .nil .nil)) (.node [v0,v973,v1,v2,v3,v4] (.node [v0,v974,v1,v2,v3,v4] (.node [v0,v288,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v975,v1,v2,v3,v4] .nil .nil))) (.node [v0,v976,v1,v2,v3,v5] (.node [v0,v977,v1,v2,v3,v4] (.node [v0,v978,v1,v2,v3,v4] (.node [v0,v979,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v980,v1,v2,v3,v5] .nil .nil)) (.node [v0,v981,v1,v2,v3,v4] (.node [v0,v982,v1,v2,v3,v4] (.node [v0,v983,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v984,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v200,v269,v2,v3,v4] (.node [v0,v102,v1,v2,v3,v4] (.node [v0,v985,v1,v2,v3,v4] (.node [v0,v986,v1,v2,v3,v4] (.node [v0,v987,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v102,v1,v83,v3,v4] .nil .nil)) (.node [v0,v988,v2,v199,v3,v4] (.node [v0,v989,v1,v2,v3,v4] (.node [v0,v990,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v200,v1,v215,v3,v4] .nil .nil))) (.node [v0,v200,v292,v3,v4,v5] (.node [v0,v200,v2,v199,v3,v4] (.node [v0,v200,v83,v275,v3,v4] (.node [v0,v200,v73,v2,v3,v4] .nil .nil) .nil) (.node [v0,v200,v188,v275,v3,v4] .nil .nil)) (.node [v0,v200,v275,v3,v4,v194] (.node [v0,v200,v275,v3,v4,v5] (.node [v0,v200,v991,v3,v4,v5] .nil .nil) .nil) (.node [v0,v200,v275,v3,v4,v90] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlr : everyKey (rowOK 4 tree_4) tree_5rllrlr = true := by decide +kernel
def tree_5rllrl : BinaryTree (List W) := .node [v0,v992,v1,v2,v3,v4] tree_5rllrll tree_5rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by
  change (_ && everyKey _ tree_5rllrll && everyKey _ tree_5rllrlr) = true
  rw [ok_tree_5rllrll, ok_tree_5rllrlr]
  decide +kernel
def tree_5rllrrl : BinaryTree (List W) := (.node [v0,v993,v1,v2,v3,v4] (.node [v0,v994,v1,v2,v3,v4] (.node [v0,v198,v1,v275,v3,v4] (.node [v0,v198,v1,v83,v3,v4] (.node [v0,v995,v1,v2,v3,v4] (.node [v0,v996,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v198,v1,v2,v3,v4] .nil .nil)) (.node [v0,v997,v1,v83,v3,v4] (.node [v0,v998,v1,v2,v3,v4] (.node [v0,v999,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1000,v1,v2,v3,v4] .nil .nil))) (.node [v0,v1001,v1,v2,v3,v4] (.node [v0,v1002,v1,v2,v3,v4] (.node [v0,v1003,v1,v2,v3,v4] (.node [v0,v1004,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1005,v1,v2,v3,v4] .nil .nil)) (.node [v0,v1006,v1,v3,v4,v5] (.node [v0,v1007,v1,v3,v4,v5] (.node [v0,v1008,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v59,v1,v2,v4,v227] .nil .nil)))) (.node [v0,v1009,v1,v2,v3,v4] (.node [v0,v35,v1,v2,v3,v5] (.node [v0,v1010,v1,v2,v3,v4] (.node [v0,v397,v1,v3,v92,v5] (.node [v0,v1011,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1012,v1,v2,v3,v4] .nil .nil)) (.node [v0,v371,v2,v199,v3,v4] (.node [v0,v371,v73,v2,v3,v4] (.node [v0,v319,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1013,v1,v2,v3,v4] .nil .nil))) (.node [v0,v1014,v2,v3,v4,v90] (.node [v0,v1015,v1,v2,v3,v4] (.node [v0,v1016,v1,v2,v3,v4] (.node [v0,v1017,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1018,v1,v2,v3,v4] .nil .nil)) (.node [v0,v16,v1,v2,v4,v5] (.node [v0,v1019,v1,v2,v3,v4] (.node [v0,v890,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1020,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrl : everyKey (rowOK 4 tree_4) tree_5rllrrl = true := by decide +kernel
def tree_5rllrrr : BinaryTree (List W) := (.node [v0,v6,v2,v160,v4,v156] (.node [v0,v1021,v1,v2,v3,v5] (.node [v0,v297,v1,v2,v3,v4] (.node [v0,v1022,v1,v2,v3,v4] (.node [v0,v1023,v1,v2,v3,v4] (.node [v0,v1024,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1025,v1,v2,v3,v4] .nil .nil)) (.node [v0,v1026,v1,v2,v3,v4] (.node [v0,v1027,v1,v2,v3,v4] (.node [v0,v1028,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1029,v1,v2,v3,v4] .nil .nil))) (.node [v0,v6,v2,v3,v4,v98] (.node [v0,v6,v1,v2,v4,v227] (.node [v0,v14,v1,v3,v4,v5] (.node [v0,v1030,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v6,v83,v2,v160,v4] .nil .nil)) (.node [v0,v6,v2,v1031,v4,v5] (.node [v0,v6,v2,v1032,v4,v5] (.node [v0,v6,v2,v8,v160,v5] .nil .nil) .nil) (.node [v0,v6,v2,v160,v4,v5] .nil .nil)))) (.node [v0,v212,v2,v3,v4,v5] (.node [v0,v1033,v1,v2,v3,v4] (.node [v0,v6,v2,v160,v4,v161] (.node [v0,v6,v2,v160,v4,v88] (.node [v0,v6,v2,v160,v4,v90] .nil .nil) .nil) (.node [v0,v1034,v1,v2,v3,v4] .nil .nil)) (.node [v0,v574,v2,v3,v4,v5] (.node [v0,v1035,v2,v3,v4,v90] (.node [v0,v1036,v2,v3,v4,v90] .nil .nil) .nil) (.node [v0,v212,v83,v2,v3,v4] .nil .nil))) (.node [v0,v409,v83,v2,v3,v286] (.node [v0,v409,v73,v2,v3,v4] (.node [v0,v409,v1,v3,v92,v5] (.node [v0,v1037,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v409,v309,v2,v3,v5] .nil .nil)) (.node [v0,v409,v2,v3,v318,v5] (.node [v0,v409,v2,v3,v314,v5] .nil .nil) (.node [v0,v409,v2,v3,v286,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrr : everyKey (rowOK 4 tree_4) tree_5rllrrr = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := .node [v0,v1038,v2,v3,v4,v5] tree_5rllrrl tree_5rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by
  change (_ && everyKey _ tree_5rllrrl && everyKey _ tree_5rllrrr) = true
  rw [ok_tree_5rllrrl, ok_tree_5rllrrr]
  decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v200,v275,v3,v4,v88] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v11,v1,v2,v3,v4,v161] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrlll : BinaryTree (List W) := (.node [v0,v1039,v2,v3,v4,v90] (.node [v0,v616,v2,v3,v4,v5] (.node [v0,v1040,v2,v3,v286,v5] (.node [v0,v1041,v1,v2,v3,v4] (.node [v0,v409,v2,v3,v286,v88] (.node [v0,v409,v2,v3,v286,v90] .nil .nil) .nil) (.node [v0,v1042,v1,v2,v3,v4] .nil .nil)) (.node [v0,v1043,v1,v2,v3,v4] (.node [v0,v1044,v1,v2,v3,v5] (.node [v0,v1045,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1046,v2,v3,v4,v90] .nil .nil))) (.node [v0,v1047,v2,v3,v4,v90] (.node [v0,v831,v2,v3,v4,v98] (.node [v0,v831,v2,v199,v3,v4] (.node [v0,v831,v73,v2,v3,v4] .nil .nil) .nil) (.node [v0,v831,v2,v3,v4,v90] .nil .nil)) (.node [v0,v352,v2,v3,v4,v90] (.node [v0,v1048,v2,v3,v4,v90] (.node [v0,v1049,v2,v3,v4,v90] .nil .nil) .nil) (.node [v0,v1050,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v119,v2,v3,v4,v1051] (.node [v0,v119,v183,v4,v5,v224] (.node [v0,v210,v2,v3,v4,v161] (.node [v0,v210,v2,v3,v4,v90] (.node [v0,v370,v2,v3,v4,v90] .nil .nil) .nil) (.node [v0,v1052,v2,v3,v4,v90] .nil .nil)) (.node [v0,v119,v2,v3,v4,v124] (.node [v0,v119,v2,v3,v118,v5] (.node [v0,v119,v83,v2,v3,v4] .nil .nil) .nil) (.node [v0,v119,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1053,v2,v3,v4,v5] (.node [v0,v615,v2,v3,v4,v5] (.node [v0,v119,v2,v3,v4,v88] (.node [v0,v119,v2,v3,v4,v90] .nil .nil) .nil) (.node [v0,v1054,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1055,v2,v3,v4,v5] (.node [v0,v1056,v2,v3,v4,v5] (.node [v0,v1057,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1058,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlll : everyKey (rowOK 4 tree_4) tree_5rlrlll = true := by decide +kernel
def tree_5rlrllr : BinaryTree (List W) := (.node [v0,v1,v1059,v2,v3,v4] (.node [v0,v1,v1060,v2,v3,v4] (.node [v0,v1,v1061,v2,v3,v4] (.node [v0,v1,v1062,v2,v3,v4] (.node [v0,v1,v1063,v2,v3,v4] (.node [v0,v214,v2,v3,v4,v88] .nil .nil) .nil) (.node [v0,v1,v1064,v2,v3,v4] .nil .nil)) (.node [v0,v1,v1065,v2,v3,v4] (.node [v0,v1,v1066,v2,v3,v4] (.node [v0,v1,v269,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v170,v2,v3,v4] .nil .nil))) (.node [v0,v1,v1067,v2,v3,v4] (.node [v0,v1,v1068,v2,v3,v4] (.node [v0,v1,v1069,v2,v3,v4] (.node [v0,v1,v1070,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1071,v2,v3,v4] .nil .nil)) (.node [v0,v1,v1072,v2,v3,v4] (.node [v0,v1,v1073,v2,v3,v4] (.node [v0,v1,v1074,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v151,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v738,v83,v2,v4] (.node [v0,v1,v1075,v2,v3,v4] (.node [v0,v1,v17,v2,v3,v4] (.node [v0,v1,v1076,v2,v3,v4] (.node [v0,v1,v1077,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v73,v2,v3,v4] .nil .nil)) (.node [v0,v1,v1078,v2,v4,v88] (.node [v0,v1,v1079,v2,v3,v4] (.node [v0,v1,v1080,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1081,v2,v4,v88] .nil .nil))) (.node [v0,v1,v1082,v2,v3,v5] (.node [v0,v1,v273,v2,v4,v5] (.node [v0,v1,v273,v83,v2,v4] (.node [v0,v1,v738,v2,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1083,v2,v3,v5] .nil .nil)) (.node [v0,v1,v209,v2,v3,v90] (.node [v0,v1,v209,v2,v3,v5] (.node [v0,v1,v209,v83,v2,v3] .nil .nil) .nil) (.node [v0,v1,v209,v2,v3,v1084] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllr : everyKey (rowOK 4 tree_4) tree_5rlrllr = true := by decide +kernel
def tree_5rlrll : BinaryTree (List W) := .node [v0,v214,v2,v3,v4,v5] tree_5rlrlll tree_5rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by
  change (_ && everyKey _ tree_5rlrlll && everyKey _ tree_5rlrllr) = true
  rw [ok_tree_5rlrlll, ok_tree_5rlrllr]
  decide +kernel
def tree_5rlrlrl : BinaryTree (List W) := (.node [v0,v1,v1085,v2,v4,v227] (.node [v0,v1,v1086,v2,v3,v5] (.node [v0,v1,v189,v83,v2,v3] (.node [v0,v1,v1087,v2,v3,v5] (.node [v0,v1,v217,v2,v3,v5] (.node [v0,v1,v217,v83,v2,v3] .nil .nil) .nil) (.node [v0,v1,v1088,v2,v3,v5] .nil .nil)) (.node [v0,v1,v189,v2,v3,v1089] (.node [v0,v1,v189,v2,v3,v90] (.node [v0,v1,v189,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v189,v2,v3,v88] .nil .nil))) (.node [v0,v1,v1090,v2,v3,v5] (.node [v0,v1,v1091,v2,v3,v4] (.node [v0,v1,v219,v2,v3,v5] (.node [v0,v1,v219,v83,v2,v3] .nil .nil) .nil) (.node [v0,v1,v1092,v2,v3,v5] .nil .nil)) (.node [v0,v1,v1093,v2,v3,v4] (.node [v0,v1,v1094,v2,v3,v4] (.node [v0,v1,v1095,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1096,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v183,v4,v88,v224] (.node [v0,v1,v183,v118,v5,v224] (.node [v0,v1,v183,v2,v233,v4] (.node [v0,v1,v183,v222,v3,v4] (.node [v0,v1,v183,v83,v4,v224] .nil .nil) .nil) (.node [v0,v1,v183,v2,v4,v227] .nil .nil)) (.node [v0,v1,v183,v4,v90,v224] (.node [v0,v1,v183,v4,v5,v224] (.node [v0,v1,v183,v4,v124,v224] .nil .nil) .nil) (.node [v0,v1,v183,v4,v125,v224] .nil .nil))) (.node [v0,v1,v226,v2,v3,v4] (.node [v0,v1,v1097,v2,v3,v4] (.node [v0,v1,v1098,v2,v3,v4] (.node [v0,v1,v183,v18,v5,v224] .nil .nil) .nil) (.node [v0,v1,v226,v83,v3,v4] .nil .nil)) (.node [v0,v1,v1099,v2,v3,v4] (.node [v0,v1,v1100,v2,v3,v4] (.node [v0,v1,v226,v3,v4,v224] .nil .nil) .nil) (.node [v0,v1,v228,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrl : everyKey (rowOK 4 tree_4) tree_5rlrlrl = true := by decide +kernel
def tree_5rlrlrr : BinaryTree (List W) := (.node [v0,v1,v1101,v3,v265,v5] (.node [v0,v1,v410,v3,v92,v5] (.node [v0,v1,v1102,v83,v3,v4] (.node [v0,v1,v1103,v2,v3,v4] (.node [v0,v1,v1104,v2,v3,v4] (.node [v0,v1,v1105,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v223,v2,v3,v4] .nil .nil)) (.node [v0,v1,v410,v83,v3,v265] (.node [v0,v1,v1106,v2,v3,v257] (.node [v0,v1,v1107,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v410,v3,v110,v265] .nil .nil))) (.node [v0,v1,v1108,v2,v3,v4] (.node [v0,v1,v410,v3,v265,v88] (.node [v0,v1,v410,v3,v265,v90] (.node [v0,v1,v410,v3,v265,v5] .nil .nil) .nil) (.node [v0,v1,v1109,v83,v3,v4] .nil .nil)) (.node [v0,v1,v1110,v3,v265,v5] (.node [v0,v1,v1111,v2,v3,v4] (.node [v0,v1,v1112,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1113,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v83,v2,v3,v81] (.node [v0,v1,v83,v2,v313,v3] (.node [v0,v1,v1114,v2,v3,v4] (.node [v0,v1,v1114,v80,v3,v4] (.node [v0,v1,v1115,v3,v265,v5] .nil .nil) .nil) (.node [v0,v1,v83,v80,v3,v4] .nil .nil)) (.node [v0,v1,v83,v2,v3,v248] (.node [v0,v1,v83,v2,v91,v4] (.node [v0,v1,v83,v2,v403,v260] .nil .nil) .nil) (.node [v0,v1,v83,v2,v3,v8] .nil .nil))) (.node [v0,v1,v83,v2,v3,v247] (.node [v0,v1,v83,v2,v3,v178] (.node [v0,v1,v83,v2,v3,v4] (.node [v0,v1,v83,v2,v3,v118] .nil .nil) .nil) (.node [v0,v1,v83,v2,v3,v20] .nil .nil)) (.node [v0,v1,v83,v2,v3,v177] (.node [v0,v1,v83,v2,v3,v253] (.node [v0,v1,v83,v2,v3,v220] .nil .nil) .nil) (.node [v0,v1,v83,v2,v3,v251] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrr : everyKey (rowOK 4 tree_4) tree_5rlrlrr = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := .node [v0,v1,v1116,v2,v3,v4] tree_5rlrlrl tree_5rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by
  change (_ && everyKey _ tree_5rlrlrl && everyKey _ tree_5rlrlrr) = true
  rw [ok_tree_5rlrlrl, ok_tree_5rlrlrr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v1,v209,v2,v3,v88] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrll : BinaryTree (List W) := (.node [v0,v1,v1117,v2,v3,v4] (.node [v0,v1,v83,v1118,v3,v4] (.node [v0,v1,v83,v1119,v3,v4] (.node [v0,v1,v83,v2,v4,v258] (.node [v0,v1,v83,v2,v15,v4] (.node [v0,v1,v83,v2,v13,v4] .nil .nil) .nil) (.node [v0,v1,v83,v604,v3,v4] .nil .nil)) (.node [v0,v1,v83,v1120,v3,v4] (.node [v0,v1,v83,v1121,v3,v4] (.node [v0,v1,v83,v741,v3,v4] .nil .nil) .nil) (.node [v0,v1,v83,v750,v3,v4] .nil .nil))) (.node [v0,v1,v1122,v2,v3,v4] (.node [v0,v1,v83,v3,v4,v1123] (.node [v0,v1,v83,v3,v4,v92] (.node [v0,v1,v83,v3,v4,v1124] .nil .nil) .nil) (.node [v0,v1,v83,v3,v4,v718] .nil .nil)) (.node [v0,v1,v1125,v2,v3,v4] (.node [v0,v1,v1126,v2,v3,v4] (.node [v0,v1,v1127,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v709,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v1128,v2,v3,v4] (.node [v0,v1,v122,v2,v3,v4] (.node [v0,v1,v1129,v2,v3,v4] (.node [v0,v1,v1130,v2,v3,v4] (.node [v0,v1,v1131,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1132,v2,v3,v4] .nil .nil)) (.node [v0,v1,v1133,v2,v3,v4] (.node [v0,v1,v1134,v2,v3,v4] (.node [v0,v1,v1135,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1136,v2,v3,v4] .nil .nil))) (.node [v0,v1,v1137,v2,v3,v4] (.node [v0,v1,v1138,v3,v4,v5] (.node [v0,v1,v1139,v2,v3,v4] (.node [v0,v1,v1140,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1141,v2,v3,v4] .nil .nil)) (.node [v0,v1,v1142,v2,v3,v4] (.node [v0,v1,v1143,v2,v3,v4] (.node [v0,v1,v1144,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1145,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrll : everyKey (rowOK 4 tree_4) tree_5rlrrll = true := by decide +kernel
def tree_5rlrrlr : BinaryTree (List W) := (.node [v0,v1,v1146,v2,v3,v4] (.node [v0,v1,v1147,v2,v3,v4] (.node [v0,v1,v222,v275,v3,v4] (.node [v0,v1,v274,v2,v3,v4] (.node [v0,v1,v1148,v2,v3,v4] (.node [v0,v1,v176,v3,v4,v718] .nil .nil) .nil) (.node [v0,v1,v222,v2,v3,v4] .nil .nil)) (.node [v0,v1,v222,v3,v4,v1149] (.node [v0,v1,v222,v3,v4,v718] (.node [v0,v1,v222,v3,v4,v265] .nil .nil) .nil) (.node [v0,v1,v1150,v2,v3,v4] .nil .nil))) (.node [v0,v1,v215,v2,v3,v4] (.node [v0,v1,v1151,v2,v3,v4] (.node [v0,v1,v1152,v3,v4,v90] (.node [v0,v1,v1152,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1153,v2,v3,v4] .nil .nil)) (.node [v0,v1,v215,v3,v4,v1154] (.node [v0,v1,v215,v3,v4,v224] (.node [v0,v1,v215,v3,v4,v718] .nil .nil) .nil) (.node [v0,v1,v1155,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v1156,v3,v4,v5] (.node [v0,v1,v80,v3,v4,v90] (.node [v0,v1,v80,v3,v4,v307] (.node [v0,v1,v80,v3,v81,v5] (.node [v0,v1,v80,v91,v4,v5] .nil .nil) .nil) (.node [v0,v1,v80,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1157,v3,v4,v5] (.node [v0,v1,v792,v3,v4,v5] (.node [v0,v1,v80,v3,v4,v88] .nil .nil) .nil) (.node [v0,v1,v1158,v3,v4,v5] .nil .nil))) (.node [v0,v1,v7,v3,v4,v5] (.node [v0,v1,v7,v3,v160,v4] (.node [v0,v1,v7,v2,v3,v4] (.node [v0,v1,v1159,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v7,v3,v4] .nil .nil)) (.node [v0,v1,v7,v3,v4,v161] (.node [v0,v1,v7,v3,v4,v88] (.node [v0,v1,v7,v3,v4,v90] .nil .nil) .nil) (.node [v0,v1,v1160,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrlr : everyKey (rowOK 4 tree_4) tree_5rlrrlr = true := by decide +kernel
def tree_5rlrrl : BinaryTree (List W) := .node [v0,v1,v176,v2,v3,v4] tree_5rlrrll tree_5rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by
  change (_ && everyKey _ tree_5rlrrll && everyKey _ tree_5rlrrlr) = true
  rw [ok_tree_5rlrrll, ok_tree_5rlrrlr]
  decide +kernel
def tree_5rlrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v1161,v3,v4] (.node [v0,v1,v2,v1162,v3,v4] (.node [v0,v1,v2,v1163,v3,v4] (.node [v0,v1,v2,v1164,v3,v5] (.node [v0,v1,v2,v1165,v3,v4] (.node [v0,v1,v1166,v3,v4,v90] .nil .nil) .nil) (.node [v0,v1,v2,v1167,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1168,v3,v4] (.node [v0,v1,v2,v111,v3,v4] (.node [v0,v1,v2,v1169,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1170,v3,v4] .nil .nil))) (.node [v0,v1,v2,v1171,v3,v4] (.node [v0,v1,v2,v1172,v3,v4] (.node [v0,v1,v2,v1173,v3,v4] (.node [v0,v1,v2,v1174,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1175,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1176,v3,v4] (.node [v0,v1,v2,v1177,v3,v4] (.node [v0,v1,v2,v1178,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1179,v3,v4] .nil .nil)))) (.node [v0,v1,v2,v1180,v3,v4] (.node [v0,v1,v2,v1181,v3,v4] (.node [v0,v1,v2,v1182,v3,v4] (.node [v0,v1,v2,v1183,v3,v4] (.node [v0,v1,v2,v193,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1184,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1185,v3,v4] (.node [v0,v1,v2,v1186,v3,v4] (.node [v0,v1,v2,v1187,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1188,v3,v4] .nil .nil))) (.node [v0,v1,v2,v1189,v3,v4] (.node [v0,v1,v2,v1190,v3,v4] (.node [v0,v1,v2,v1191,v3,v4] (.node [v0,v1,v2,v303,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1192,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1193,v3,v4] (.node [v0,v1,v2,v1194,v3,v4] (.node [v0,v1,v2,v1195,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1196,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrl : everyKey (rowOK 4 tree_4) tree_5rlrrrl = true := by decide +kernel
def tree_5rlrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v1197,v3,v4] (.node [v0,v1,v2,v311,v3,v4] (.node [v0,v1,v2,v313,v3,v90] (.node [v0,v1,v2,v313,v3,v5] (.node [v0,v1,v2,v313,v311,v3] (.node [v0,v1,v2,v1198,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v313,v3,v315] .nil .nil)) (.node [v0,v1,v2,v1199,v3,v4] (.node [v0,v1,v2,v891,v3,v5] (.node [v0,v1,v2,v313,v3,v88] .nil .nil) .nil) (.node [v0,v1,v2,v1200,v3,v4] .nil .nil))) (.node [v0,v1,v2,v1201,v3,v5] (.node [v0,v1,v2,v1202,v3,v4] (.node [v0,v1,v2,v1203,v3,v4] (.node [v0,v1,v2,v311,v3,v20] .nil .nil) .nil) (.node [v0,v1,v2,v1204,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1205,v3,v4] (.node [v0,v1,v2,v1206,v3,v4] (.node [v0,v1,v2,v1207,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1208,v3,v4] .nil .nil)))) (.node [v0,v1,v2,v1209,v3,v4] (.node [v0,v1,v2,v1210,v3,v4] (.node [v0,v1,v2,v1211,v3,v4] (.node [v0,v1,v2,v1212,v3,v4] (.node [v0,v1,v2,v1213,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1214,v3,v4] .nil .nil)) (.node [v0,v1,v2,v302,v3,v4] (.node [v0,v1,v2,v1215,v3,v4] (.node [v0,v1,v2,v1216,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1217,v3,v4] .nil .nil))) (.node [v0,v1,v2,v1218,v3,v4] (.node [v0,v1,v2,v1219,v3,v4] (.node [v0,v1,v2,v1220,v3,v4] (.node [v0,v1,v2,v1221,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1222,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1223,v3,v4] (.node [v0,v1,v2,v1224,v3,v4] .nil .nil) (.node [v0,v1,v2,v1225,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrr : everyKey (rowOK 4 tree_4) tree_5rlrrrr = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := .node [v0,v1,v2,v1226,v3,v4] tree_5rlrrrl tree_5rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by
  change (_ && everyKey _ tree_5rlrrrl && everyKey _ tree_5rlrrrr) = true
  rw [ok_tree_5rlrrrl, ok_tree_5rlrrrr]
  decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v1166,v3,v4,v5] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v83,v2,v3,v18] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v409,v2,v3,v286,v147] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrllll : BinaryTree (List W) := (.node [v0,v1,v2,v403,v139,v4] (.node [v0,v1,v2,v1227,v3,v4] (.node [v0,v1,v2,v188,v3,v4] (.node [v0,v1,v2,v1228,v3,v4] (.node [v0,v1,v2,v1229,v3,v4] (.node [v0,v1,v2,v1230,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1231,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1232,v3,v4] (.node [v0,v1,v2,v1233,v3,v4] (.node [v0,v1,v2,v1234,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1235,v3,v4] .nil .nil))) (.node [v0,v1,v2,v1236,v3,v4] (.node [v0,v1,v2,v199,v3,v4] (.node [v0,v1,v2,v22,v3,v4] (.node [v0,v1,v2,v1237,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1238,v3,v4] .nil .nil)) (.node [v0,v1,v2,v201,v3,v4] (.node [v0,v1,v2,v1239,v3,v4] (.node [v0,v1,v2,v1240,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v203,v3,v4] .nil .nil)))) (.node [v0,v1,v2,v1241,v3,v4] (.node [v0,v1,v2,v403,v260,v90] (.node [v0,v1,v2,v403,v266,v5] (.node [v0,v1,v2,v403,v264,v5] (.node [v0,v1,v2,v403,v320,v5] .nil .nil) .nil) (.node [v0,v1,v2,v403,v260,v5] .nil .nil)) (.node [v0,v1,v2,v1242,v3,v4] (.node [v0,v1,v2,v403,v260,v88] (.node [v0,v1,v2,v403,v260,v89] .nil .nil) .nil) (.node [v0,v1,v2,v1243,v3,v4] .nil .nil))) (.node [v0,v1,v2,v1244,v3,v5] (.node [v0,v1,v2,v1245,v260,v5] (.node [v0,v1,v2,v795,v4,v5] (.node [v0,v1,v2,v1246,v4,v88] .nil .nil) .nil) (.node [v0,v1,v2,v1247,v3,v4] .nil .nil)) (.node [v0,v1,v2,v653,v4,v227] (.node [v0,v1,v2,v653,v158,v4] (.node [v0,v1,v2,v653,v139,v4] .nil .nil) .nil) (.node [v0,v1,v2,v653,v4,v88] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllll : everyKey (rowOK 4 tree_4) tree_5rrllll = true := by decide +kernel
def tree_5rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v1248,v4,v5] (.node [v0,v1,v2,v1249,v4,v88] (.node [v0,v1,v2,v324,v4,v88] (.node [v0,v1,v2,v1250,v4,v88] (.node [v0,v1,v2,v1251,v4,v88] (.node [v0,v1,v2,v339,v4,v88] .nil .nil) .nil) (.node [v0,v1,v2,v1252,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1253,v4,v88] (.node [v0,v1,v2,v185,v4,v161] (.node [v0,v1,v2,v185,v4,v88] .nil .nil) .nil) (.node [v0,v1,v2,v1254,v3,v4] .nil .nil))) (.node [v0,v1,v2,v91,v4,v1255] (.node [v0,v1,v2,v91,v4,v5] (.node [v0,v1,v2,v91,v4,v307] (.node [v0,v1,v2,v91,v81,v5] .nil .nil) .nil) (.node [v0,v1,v2,v91,v4,v90] .nil .nil)) (.node [v0,v1,v2,v1256,v4,v5] (.node [v0,v1,v2,v794,v4,v5] (.node [v0,v1,v2,v91,v4,v88] .nil .nil) .nil) (.node [v0,v1,v2,v1257,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v1258,v4] (.node [v0,v1,v2,v172,v4,v90] (.node [v0,v1,v2,v1259,v4,v5] (.node [v0,v1,v2,v1260,v4,v5] (.node [v0,v1,v2,v1261,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v172,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1262,v4] (.node [v0,v1,v2,v3,v1263,v4] (.node [v0,v1,v2,v3,v1264,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v180,v4] .nil .nil))) (.node [v0,v1,v2,v3,v1265,v4] (.node [v0,v1,v2,v3,v1266,v4] (.node [v0,v1,v2,v3,v233,v4] (.node [v0,v1,v2,v3,v1267,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1268,v4] .nil .nil)) (.node [v0,v1,v2,v3,v1269,v4] (.node [v0,v1,v2,v3,v1270,v4] (.node [v0,v1,v2,v3,v1271,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1272,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllr : everyKey (rowOK 4 tree_4) tree_5rrlllr = true := by decide +kernel
def tree_5rrlll : BinaryTree (List W) := .node [v0,v1,v2,v1273,v4,v88] tree_5rrllll tree_5rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by
  change (_ && everyKey _ tree_5rrllll && everyKey _ tree_5rrlllr) = true
  rw [ok_tree_5rrllll, ok_tree_5rrlllr]
  decide +kernel
def tree_5rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1274,v5] (.node [v0,v1,v2,v3,v1275,v4] (.node [v0,v1,v2,v3,v13,v4] (.node [v0,v1,v2,v3,v1276,v4] (.node [v0,v1,v2,v3,v152,v4] (.node [v0,v1,v2,v3,v1277,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1278,v4] .nil .nil)) (.node [v0,v1,v2,v3,v1279,v4] (.node [v0,v1,v2,v3,v139,v4] (.node [v0,v1,v2,v3,v1280,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1281,v4] .nil .nil))) (.node [v0,v1,v2,v3,v248,v88] (.node [v0,v1,v2,v3,v248,v5] (.node [v0,v1,v2,v3,v1282,v5] (.node [v0,v1,v2,v3,v1283,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v248,v90] .nil .nil)) (.node [v0,v1,v2,v3,v267,v5] (.node [v0,v1,v2,v3,v1284,v5] (.node [v0,v1,v2,v3,v248,v1285] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1286,v4] .nil .nil)))) (.node [v0,v1,v2,v3,v299,v4] (.node [v0,v1,v2,v3,v1287,v4] (.node [v0,v1,v2,v3,v1288,v4] (.node [v0,v1,v2,v3,v1289,v4] (.node [v0,v1,v2,v3,v1290,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1291,v4] .nil .nil)) (.node [v0,v1,v2,v3,v1292,v4] (.node [v0,v1,v2,v3,v1293,v4] (.node [v0,v1,v2,v3,v1294,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1295,v4] .nil .nil))) (.node [v0,v1,v2,v3,v1296,v4] (.node [v0,v1,v2,v3,v1297,v4] (.node [v0,v1,v2,v3,v1298,v4] (.node [v0,v1,v2,v3,v1299,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1300,v4] .nil .nil)) (.node [v0,v1,v2,v3,v15,v4] (.node [v0,v1,v2,v3,v165,v4] (.node [v0,v1,v2,v3,v1301,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v158,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrl : everyKey (rowOK 4 tree_4) tree_5rrllrl = true := by decide +kernel
def tree_5rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v553,v778] (.node [v0,v1,v2,v3,v8,v1302] (.node [v0,v1,v2,v3,v1303,v5] (.node [v0,v1,v2,v3,v1304,v4] (.node [v0,v1,v2,v3,v1305,v4] (.node [v0,v1,v2,v3,v1306,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v164,v4] .nil .nil)) (.node [v0,v1,v2,v3,v8,v90] (.node [v0,v1,v2,v3,v8,v5] (.node [v0,v1,v2,v3,v1307,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v8,v88] .nil .nil))) (.node [v0,v1,v2,v3,v1308,v4] (.node [v0,v1,v2,v3,v1309,v5] (.node [v0,v1,v2,v3,v250,v5] (.node [v0,v1,v2,v3,v8,v161] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1310,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1311,v4] (.node [v0,v1,v2,v3,v1312,v4] (.node [v0,v1,v2,v3,v1313,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v553,v599] .nil .nil)))) (.node [v0,v1,v2,v3,v354,v5] (.node [v0,v1,v2,v3,v456,v5] (.node [v0,v1,v2,v3,v553,v555] (.node [v0,v1,v2,v3,v553,v257] (.node [v0,v1,v2,v3,v553,v283] .nil .nil) .nil) (.node [v0,v1,v2,v3,v333,v555] .nil .nil)) (.node [v0,v1,v2,v3,v1314,v1315] (.node [v0,v1,v2,v3,v1314,v555] (.node [v0,v1,v2,v3,v326,v555] .nil .nil) .nil) (.node [v0,v1,v2,v3,v357,v5] .nil .nil))) (.node [v0,v1,v2,v3,v334,v5] (.node [v0,v1,v2,v3,v1316,v555] (.node [v0,v1,v2,v3,v411,v5] (.node [v0,v1,v2,v3,v354,v90] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1316,v1317] .nil .nil)) (.node [v0,v1,v2,v3,v81,v5] (.node [v0,v1,v2,v3,v81,v307] (.node [v0,v1,v2,v3,v334,v88] .nil .nil) .nil) (.node [v0,v1,v2,v3,v81,v90] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrr : everyKey (rowOK 4 tree_4) tree_5rrllrr = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1318,v4] tree_5rrllrl tree_5rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by
  change (_ && everyKey _ tree_5rrllrl && everyKey _ tree_5rrllrr) = true
  rw [ok_tree_5rrllrl, ok_tree_5rrllrr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v1319,v4] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1320,v90] (.node [v0,v1,v2,v3,v1321,v5] (.node [v0,v1,v2,v3,v118,v5] (.node [v0,v1,v2,v3,v1322,v5] (.node [v0,v1,v2,v3,v1323,v5] (.node [v0,v1,v2,v3,v798,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v118,v124] .nil .nil)) (.node [v0,v1,v2,v3,v618,v5] (.node [v0,v1,v2,v3,v118,v88] (.node [v0,v1,v2,v3,v118,v90] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1324,v5] .nil .nil))) (.node [v0,v1,v2,v3,v187,v5] (.node [v0,v1,v2,v3,v1325,v5] (.node [v0,v1,v2,v3,v1326,v5] (.node [v0,v1,v2,v3,v1327,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1328,v5] .nil .nil)) (.node [v0,v1,v2,v3,v187,v161] (.node [v0,v1,v2,v3,v187,v88] (.node [v0,v1,v2,v3,v187,v90] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1320,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1329] (.node [v0,v1,v2,v3,v4,v1330] (.node [v0,v1,v2,v3,v4,v546] (.node [v0,v1,v2,v3,v1331,v88] (.node [v0,v1,v2,v3,v1331,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1332] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1333] (.node [v0,v1,v2,v3,v4,v1334] (.node [v0,v1,v2,v3,v4,v87] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1335] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1336] (.node [v0,v1,v2,v3,v4,v1337] (.node [v0,v1,v2,v3,v4,v146] (.node [v0,v1,v2,v3,v4,v1338] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1339] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1340] (.node [v0,v1,v2,v3,v4,v1341] (.node [v0,v1,v2,v3,v4,v1342] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v291] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrll : everyKey (rowOK 4 tree_4) tree_5rrlrll = true := by decide +kernel
def tree_5rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v259] (.node [v0,v1,v2,v3,v4,v1343] (.node [v0,v1,v2,v3,v4,v285] (.node [v0,v1,v2,v3,v4,v1344] (.node [v0,v1,v2,v3,v4,v1345] (.node [v0,v1,v2,v3,v4,v1346] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1347] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1348] (.node [v0,v1,v2,v3,v4,v1349] (.node [v0,v1,v2,v3,v4,v1350] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1351] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1352] (.node [v0,v1,v2,v3,v4,v110] (.node [v0,v1,v2,v3,v4,v1353] (.node [v0,v1,v2,v3,v4,v1354] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1355] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1356] (.node [v0,v1,v2,v3,v4,v1357] (.node [v0,v1,v2,v3,v4,v1358] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1359] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1360] (.node [v0,v1,v2,v3,v4,v1361] (.node [v0,v1,v2,v3,v4,v1362] (.node [v0,v1,v2,v3,v4,v1363] (.node [v0,v1,v2,v3,v4,v1364] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v307] .nil .nil)) (.node [v0,v1,v2,v3,v4,v124] (.node [v0,v1,v2,v3,v4,v1365] (.node [v0,v1,v2,v3,v4,v1366] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1367] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1368] (.node [v0,v1,v2,v3,v4,v1369] (.node [v0,v1,v2,v3,v4,v1370] (.node [v0,v1,v2,v3,v4,v1371] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1372] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1373] (.node [v0,v1,v2,v3,v4,v1374] (.node [v0,v1,v2,v3,v4,v1375] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1376] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlr : everyKey (rowOK 4 tree_4) tree_5rrlrlr = true := by decide +kernel
def tree_5rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1377] tree_5rrlrll tree_5rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by
  change (_ && everyKey _ tree_5rrlrll && everyKey _ tree_5rrlrlr) = true
  rw [ok_tree_5rrlrll, ok_tree_5rrlrlr]
  decide +kernel
def tree_5rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v148] (.node [v0,v1,v2,v3,v4,v1378] (.node [v0,v1,v2,v3,v4,v1379] (.node [v0,v1,v2,v3,v4,v1380] (.node [v0,v1,v2,v3,v4,v1381] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1382] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1383] (.node [v0,v1,v2,v3,v4,v1384] (.node [v0,v1,v2,v3,v4,v1385] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1386] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1387] (.node [v0,v1,v2,v3,v4,v1388] (.node [v0,v1,v2,v3,v4,v1389] (.node [v0,v1,v2,v3,v4,v1390] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1391] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1392] (.node [v0,v1,v2,v3,v4,v1393] (.node [v0,v1,v2,v3,v4,v1394] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1395] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1396] (.node [v0,v1,v2,v3,v4,v1397] (.node [v0,v1,v2,v3,v4,v547] (.node [v0,v1,v2,v3,v4,v82] (.node [v0,v1,v2,v3,v4,v1398] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1399] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1400] (.node [v0,v1,v2,v3,v4,v1401] (.node [v0,v1,v2,v3,v4,v1402] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1403] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1404] (.node [v0,v1,v2,v3,v4,v1405] (.node [v0,v1,v2,v3,v4,v1406] (.node [v0,v1,v2,v3,v4,v155] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1407] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1408] (.node [v0,v1,v2,v3,v4,v1409] (.node [v0,v1,v2,v3,v4,v1410] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1411] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrl : everyKey (rowOK 4 tree_4) tree_5rrlrrl = true := by decide +kernel
def tree_5rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1412] (.node [v0,v1,v2,v3,v4,v1413] (.node [v0,v1,v2,v3,v4,v1414] (.node [v0,v1,v2,v3,v4,v1415] (.node [v0,v1,v2,v3,v4,v315] (.node [v0,v1,v2,v3,v4,v1416] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1417] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1418] (.node [v0,v1,v2,v3,v4,v306] (.node [v0,v1,v2,v3,v4,v1419] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1420] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1421] (.node [v0,v1,v2,v3,v4,v1422] (.node [v0,v1,v2,v3,v4,v1423] (.node [v0,v1,v2,v3,v4,v195] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1424] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1425] (.node [v0,v1,v2,v3,v4,v1426] (.node [v0,v1,v2,v3,v4,v112] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v123] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1427] (.node [v0,v1,v2,v3,v4,v1428] (.node [v0,v1,v2,v3,v4,v1429] (.node [v0,v1,v2,v3,v4,v711] (.node [v0,v1,v2,v3,v4,v1430] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1431] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1432] (.node [v0,v1,v2,v3,v4,v1433] (.node [v0,v1,v2,v3,v4,v1434] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1435] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1436] (.node [v0,v1,v2,v3,v4,v1437] (.node [v0,v1,v2,v3,v4,v1438] (.node [v0,v1,v2,v3,v4,v154] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v298] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1439] (.node [v0,v1,v2,v3,v4,v1440] .nil .nil) (.node [v0,v1,v2,v3,v4,v1441] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrr : everyKey (rowOK 4 tree_4) tree_5rrlrrr = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1442] tree_5rrlrrl tree_5rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by
  change (_ && everyKey _ tree_5rrlrrl && everyKey _ tree_5rrlrrr) = true
  rw [ok_tree_5rrlrrl, ok_tree_5rrlrrr]
  decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1443] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v81,v88] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v316] (.node [v0,v1,v2,v3,v4,v1444] (.node [v0,v1,v2,v3,v4,v1445] (.node [v0,v1,v2,v3,v4,v1446] (.node [v0,v1,v2,v3,v4,v1447] (.node [v0,v1,v2,v3,v4,v1448] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1449] .nil .nil)) (.node [v0,v1,v2,v3,v4,v194] (.node [v0,v1,v2,v3,v4,v1450] (.node [v0,v1,v2,v3,v4,v305] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1451] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1452] (.node [v0,v1,v2,v3,v4,v1453] (.node [v0,v1,v2,v3,v4,v1454] (.node [v0,v1,v2,v3,v4,v1455] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v300] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1456] (.node [v0,v1,v2,v3,v4,v290] (.node [v0,v1,v2,v3,v4,v1457] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1458] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1459] (.node [v0,v1,v2,v3,v4,v1460] (.node [v0,v1,v2,v3,v4,v1461] (.node [v0,v1,v2,v3,v4,v1462] (.node [v0,v1,v2,v3,v4,v1463] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1464] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1465] (.node [v0,v1,v2,v3,v4,v1466] (.node [v0,v1,v2,v3,v4,v1467] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1468] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1469] (.node [v0,v1,v2,v3,v4,v1470] (.node [v0,v1,v2,v3,v4,v156] (.node [v0,v1,v2,v3,v4,v1471] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1472] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1473] (.node [v0,v1,v2,v3,v4,v1474] (.node [v0,v1,v2,v3,v4,v1475] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1476] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlll : everyKey (rowOK 4 tree_4) tree_5rrrlll = true := by decide +kernel
def tree_5rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1477] (.node [v0,v1,v2,v3,v4,v1478] (.node [v0,v1,v2,v3,v4,v1479] (.node [v0,v1,v2,v3,v4,v1480] (.node [v0,v1,v2,v3,v4,v1481] (.node [v0,v1,v2,v3,v4,v1482] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1483] .nil .nil)) (.node [v0,v1,v2,v3,v4,v98] (.node [v0,v1,v2,v3,v4,v1484] (.node [v0,v1,v2,v3,v4,v1485] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1486] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1487] (.node [v0,v1,v2,v3,v4,v1488] (.node [v0,v1,v2,v3,v4,v1489] (.node [v0,v1,v2,v3,v4,v1490] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1491] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1051] (.node [v0,v1,v2,v3,v4,v1492] (.node [v0,v1,v2,v3,v4,v1493] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v90] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1494] (.node [v0,v1,v2,v3,v4,v1495] (.node [v0,v1,v2,v3,v4,v1496] (.node [v0,v1,v2,v3,v4,v1497] (.node [v0,v1,v2,v3,v4,v1498] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1499] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1500] (.node [v0,v1,v2,v3,v4,v1089] (.node [v0,v1,v2,v3,v4,v1084] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1501] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1502] (.node [v0,v1,v2,v3,v4,v125] (.node [v0,v1,v2,v3,v4,v1503] (.node [v0,v1,v2,v3,v4,v1504] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1505] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1506] (.node [v0,v1,v2,v3,v4,v1507] (.node [v0,v1,v2,v3,v4,v1508] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1509] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllr : everyKey (rowOK 4 tree_4) tree_5rrrllr = true := by decide +kernel
def tree_5rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v147] tree_5rrrlll tree_5rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by
  change (_ && everyKey _ tree_5rrrlll && everyKey _ tree_5rrrllr) = true
  rw [ok_tree_5rrrlll, ok_tree_5rrrllr]
  decide +kernel
def tree_5rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1510] (.node [v0,v1,v2,v3,v4,v1511] (.node [v0,v1,v2,v3,v4,v1512] (.node [v0,v1,v2,v3,v4,v89] (.node [v0,v1,v2,v3,v4,v1513] (.node [v0,v1,v2,v3,v4,v1514] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1515] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1516] (.node [v0,v1,v2,v3,v4,v1517] (.node [v0,v1,v2,v3,v4,v1518] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1519] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1520] (.node [v0,v1,v2,v3,v4,v1521] (.node [v0,v1,v2,v3,v4,v227] (.node [v0,v1,v2,v3,v4,v1522] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1523] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1524] (.node [v0,v1,v2,v3,v4,v1525] (.node [v0,v1,v2,v3,v4,v1526] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1527] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1528] (.node [v0,v1,v2,v3,v4,v1529] (.node [v0,v1,v2,v3,v4,v1530] (.node [v0,v1,v2,v3,v4,v88] (.node [v0,v1,v2,v3,v4,v1255] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1531] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1532] (.node [v0,v1,v2,v3,v4,v1285] (.node [v0,v1,v2,v3,v4,v1533] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1534] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1535] (.node [v0,v1,v2,v3,v4,v1302] (.node [v0,v1,v2,v3,v4,v1536] (.node [v0,v1,v2,v3,v4,v1537] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1538] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1539] (.node [v0,v1,v2,v3,v4,v19] (.node [v0,v1,v2,v3,v4,v21] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1540] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrl : everyKey (rowOK 4 tree_4) tree_5rrrlrl = true := by decide +kernel
def tree_5rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1541,v5] (.node [v0,v1,v2,v3,v168,v88] (.node [v0,v1,v2,v3,v1542,v5] (.node [v0,v1,v2,v3,v1543,v5] (.node [v0,v1,v2,v3,v4,v161] (.node [v0,v1,v2,v3,v4,v1544] .nil .nil) .nil) (.node [v0,v1,v2,v3,v620,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1545,v5] (.node [v0,v1,v2,v3,v799,v5] (.node [v0,v1,v2,v3,v1546,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v168,v5] .nil .nil))) (.node [v0,v1,v2,v3,v457,v5] (.node [v0,v1,v2,v3,v229,v90] (.node [v0,v1,v2,v3,v229,v5] (.node [v0,v1,v2,v3,v412,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v358,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1547,v5] (.node [v0,v1,v2,v3,v1548,v5] (.node [v0,v1,v2,v3,v559,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1549,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v20,v5] (.node [v0,v1,v2,v3,v178,v90] (.node [v0,v1,v2,v3,v1550,v5] (.node [v0,v1,v2,v3,v270,v5] (.node [v0,v1,v2,v3,v1332,v178] .nil .nil) .nil) (.node [v0,v1,v2,v3,v178,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1551,v5] (.node [v0,v1,v2,v3,v1552,v5] (.node [v0,v1,v2,v3,v178,v88] .nil .nil) .nil) (.node [v0,v1,v2,v3,v280,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1553,v5] (.node [v0,v1,v2,v3,v20,v88] (.node [v0,v1,v2,v3,v20,v90] (.node [v0,v1,v2,v3,v20,v315] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1554,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1329,v220] (.node [v0,v1,v2,v3,v1555,v5] .nil .nil) (.node [v0,v1,v2,v3,v247,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrr : everyKey (rowOK 4 tree_4) tree_5rrrlrr = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1556] tree_5rrrlrl tree_5rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by
  change (_ && everyKey _ tree_5rrrlrl && everyKey _ tree_5rrrlrr) = true
  rw [ok_tree_5rrrlrl, ok_tree_5rrrlrr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1557] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1558,v5] (.node [v0,v1,v2,v3,v1559,v5] (.node [v0,v1,v2,v3,v253,v5] (.node [v0,v1,v2,v3,v220,v88] (.node [v0,v1,v2,v3,v220,v90] (.node [v0,v1,v2,v3,v220,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1336,v177] .nil .nil)) (.node [v0,v1,v2,v3,v177,v88] (.node [v0,v1,v2,v3,v177,v90] (.node [v0,v1,v2,v3,v177,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1560,v5] .nil .nil))) (.node [v0,v1,v2,v3,v18,v5] (.node [v0,v1,v2,v3,v1561,v5] (.node [v0,v1,v2,v3,v1562,v5] (.node [v0,v1,v2,v3,v1563,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v251,v5] .nil .nil)) (.node [v0,v1,v2,v3,v18,v88] (.node [v0,v1,v2,v3,v18,v125] (.node [v0,v1,v2,v3,v18,v90] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1564,v5] .nil .nil)))) (.node [v0,v1,v2,v13,v4,v5] (.node [v0,v1,v2,v1565,v4,v88] (.node [v0,v1,v2,v1566,v4,v5] (.node [v0,v1,v2,v802,v4,v5] (.node [v0,v1,v2,v1567,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v180,v4,v88] .nil .nil)) (.node [v0,v1,v2,v801,v4,v5] (.node [v0,v1,v2,v233,v4,v88] (.node [v0,v1,v2,v1568,v4,v88] .nil .nil) .nil) (.node [v0,v1,v2,v13,v4] .nil .nil))) (.node [v0,v1,v2,v1569,v4,v5] (.node [v0,v1,v2,v139,v4,v224] (.node [v0,v1,v2,v139,v160,v4] (.node [v0,v1,v2,v141,v4,v88] .nil .nil) .nil) (.node [v0,v1,v2,v1570,v4,v5] .nil .nil)) (.node [v0,v1,v2,v158,v4,v224] (.node [v0,v1,v2,v15,v4,v5] (.node [v0,v1,v2,v15,v4] .nil .nil) .nil) (.node [v0,v1,v2,v179,v4,v88] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrll : everyKey (rowOK 4 tree_4) tree_5rrrrll = true := by decide +kernel
def tree_5rrrrlr : BinaryTree (List W) := (.node [v0,v1,v3,v4,v1571,v5] (.node [v0,v1,v1572,v3,v4,v5] (.node [v0,v1,v800,v3,v4,v5] (.node [v0,v1,v2,v4,v266,v88] (.node [v0,v1,v2,v4,v258,v5] (.node [v0,v1,v2,v1573,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v4,v260,v227] .nil .nil)) (.node [v0,v1,v1574,v3,v4,v90] (.node [v0,v1,v1574,v3,v4,v5] (.node [v0,v1,v1575,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1576,v3,v4,v5] .nil .nil))) (.node [v0,v1,v403,v92,v260,v5] (.node [v0,v1,v1577,v3,v4,v5] (.node [v0,v1,v1578,v3,v4,v5] (.node [v0,v1,v1579,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1580,v3,v4,v5] .nil .nil)) (.node [v0,v1,v3,v118,v265,v5] (.node [v0,v1,v3,v118,v92,v5] (.node [v0,v1,v1245,v4,v5,v224] .nil .nil) .nil) (.node [v0,v1,v3,v4,v1353,v92] .nil .nil)))) (.node [v0,v622,v2,v3,v4,v5] (.node [v0,v1,v3,v317,v92,v5] (.node [v0,v1,v3,v4,v92,v89] (.node [v0,v1,v3,v4,v92,v90] (.node [v0,v1,v3,v4,v92,v5] .nil .nil) .nil) (.node [v0,v1,v3,v4,v92,v88] .nil .nil)) (.node [v0,v1,v3,v265,v266,v5] (.node [v0,v1,v3,v92,v260,v5] (.node [v0,v1,v3,v18,v5,v224] .nil .nil) .nil) (.node [v0,v1581,v2,v3,v4,v5] .nil .nil))) (.node [v0,v170,v2,v3,v4,v90] (.node [v0,v1582,v2,v3,v4,v90] (.node [v0,v269,v2,v3,v4,v90] (.node [v0,v1583,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1584,v2,v3,v4,v90] .nil .nil)) (.node [v0,v17,v2,v3,v4,v5] (.node [v0,v17,v2,v3,v4] (.node [v0,v628,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v75,v2,v3,v4,v90] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrlr : everyKey (rowOK 4 tree_4) tree_5rrrrlr = true := by decide +kernel
def tree_5rrrrl : BinaryTree (List W) := .node [v0,v1,v2,v174,v4,v227] tree_5rrrrll tree_5rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by
  change (_ && everyKey _ tree_5rrrrll && everyKey _ tree_5rrrrlr) = true
  rw [ok_tree_5rrrrll, ok_tree_5rrrrlr]
  decide +kernel
def tree_5rrrrrl : BinaryTree (List W) := (.node [v1585,v1,v2,v3,v4,v5] (.node [v0,v2,v275,v3,v4,v98] (.node [v0,v2,v1586,v3,v4,v5] (.node [v0,v83,v2,v22,v3,v4] (.node [v0,v1587,v2,v3,v4,v5] (.node [v0,v73,v2,v3,v4,v96] .nil .nil) .nil) (.node [v0,v2,v31,v3,v4,v5] .nil .nil)) (.node [v0,v2,v199,v3,v4,v96] (.node [v0,v2,v22,v3,v4,v5] (.node [v0,v2,v22,v3,v4] .nil .nil) .nil) (.node [v0,v2,v292,v3,v4,v90] .nil .nil))) (.node [v627,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v4,v318,v90] (.node [v0,v2,v3,v4,v284,v5] (.node [v0,v2,v3,v1588,v4,v5] .nil .nil) .nil) (.node [v0,v2,v3,v4,v286,v98] .nil .nil)) (.node [v1589,v1,v2,v3,v4,v88] (.node [v1589,v1,v2,v3,v4,v5] (.node [v1590,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1591,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v415,v319,v1,v2,v3,v4] (.node [v59,v1,v2,v1592,v4,v5] (.node [v401,v1,v1593,v3,v4,v5] (.node [v401,v14,v1,v3,v4,v5] (.node [v1594,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v59,v16,v1,v2,v4,v5] .nil .nil)) (.node [v35,v1,v2,v3,v317,v5] (.node [v35,v1,v2,v3,v4,v5] (.node [v397,v35,v1,v2,v3,v5] .nil .nil) .nil) (.node [v35,v1,v2,v3,v5] .nil .nil))) (.node [v129,v119,v2,v3,v4,v5] (.node [v319,v1,v2,v3,v4,v894] (.node [v319,v1,v2,v3,v4,v5] (.node [v319,v1,v2,v3,v4] .nil .nil) .nil) (.node [v371,v2,v31,v3,v4,v5] .nil .nil)) (.node [v129,v1,v2,v3,v118,v5] (.node [v129,v1,v83,v2,v3,v4] (.node [v129,v1,v183,v4,v5,v224] .nil .nil) .nil) (.node [v129,v1,v2,v3,v4,v124] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrrl = true := by decide +kernel
def tree_5rrrrrr : BinaryTree (List W) := (.node [v1,v2,v31,v3,v4,v5] (.node [v1595,v1,v2,v3,v4,v5] (.node [v1596,v1,v2,v3,v4,v88] (.node [v129,v1,v2,v3,v4,v88] (.node [v129,v1,v2,v3,v4,v90] (.node [v129,v1,v2,v3,v4,v1462] .nil .nil) .nil) (.node [v1596,v1,v2,v3,v4,v5] .nil .nil)) (.node [v295,v1,v2,v3,v4,v88] (.node [v295,v1,v2,v3,v4,v90] (.node [v295,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v295,v1,v2,v3,v4,v161] .nil .nil))) (.node [v14,v1,v133,v3,v4,v5] (.node [v16,v1,v2,v4,v5] (.node [v16,v1,v2,v174,v4,v5] (.node [v16,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v14,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1040,v2,v3,v4,v5,v96] (.node [v409,v2,v3,v149,v286,v5] (.node [v14,v1,v3,v4,v5] .nil .nil) .nil) (.node [v1,v83,v2,v3,v4,v149] .nil .nil)))) (.node [v1,v2,v3,v4,v149,v147] (.node [v1,v2,v3,v81,v149,v5] (.node [v1,v2,v403,v3,v149,v5] (.node [v1,v2,v1597,v3,v4,v5] (.node [v1,v2,v1598,v3,v4,v5] .nil .nil) .nil) (.node [v1,v2,v3,v1599,v4,v5] .nil .nil)) (.node [v1,v2,v3,v4,v1600,v5] (.node [v1,v2,v3,v4,v1340,v149] (.node [v1,v2,v3,v81,v317,v5] .nil .nil) .nil) (.node [v1,v2,v3,v4,v149,v5] .nil .nil))) (.node [v1,v2,v3,v149,v265,v5] (.node [v1,v2,v3,v20,v5,v96] (.node [v1,v2,v3,v4,v149,v88] (.node [v1,v2,v3,v4,v149,v90] .nil .nil) .nil) (.node [v1,v2,v3,v149,v286,v5] .nil .nil)) (.node [v2,v31,v3,v4,v5] (.node [v1,v2,v3,v317,v318,v5] .nil .nil) (.node [v2,v31,v3,v4,v5,v96] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrrr = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := .node [v129,v1,v2,v3,v4,v5] tree_5rrrrrl tree_5rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by
  change (_ && everyKey _ tree_5rrrrrl && everyKey _ tree_5rrrrrr) = true
  rw [ok_tree_5rrrrrl, ok_tree_5rrrrrr]
  decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v0,v73,v2,v3,v160,v4] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1601,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1602] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v1603,v3,v4] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v157,v86,v1,v2,v3,v4] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6llllll : BinaryTree (List W) := (.node [v327,v0,v1,v2,v3,v4,v5] (.node [v1604,v0,v1,v2,v3,v4,v5] (.node [v1604,v84,v0,v1,v2,v3,v4] (.node [v1604,v36,v0,v1,v2,v3,v4] (.node [v1604,v23,v0,v1,v2,v3,v4] .nil .nil) (.node [v1604,v61,v0,v1,v2,v3,v4] .nil .nil)) (.node [v1604,v0,v1,v83,v2,v3,v4] (.node [v1604,v86,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v1605,v0,v1,v2,v3,v4,v5] (.node [v1604,v0,v1,v2,v3,v4,v88] (.node [v1604,v0,v1,v2,v3,v4,v90] .nil .nil) (.node [v1606,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v327,v61,v0,v1,v2,v3,v4] (.node [v1607,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v325,v0,v1,v2,v3,v4,v5] (.node [v330,v84,v0,v1,v2,v3,v4] (.node [v1608,v0,v1,v2,v3,v4,v5] (.node [v1609,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1610,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v325,v23,v0,v1,v2,v3,v4] (.node [v330,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v332,v0,v1,v2,v3,v4,v5] (.node [v332,v36,v0,v1,v2,v3,v4] (.node [v1611,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v28,v23,v0,v1,v2,v3,v4] (.node [v1612,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllll : everyKey (rowOK 5 tree_5) tree_6llllll = true := by decide +kernel
def tree_6lllllr : BinaryTree (List W) := (.node [v350,v0,v1,v2,v3,v4,v5] (.node [v342,v0,v1,v2,v3,v4,v88] (.node [v322,v0,v1,v2,v3,v4,v5] (.node [v28,v0,v1,v2,v3,v4,v5] (.node [v28,v0,v1,v2,v3,v4] .nil .nil) (.node [v28,v0,v1,v2,v3,v4,v88] .nil .nil)) (.node [v342,v0,v1,v2,v3,v4,v5] (.node [v322,v0,v1,v2,v3,v4,v88] .nil .nil) .nil)) (.node [v26,v0,v1,v2,v3,v4,v5] (.node [v26,v70,v0,v1,v2,v3,v4] (.node [v26,v36,v0,v1,v2,v3,v4] .nil .nil) (.node [v26,v0,v1,v2,v3,v4] .nil .nil)) (.node [v350,v23,v0,v1,v2,v3,v4] (.node [v26,v0,v1,v2,v3,v4,v88] .nil .nil) .nil))) (.node [v25,v94,v0,v1,v2,v3,v4] (.node [v1613,v0,v1,v2,v3,v4,v5] (.node [v348,v0,v1,v2,v3,v4,v5] (.node [v348,v23,v0,v1,v2,v3,v4] .nil .nil) (.node [v1614,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v25,v36,v0,v1,v2,v3,v4] (.node [v1615,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v25,v0,v1,v2,v3,v4,v90] (.node [v25,v0,v1,v2,v3,v4,v5] (.node [v25,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v32,v36,v0,v1,v2,v3,v4] (.node [v32,v23,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllllr : everyKey (rowOK 5 tree_5) tree_6lllllr = true := by decide +kernel
def tree_6lllll : BinaryTree (List W) := .node [v28,v58,v0,v1,v2,v3,v4] tree_6llllll tree_6lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by
  change (_ && everyKey _ tree_6llllll && everyKey _ tree_6lllllr) = true
  rw [ok_tree_6llllll, ok_tree_6lllllr]
  decide +kernel
def tree_6llllrl : BinaryTree (List W) := (.node [v391,v23,v0,v1,v2,v3,v4] (.node [v30,v23,v0,v1,v2,v3,v4] (.node [v368,v0,v1,v2,v3,v4,v90] (.node [v32,v0,v1,v2,v3,v4,v5] (.node [v32,v0,v1,v2,v3,v4] .nil .nil) (.node [v368,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v359,v0,v1,v2,v3,v4,v90] (.node [v359,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v30,v0,v1,v2,v3,v4,v90] (.node [v30,v0,v1,v2,v3,v4] (.node [v30,v137,v0,v1,v2,v3,v4] .nil .nil) (.node [v30,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v384,v0,v1,v2,v3,v4,v5] (.node [v384,v23,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v23,v396,v0,v1,v2,v3,v4] (.node [v23,v36,v0,v1,v2,v3,v4] (.node [v23,v23,v0,v1,v2,v3,v4] (.node [v391,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v23,v428,v0,v1,v2,v3,v4] .nil .nil)) (.node [v23,v488,v0,v1,v2,v3,v4] (.node [v23,v481,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v23,v377,v0,v1,v2,v3,v4] (.node [v23,v398,v0,v1,v2,v3,v4] (.node [v23,v394,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v58,v0,v1,v2,v3,v4] (.node [v23,v489,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllrl : everyKey (rowOK 5 tree_5) tree_6llllrl = true := by decide +kernel
def tree_6llllrr : BinaryTree (List W) := (.node [v23,v84,v0,v1,v2,v3,v4] (.node [v23,v399,v0,v1,v2,v3,v4] (.node [v23,v79,v0,v1,v2,v3,v4] (.node [v23,v61,v0,v1,v2,v3,v4] (.node [v23,v378,v0,v1,v2,v3,v4] .nil .nil) (.node [v23,v70,v0,v1,v2,v3,v4] .nil .nil)) (.node [v23,v100,v0,v1,v2,v3,v4] (.node [v23,v400,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v23,v126,v0,v1,v2,v3,v4] (.node [v23,v341,v0,v1,v2,v3,v4] (.node [v23,v444,v0,v1,v2,v3,v4] .nil .nil) (.node [v23,v94,v0,v1,v2,v3,v4] .nil .nil)) (.node [v23,v395,v0,v1,v2,v3,v4] (.node [v23,v69,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v23,v0,v0,v1,v2,v3,v4] (.node [v23,v86,v0,v1,v2,v3,v4] (.node [v23,v163,v0,v1,v2,v3,v4] (.node [v23,v137,v0,v1,v2,v3,v4] .nil .nil) (.node [v23,v402,v0,v1,v2,v3,v4] .nil .nil)) (.node [v23,v86,v1,v2,v3,v4,v5] (.node [v23,v86,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v23,v0,v59,v1,v2,v3,v4] (.node [v23,v0,v200,v1,v2,v3,v4] (.node [v23,v0,v401,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v0,v415,v1,v2,v3,v4] (.node [v23,v0,v397,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllrr : everyKey (rowOK 5 tree_5) tree_6llllrr = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := .node [v23,v63,v0,v1,v2,v3,v4] tree_6llllrl tree_6llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by
  change (_ && everyKey _ tree_6llllrl && everyKey _ tree_6llllrr) = true
  rw [ok_tree_6llllrl, ok_tree_6llllrr]
  decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v32,v126,v0,v1,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrll : BinaryTree (List W) := (.node [v23,v0,v1,v2,v653,v3,v4] (.node [v23,v0,v1,v410,v2,v3,v4] (.node [v23,v0,v370,v1,v2,v3,v4] (.node [v23,v0,v409,v1,v2,v3,v4] (.node [v23,v0,v6,v1,v2,v3,v4] .nil .nil) (.node [v23,v0,v831,v1,v2,v3,v4] .nil .nil)) (.node [v23,v0,v1,v183,v2,v3,v4] (.node [v23,v0,v1,v170,v2,v3,v4] .nil .nil) .nil)) (.node [v23,v0,v1,v2,v133,v3,v4] (.node [v23,v0,v1,v176,v2,v3,v4] (.node [v23,v0,v1,v83,v2,v3,v4] .nil .nil) (.node [v23,v0,v1,v2,v363,v3,v4] .nil .nil)) (.node [v23,v0,v1,v2,v403,v3,v4] (.node [v23,v0,v1,v2,v275,v3,v4] .nil .nil) .nil))) (.node [v23,v0,v1,v2,v3,v4] (.node [v23,v0,v1,v2,v3,v160,v4] (.node [v23,v0,v1,v2,v3,v180,v4] (.node [v23,v0,v1,v2,v324,v3,v4] .nil .nil) (.node [v23,v0,v1,v2,v3,v174,v4] .nil .nil)) (.node [v23,v0,v1,v2,v3,v326,v4] (.node [v23,v0,v1,v2,v3,v553,v4] .nil .nil) .nil)) (.node [v23,v0,v1,v2,v3,v4,v286] (.node [v23,v0,v1,v2,v3,v4,v317] (.node [v23,v0,v1,v2,v3,v4,v392] .nil .nil) .nil) (.node [v23,v0,v1,v2,v3,v4,v260] (.node [v23,v0,v1,v2,v3,v4,v265] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrll : everyKey (rowOK 5 tree_5) tree_6lllrll = true := by decide +kernel
def tree_6lllrlr : BinaryTree (List W) := (.node [v1616,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4,v224] (.node [v23,v0,v1,v2,v3,v4,v88] (.node [v23,v0,v1,v2,v3,v4,v90] (.node [v23,v0,v1,v2,v3,v4,v894] .nil .nil) (.node [v23,v0,v1,v2,v3,v4,v718] .nil .nil)) (.node [v23,v0,v1,v2,v3,v4,v96] (.node [v23,v0,v1,v2,v3,v4,v555] .nil .nil) .nil)) (.node [v433,v0,v1,v2,v3,v4,v5] (.node [v23,v415,v1,v2,v3,v4,v5] (.node [v23,v415,v1,v2,v3,v4] .nil .nil) (.node [v433,v36,v0,v1,v2,v3,v4] .nil .nil)) (.node [v429,v0,v1,v2,v3,v4,v5] (.node [v429,v36,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v428,v84,v0,v1,v2,v3,v4] (.node [v1617,v0,v1,v2,v3,v4,v5] (.node [v1618,v0,v1,v2,v3,v4,v5] (.node [v1619,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1620,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v428,v61,v0,v1,v2,v3,v4] (.node [v428,v36,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v428,v86,v0,v1,v2,v3,v4] (.node [v428,v84,v0,v2,v3,v4,v5] (.node [v428,v84,v0,v2,v3,v4] .nil .nil) .nil) (.node [v428,v0,v1,v83,v2,v3,v4] (.node [v428,v0,v831,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrlr : everyKey (rowOK 5 tree_5) tree_6lllrlr = true := by decide +kernel
def tree_6lllrl : BinaryTree (List W) := .node [v23,v0,v1,v2,v3,v4,v5] tree_6lllrll tree_6lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by
  change (_ && everyKey _ tree_6lllrll && everyKey _ tree_6lllrlr) = true
  rw [ok_tree_6lllrll, ok_tree_6lllrlr]
  decide +kernel
def tree_6lllrrl : BinaryTree (List W) := (.node [v36,v489,v0,v1,v2,v3,v4] (.node [v36,v36,v0,v1,v2,v3,v4] (.node [v436,v0,v1,v2,v3,v4,v5] (.node [v428,v0,v1,v2,v3,v4,v88] (.node [v428,v0,v1,v2,v3,v4,v90] .nil .nil) (.node [v436,v36,v0,v1,v2,v3,v4] .nil .nil)) (.node [v442,v0,v1,v2,v3,v4,v5] (.node [v442,v36,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v36,v394,v0,v1,v2,v3,v4] (.node [v36,v488,v0,v1,v2,v3,v4] (.node [v36,v481,v0,v1,v2,v3,v4] .nil .nil) (.node [v36,v396,v0,v1,v2,v3,v4] .nil .nil)) (.node [v36,v377,v0,v1,v2,v3,v4] (.node [v36,v398,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v36,v400,v0,v1,v2,v3,v4] (.node [v36,v61,v0,v1,v2,v3,v4] (.node [v36,v63,v0,v1,v2,v3,v4] (.node [v36,v58,v0,v1,v2,v3,v4] .nil .nil) (.node [v36,v378,v0,v1,v2,v3,v4] .nil .nil)) (.node [v36,v79,v0,v1,v2,v3,v4] (.node [v36,v70,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v36,v444,v0,v1,v2,v3,v4] (.node [v36,v399,v0,v1,v2,v3,v4] (.node [v36,v100,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v444,v0,v1,v3,v4,v5] (.node [v36,v444,v0,v1,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrrl : everyKey (rowOK 5 tree_5) tree_6lllrrl = true := by decide +kernel
def tree_6lllrrr : BinaryTree (List W) := (.node [v36,v0,v200,v1,v2,v3,v4] (.node [v36,v163,v0,v1,v2,v3,v4] (.node [v36,v395,v0,v1,v2,v3,v4] (.node [v36,v126,v0,v1,v2,v3,v4] (.node [v36,v94,v0,v1,v2,v3,v4] .nil .nil) (.node [v36,v69,v0,v1,v2,v3,v4] .nil .nil)) (.node [v36,v137,v0,v1,v2,v3,v4] (.node [v36,v84,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v36,v175,v0,v1,v2,v3,v4] (.node [v36,v86,v0,v1,v2,v3,v4] (.node [v36,v402,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v0,v401,v1,v2,v3,v4] (.node [v36,v0,v362,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v36,v0,v831,v1,v2,v3,v4] (.node [v36,v0,v371,v1,v2,v3,v4] (.node [v36,v0,v397,v1,v2,v3,v4] (.node [v36,v0,v59,v1,v2,v3,v4] .nil .nil) (.node [v36,v0,v415,v1,v2,v3,v4] .nil .nil)) (.node [v36,v0,v409,v1,v2,v3,v4] (.node [v36,v0,v6,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v36,v0,v1,v183,v2,v3,v4] (.node [v36,v0,v1,v269,v2,v3,v4] (.node [v36,v0,v352,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v0,v1,v83,v2,v3,v4] (.node [v36,v0,v1,v410,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrrr : everyKey (rowOK 5 tree_5) tree_6lllrrr = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := .node [v36,v341,v0,v1,v2,v3,v4] tree_6lllrrl tree_6lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by
  change (_ && everyKey _ tree_6lllrrl && everyKey _ tree_6lllrrr) = true
  rw [ok_tree_6lllrrl, ok_tree_6lllrrr]
  decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v428,v0,v1,v2,v3,v4,v5] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v23,v0,v371,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrlll : BinaryTree (List W) := (.node [v36,v0,v1,v2,v3,v4,v443] (.node [v36,v0,v1,v2,v339,v3,v4] (.node [v36,v0,v1,v2,v275,v3,v4] (.node [v36,v0,v1,v2,v2,v3,v4] (.node [v36,v0,v1,v83,v3,v4,v5] .nil .nil) (.node [v36,v0,v1,v2,v133,v3,v4] .nil .nil)) (.node [v36,v0,v1,v2,v653,v3,v4] (.node [v36,v0,v1,v2,v403,v3,v4] .nil .nil) .nil)) (.node [v36,v0,v1,v2,v3,v553,v4] (.node [v36,v0,v1,v2,v3,v174,v4] (.node [v36,v0,v1,v2,v3,v233,v4] .nil .nil) (.node [v36,v0,v1,v2,v3,v160,v4] .nil .nil)) (.node [v36,v0,v1,v2,v3,v4] (.node [v36,v0,v1,v2,v3,v333,v4] .nil .nil) .nil))) (.node [v36,v0,v1,v2,v3,v4,v90] (.node [v36,v0,v1,v2,v3,v4,v260] (.node [v36,v0,v1,v2,v3,v4,v286] (.node [v36,v0,v1,v2,v3,v4,v317] .nil .nil) (.node [v36,v0,v1,v2,v3,v4,v265] .nil .nil)) (.node [v36,v0,v1,v2,v3,v4,v894] (.node [v36,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v36,v0,v1,v2,v3,v4,v555] (.node [v36,v0,v1,v2,v3,v4,v88] (.node [v36,v0,v1,v2,v3,v4,v718] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v4,v224] (.node [v36,v0,v1,v2,v3,v4,v96] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlll : everyKey (rowOK 5 tree_5) tree_6llrlll = true := by decide +kernel
def tree_6llrllr : BinaryTree (List W) := (.node [v481,v0,v1,v2,v3,v4,v5] (.node [v481,v61,v0,v1,v2,v3,v4] (.node [v41,v0,v1,v2,v3,v4] (.node [v43,v0,v1,v2,v3,v4,v5] (.node [v43,v0,v1,v2,v3,v4] .nil .nil) (.node [v41,v0,v1,v2,v275,v3,v4] .nil .nil)) (.node [v1621,v0,v1,v2,v3,v4,v5] (.node [v41,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v481,v86,v0,v1,v2,v3,v4] (.node [v481,v61,v0,v1,v2,v4,v5] (.node [v481,v61,v0,v1,v2,v4] .nil .nil) (.node [v481,v84,v0,v1,v2,v3,v4] .nil .nil)) (.node [v481,v0,v1,v2,v653,v4,v5] (.node [v481,v0,v1,v83,v2,v3,v4] .nil .nil) .nil))) (.node [v488,v489,v0,v1,v2,v3,v4] (.node [v45,v0,v1,v2,v3,v4] (.node [v481,v0,v1,v2,v3,v4,v88] (.node [v481,v0,v1,v2,v3,v4,v90] .nil .nil) (.node [v45,v0,v1,v2,v3,v174,v4] .nil .nil)) (.node [v488,v489,v0,v1,v2,v3] (.node [v45,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v488,v84,v0,v1,v2,v3,v4] (.node [v488,v61,v0,v1,v2,v3,v4] (.node [v488,v489,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v488,v0,v1,v83,v2,v3,v4] (.node [v488,v86,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrllr : everyKey (rowOK 5 tree_5) tree_6llrllr = true := by decide +kernel
def tree_6llrll : BinaryTree (List W) := .node [v43,v0,v1,v2,v133,v3,v4] tree_6llrlll tree_6llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by
  change (_ && everyKey _ tree_6llrlll && everyKey _ tree_6llrllr) = true
  rw [ok_tree_6llrlll, ok_tree_6llrllr]
  decide +kernel
def tree_6llrlrl : BinaryTree (List W) := (.node [v48,v0,v1,v2,v3,v4] (.node [v44,v0,v1,v2,v3,v4,v5] (.node [v488,v0,v1,v2,v3,v4,v555] (.node [v488,v0,v1,v2,v3,v4,v90] (.node [v488,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v488,v0,v1,v2,v3,v4,v88] .nil .nil)) (.node [v44,v0,v1,v2,v3,v4,v317] (.node [v44,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v40,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v3,v4] (.node [v1622,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v40,v0,v1,v2,v3,v4,v265] .nil .nil)) (.node [v1623,v0,v1,v2,v3,v4,v5] (.node [v1624,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v505,v61,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v3,v4,v5] (.node [v48,v0,v1,v2,v3,v4,v96] (.node [v48,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v47,v0,v1,v2,v3,v4] .nil .nil)) (.node [v1625,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v3,v4,v224] .nil .nil) .nil)) (.node [v1626,v0,v1,v2,v3,v4,v5] (.node [v1627,v0,v1,v2,v3,v4,v5] (.node [v505,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1628,v0,v1,v2,v3,v4,v5] (.node [v1629,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlrl : everyKey (rowOK 5 tree_5) tree_6llrlrl = true := by decide +kernel
def tree_6llrlrr : BinaryTree (List W) := (.node [v396,v61,v0,v1,v2,v3,v4] (.node [v1630,v0,v1,v2,v3,v4,v5] (.node [v511,v84,v0,v1,v2,v3,v4] (.node [v1631,v0,v1,v2,v3,v4,v5] (.node [v1632,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1633,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1634,v0,v1,v2,v3,v4,v5] (.node [v511,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v503,v86,v0,v1,v2,v3,v4] (.node [v1635,v0,v1,v2,v3,v4,v5] (.node [v1636,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v396,v394,v0,v1,v2,v3,v5] (.node [v503,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v396,v0,v1,v83,v2,v3,v4] (.node [v396,v86,v0,v1,v2,v3,v4] (.node [v396,v137,v1,v2,v3,v4,v5] (.node [v396,v84,v0,v1,v2,v3,v4] .nil .nil) (.node [v396,v402,v1,v2,v3,v4,v5] .nil .nil)) (.node [v396,v0,v409,v1,v2,v3,v5] (.node [v396,v0,v397,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v396,v0,v1,v2,v3,v4,v88] (.node [v396,v0,v1,v2,v3,v4,v90] (.node [v396,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v396,v397,v1,v2,v3,v4,v5] (.node [v396,v0,v1,v2,v3,v317,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlrr : everyKey (rowOK 5 tree_5) tree_6llrlrr = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := .node [v1637,v0,v1,v2,v3,v4,v5] tree_6llrlrl tree_6llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by
  change (_ && everyKey _ tree_6llrlrl && everyKey _ tree_6llrlrr) = true
  rw [ok_tree_6llrlrl, ok_tree_6llrlrr]
  decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v488,v0,v1,v2,v3,v553,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrll : BinaryTree (List W) := (.node [v394,v395,v0,v2,v3,v4,v5] (.node [v1638,v0,v1,v2,v3,v4,v5] (.node [v1639,v0,v1,v2,v3,v4,v5] (.node [v520,v0,v1,v2,v3,v4,v5] (.node [v396,v1,v2,v3,v4,v5,v96] .nil .nil) (.node [v1640,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1641,v0,v1,v2,v3,v4,v5] (.node [v1642,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v394,v61,v0,v1,v2,v3,v4] (.node [v1643,v0,v1,v2,v3,v4,v5] (.node [v1644,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v394,v377,v0,v1,v2,v3,v5] .nil .nil)) (.node [v394,v395,v0,v1,v2,v3,v5] (.node [v394,v399,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v394,v0,v1,v2,v403,v3,v5] (.node [v394,v86,v0,v1,v2,v3,v4] (.node [v394,v84,v0,v1,v2,v3,v4] (.node [v394,v395,v0,v2,v3,v5] .nil .nil) (.node [v394,v402,v0,v1,v2,v3,v5] .nil .nil)) (.node [v394,v0,v1,v83,v2,v3,v4] (.node [v394,v0,v409,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v394,v0,v1,v2,v3,v4,v148] (.node [v394,v0,v1,v2,v3,v4,v5] (.node [v394,v0,v1,v2,v3,v4,v146] .nil .nil) .nil) (.node [v394,v0,v1,v2,v3,v4,v88] (.node [v394,v0,v1,v2,v3,v4,v90] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrll : everyKey (rowOK 5 tree_5) tree_6llrrll = true := by decide +kernel
def tree_6llrrlr : BinaryTree (List W) := (.node [v398,v0,v1,v410,v3,v4,v5] (.node [v398,v61,v0,v1,v2,v3,v4] (.node [v523,v0,v1,v83,v2,v3,v4] (.node [v530,v0,v1,v2,v3,v4,v5] (.node [v394,v0,v1,v2,v3,v265,v5] .nil .nil) (.node [v1645,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v398,v377,v0,v1,v2,v3,v5] (.node [v523,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v398,v399,v0,v1,v3,v5] (.node [v398,v399,v0,v1,v2,v3,v5] (.node [v398,v70,v0,v1,v3,v4,v5] .nil .nil) (.node [v398,v399,v0,v1,v3,v4,v5] .nil .nil)) (.node [v398,v86,v0,v1,v2,v3,v4] (.node [v398,v84,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v398,v0,v1,v3,v4,v5,v224] (.node [v398,v0,v1,v2,v3,v4,v90] (.node [v398,v0,v1,v2,v403,v3,v5] (.node [v398,v0,v1,v83,v2,v3,v4] .nil .nil) (.node [v398,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v398,v0,v1,v2,v3,v265,v5] (.node [v398,v0,v1,v2,v3,v4,v88] .nil .nil) .nil)) (.node [v377,v378,v0,v1,v2,v3,v5] (.node [v1646,v0,v1,v2,v3,v4,v5] (.node [v535,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v377,v378,v0,v1,v2,v5] (.node [v377,v378,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrlr : everyKey (rowOK 5 tree_5) tree_6llrrlr = true := by decide +kernel
def tree_6llrrl : BinaryTree (List W) := .node [v394,v0,v1,v2,v3,v286,v5] tree_6llrrll tree_6llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by
  change (_ && everyKey _ tree_6llrrll && everyKey _ tree_6llrrlr) = true
  rw [ok_tree_6llrrll, ok_tree_6llrrlr]
  decide +kernel
def tree_6llrrrl : BinaryTree (List W) := (.node [v377,v0,v1,v2,v3,v260,v5] (.node [v377,v0,v1,v2,v403,v4,v5] (.node [v377,v0,v409,v1,v2,v3,v5] (.node [v377,v86,v0,v1,v2,v3,v4] (.node [v377,v84,v0,v1,v2,v3,v4] .nil .nil) (.node [v377,v0,v397,v1,v2,v3,v5] .nil .nil)) (.node [v377,v0,v1,v83,v2,v3,v4] (.node [v377,v0,v1,v410,v2,v3,v5] .nil .nil) .nil)) (.node [v377,v0,v1,v2,v3,v4,v90] (.node [v377,v0,v1,v2,v3,v4,v5] (.node [v377,v0,v1,v2,v3,v4,v87] .nil .nil) (.node [v377,v0,v1,v2,v3,v4,v82] .nil .nil)) (.node [v377,v0,v1,v2,v3,v317,v5] (.node [v377,v0,v1,v2,v3,v4,v88] .nil .nil) .nil))) (.node [v489,v86,v0,v1,v2,v3,v4] (.node [v39,v0,v1,v2,v3,v5] (.node [v39,v0,v1,v2,v3,v160,v5] (.node [v545,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v39,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v489,v84,v0,v1,v2,v3,v4] (.node [v489,v61,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v489,v0,v1,v2,v3,v4,v5] (.node [v489,v0,v1,v2,v3,v553,v4] (.node [v489,v0,v1,v83,v2,v3,v4] .nil .nil) .nil) (.node [v489,v0,v1,v2,v3,v4,v88] (.node [v489,v0,v1,v2,v3,v4,v90] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrrl : everyKey (rowOK 5 tree_5) tree_6llrrrl = true := by decide +kernel
def tree_6llrrrr : BinaryTree (List W) := (.node [v53,v0,v1,v2,v3,v4,v5] (.node [v1647,v0,v1,v2,v3,v4,v5] (.node [v1648,v0,v1,v2,v3,v4,v5] (.node [v369,v0,v1,v2,v3,v4,v5] (.node [v1649,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v369,v0,v1,v2,v3,v4,v90] .nil .nil)) (.node [v323,v0,v1,v2,v3,v4,v88] (.node [v323,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v52,v0,v1,v2,v3,v4,v5] (.node [v1650,v0,v1,v2,v3,v4,v5] (.node [v1651,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v52,v0,v1,v2,v3,v5,v96] (.node [v52,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v56,v84,v0,v1,v2,v3,v4] (.node [v1652,v0,v1,v2,v3,v4,v5] (.node [v53,v0,v1,v2,v3,v5,v224] (.node [v53,v0,v1,v2,v3,v5] .nil .nil) (.node [v1653,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v56,v61,v0,v1,v2,v3,v4] (.node [v1654,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v1,v2,v3,v4] (.node [v56,v0,v1,v2,v3,v160,v4] .nil .nil) .nil) (.node [v562,v0,v1,v2,v3,v4,v5] (.node [v562,v61,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrrr : everyKey (rowOK 5 tree_5) tree_6llrrrr = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := .node [v489,v0,v1,v2,v3,v5,v555] tree_6llrrrl tree_6llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by
  change (_ && everyKey _ tree_6llrrrl && everyKey _ tree_6llrrrr) = true
  rw [ok_tree_6llrrrl, ok_tree_6llrrrr]
  decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v377,v61,v0,v1,v2,v3,v4] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v396,v397,v1,v2,v3,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v36,v0,v1,v83,v3,v4] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrllll : BinaryTree (List W) := (.node [v58,v84,v0,v1,v2,v3,v4] (.node [v60,v61,v0,v1,v2,v3,v4] (.node [v1655,v0,v1,v2,v3,v4,v5] (.node [v1656,v0,v1,v2,v3,v4,v5] (.node [v1657,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1658,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v60,v58,v0,v1,v2,v3,v4] (.node [v1659,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1660,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v1,v2,v3,v4] (.node [v60,v86,v0,v1,v2,v3,v4] .nil .nil) (.node [v60,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v58,v61,v0,v1,v2,v3,v4] (.node [v58,v63,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v58,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v6,v1,v2,v4,v5] (.node [v58,v86,v0,v1,v2,v3,v4] (.node [v58,v163,v1,v2,v3,v4,v5] .nil .nil) (.node [v58,v0,v59,v1,v2,v4,v5] .nil .nil)) (.node [v58,v0,v1,v2,v3,v248,v5] (.node [v58,v0,v1,v83,v2,v3,v4] .nil .nil) .nil)) (.node [v58,v0,v1,v2,v3,v178,v5] (.node [v58,v0,v1,v2,v3,v4,v88] (.node [v58,v0,v1,v2,v3,v4,v90] .nil .nil) .nil) (.node [v58,v59,v1,v2,v3,v4,v5] (.node [v58,v0,v1,v2,v174,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllll : everyKey (rowOK 5 tree_5) tree_6lrllll = true := by decide +kernel
def tree_6lrlllr : BinaryTree (List W) := (.node [v63,v0,v6,v2,v3,v4,v5] (.node [v63,v61,v0,v1,v2,v3,v4] (.node [v589,v61,v0,v1,v2,v3,v4] (.node [v587,v0,v1,v2,v3,v4,v5] (.node [v586,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1661,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1662,v0,v1,v2,v3,v4,v5] (.node [v589,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v63,v84,v0,v1,v2,v3,v4] (.node [v63,v69,v0,v2,v3,v4,v5] (.node [v63,v69,v0,v1,v2,v4,v5] .nil .nil) (.node [v63,v69,v0,v2,v4,v5] .nil .nil)) (.node [v63,v86,v0,v1,v2,v3,v4] (.node [v63,v163,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v63,v0,v1,v2,v160,v4,v5] (.node [v63,v0,v1,v2,v3,v4,v155] (.node [v63,v0,v1,v2,v3,v152,v4] (.node [v63,v0,v1,v83,v2,v3,v4] .nil .nil) (.node [v63,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v63,v0,v1,v2,v3,v4,v88] (.node [v63,v0,v1,v2,v3,v4,v90] .nil .nil) .nil)) (.node [v598,v61,v0,v1,v2,v3,v4] (.node [v1663,v0,v1,v2,v3,v4,v5] (.node [v591,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v597,v0,v1,v2,v3,v4,v5] (.node [v598,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlllr : everyKey (rowOK 5 tree_5) tree_6lrlllr = true := by decide +kernel
def tree_6lrlll : BinaryTree (List W) := .node [v58,v59,v1,v2,v4,v5] tree_6lrllll tree_6lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by
  change (_ && everyKey _ tree_6lrllll && everyKey _ tree_6lrlllr) = true
  rw [ok_tree_6lrllll, ok_tree_6lrlllr]
  decide +kernel
def tree_6lrllrl : BinaryTree (List W) := (.node [v62,v70,v0,v1,v2,v3,v4] (.node [v378,v0,v1,v2,v3,v4,v90] (.node [v378,v0,v1,v83,v2,v3,v4] (.node [v378,v84,v0,v1,v2,v3,v4] (.node [v378,v399,v0,v1,v2,v3,v5] .nil .nil) (.node [v378,v86,v0,v1,v2,v3,v4] .nil .nil)) (.node [v378,v0,v1,v2,v3,v4,v5] (.node [v378,v0,v1,v2,v403,v3,v5] .nil .nil) .nil)) (.node [v1664,v0,v1,v2,v3,v4,v5] (.node [v378,v0,v1,v2,v3,v265,v5] (.node [v378,v0,v1,v2,v3,v4,v88] .nil .nil) (.node [v378,v0,v1,v2,v4,v260,v5] .nil .nil)) (.node [v62,v61,v0,v1,v2,v3,v4] (.node [v601,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v61,v400,v0,v1,v2,v3,v4] (.node [v61,v61,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v83,v2,v3,v4] .nil .nil) (.node [v62,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v61,v79,v0,v1,v2,v3,v4] (.node [v61,v70,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v61,v444,v0,v1,v2,v3,v4] (.node [v61,v399,v0,v1,v2,v3,v4] (.node [v61,v100,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v61,v94,v0,v1,v2,v3,v4] (.node [v61,v341,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllrl : everyKey (rowOK 5 tree_5) tree_6lrllrl = true := by decide +kernel
def tree_6lrllrr : BinaryTree (List W) := (.node [v61,v0,v415,v1,v2,v3,v4] (.node [v61,v402,v0,v1,v2,v3,v4] (.node [v61,v137,v0,v1,v2,v3,v4] (.node [v61,v395,v0,v1,v2,v3,v4] (.node [v61,v69,v0,v1,v2,v3,v4] .nil .nil) (.node [v61,v84,v0,v1,v2,v3,v4] .nil .nil)) (.node [v61,v157,v0,v1,v2,v3,v4] (.node [v61,v163,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v61,v0,v200,v1,v2,v3,v4] (.node [v61,v0,v579,v1,v2,v3,v4] (.node [v61,v86,v0,v1,v2,v3,v4] .nil .nil) (.node [v61,v0,v401,v1,v2,v3,v4] .nil .nil)) (.node [v61,v0,v397,v1,v2,v3,v4] (.node [v61,v0,v59,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v61,v0,v1,v183,v2,v3,v4] (.node [v61,v0,v409,v1,v2,v3,v4] (.node [v61,v0,v6,v1,v2,v3,v4] (.node [v61,v0,v371,v1,v2,v3,v4] .nil .nil) (.node [v61,v0,v558,v1,v2,v3,v4] .nil .nil)) (.node [v61,v0,v1,v73,v2,v3,v4] (.node [v61,v0,v831,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v61,v0,v1,v83,v2,v3,v4] (.node [v61,v0,v1,v410,v2,v3,v4] (.node [v61,v0,v1,v226,v2,v3,v4] .nil .nil) .nil) (.node [v61,v0,v1,v2,v133,v3,v4] (.node [v61,v0,v1,v2,v604,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllrr : everyKey (rowOK 5 tree_5) tree_6lrllrr = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := .node [v61,v126,v0,v1,v2,v3,v4] tree_6lrllrl tree_6lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by
  change (_ && everyKey _ tree_6lrllrl && everyKey _ tree_6lrllrr) = true
  rw [ok_tree_6lrllrl, ok_tree_6lrllrr]
  decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v378,v61,v0,v1,v2,v3,v4] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrll : BinaryTree (List W) := (.node [v61,v0,v1,v2,v3,v4,v5] (.node [v61,v0,v1,v2,v3,v553,v4] (.node [v61,v0,v1,v2,v3,v3,v4] (.node [v61,v0,v1,v2,v506,v3,v4] (.node [v61,v0,v1,v2,v403,v3,v4] .nil .nil) (.node [v61,v0,v1,v2,v653,v3,v4] .nil .nil)) (.node [v61,v0,v1,v2,v3,v160,v4] (.node [v61,v0,v1,v2,v3,v174,v4] .nil .nil) .nil)) (.node [v61,v0,v1,v2,v3,v4,v286] (.node [v61,v0,v1,v2,v3,v4,v599] (.node [v61,v0,v1,v2,v3,v4] .nil .nil) (.node [v61,v0,v1,v2,v3,v4,v317] .nil .nil)) (.node [v61,v0,v1,v2,v3,v4,v260] (.node [v61,v0,v1,v2,v3,v4,v265] .nil .nil) .nil))) (.node [v61,v0,v1,v2,v3,v4,v224] (.node [v61,v0,v1,v2,v3,v4,v88] (.node [v61,v0,v1,v2,v3,v4,v90] (.node [v61,v0,v1,v2,v3,v4,v894] .nil .nil) (.node [v61,v0,v1,v2,v3,v4,v718] .nil .nil)) (.node [v61,v0,v1,v2,v3,v4,v96] (.node [v61,v0,v1,v2,v3,v4,v555] .nil .nil) .nil)) (.node [v639,v0,v1,v2,v3,v4,v5] (.node [v61,v0,v1,v2,v4,v88] (.node [v61,v0,v1,v2,v4,v5,v88] .nil .nil) .nil) (.node [v70,v341,v0,v1,v2,v4,v5] (.node [v641,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrll : everyKey (rowOK 5 tree_5) tree_6lrlrll = true := by decide +kernel
def tree_6lrlrlr : BinaryTree (List W) := (.node [v67,v0,v1,v2,v3,v4,v5] (.node [v70,v0,v1,v2,v3,v4,v90] (.node [v70,v0,v1,v183,v3,v4,v5] (.node [v70,v84,v0,v1,v2,v3,v4] (.node [v70,v341,v0,v1,v4,v5] .nil .nil) (.node [v70,v86,v0,v1,v2,v3,v4] .nil .nil)) (.node [v70,v0,v1,v2,v3,v4,v5] (.node [v70,v0,v1,v83,v2,v3,v4] .nil .nil) .nil)) (.node [v1665,v0,v1,v2,v3,v4,v5] (.node [v70,v0,v1,v2,v4,v5,v224] (.node [v70,v0,v1,v2,v3,v4,v88] .nil .nil) (.node [v70,v0,v1,v3,v4,v265,v5] .nil .nil)) (.node [v537,v0,v1,v2,v3,v4,v5] (.node [v1666,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v647,v0,v1,v2,v3,v4,v5] (.node [v74,v0,v1,v2,v3,v4,v5] (.node [v67,v0,v1,v2,v4,v5,v96] (.node [v67,v0,v1,v2,v4,v5] .nil .nil) (.node [v74,v0,v1,v2,v3,v4] .nil .nil)) (.node [v1667,v0,v1,v2,v3,v4,v5] (.node [v74,v0,v1,v2,v3,v4,v90] .nil .nil) .nil)) (.node [v108,v0,v1,v403,v3,v4,v5] (.node [v108,v0,v1,v2,v3,v4,v5] (.node [v650,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v85,v0,v1,v2,v403,v3,v4] (.node [v108,v0,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrlr : everyKey (rowOK 5 tree_5) tree_6lrlrlr = true := by decide +kernel
def tree_6lrlrl : BinaryTree (List W) := .node [v70,v341,v0,v1,v3,v4,v5] tree_6lrlrll tree_6lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by
  change (_ && everyKey _ tree_6lrlrll && everyKey _ tree_6lrlrlr) = true
  rw [ok_tree_6lrlrll, ok_tree_6lrlrlr]
  decide +kernel
def tree_6lrlrrl : BinaryTree (List W) := (.node [v672,v86,v0,v1,v2,v3,v4] (.node [v1668,v0,v1,v2,v3,v4,v5] (.node [v1669,v0,v1,v2,v3,v4,v5] (.node [v666,v84,v0,v1,v2,v3,v4] (.node [v85,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v666,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1670,v0,v1,v2,v3,v4,v5] (.node [v1671,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1672,v0,v1,v2,v3,v4,v5] (.node [v1673,v0,v1,v2,v3,v4,v5] (.node [v1674,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1675,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1676,v0,v1,v2,v3,v4,v5] (.node [v1677,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v79,v0,v1,v2,v313,v3,v5] (.node [v79,v86,v0,v1,v2,v3,v4] (.node [v79,v84,v0,v1,v2,v3,v4] (.node [v672,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v79,v137,v1,v2,v3,v4,v5] .nil .nil)) (.node [v79,v0,v1,v83,v2,v3,v4] (.node [v79,v0,v371,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v79,v0,v1,v2,v3,v4,v315] (.node [v79,v0,v1,v2,v3,v4,v5] (.node [v79,v0,v1,v2,v311,v3,v4] .nil .nil) .nil) (.node [v79,v0,v1,v2,v3,v4,v88] (.node [v79,v0,v1,v2,v3,v4,v90] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrrl : everyKey (rowOK 5 tree_5) tree_6lrlrrl = true := by decide +kernel
def tree_6lrlrrr : BinaryTree (List W) := (.node [v683,v86,v0,v1,v2,v3,v4] (.node [v681,v0,v1,v2,v3,v4,v5] (.node [v97,v84,v0,v1,v2,v3,v4] (.node [v79,v1,v2,v3,v4,v5,v96] (.node [v79,v0,v2,v3,v4,v5,v96] .nil .nil) (.node [v79,v2,v3,v4,v5,v96] .nil .nil)) (.node [v97,v0,v1,v2,v3,v4,v5] (.node [v97,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v1678,v0,v1,v2,v3,v4,v5] (.node [v682,v0,v1,v2,v3,v4,v5] (.node [v679,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1679,v0,v1,v2,v3,v4,v5] (.node [v1680,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v400,v0,v401,v1,v3,v4,v5] (.node [v400,v126,v1,v2,v3,v4,v5] (.node [v1681,v0,v1,v2,v3,v4,v5] (.node [v683,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v400,v100,v0,v1,v3,v4,v5] .nil .nil)) (.node [v400,v86,v0,v1,v2,v3,v4] (.node [v400,v84,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v400,v0,v1,v2,v303,v3,v4] (.node [v400,v0,v1,v83,v2,v3,v4] (.node [v400,v0,v200,v1,v3,v4,v5] .nil .nil) .nil) (.node [v400,v0,v1,v2,v3,v4,v306] (.node [v400,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrrr : everyKey (rowOK 5 tree_5) tree_6lrlrrr = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := .node [v79,v0,v1,v2,v3,v20,v5] tree_6lrlrrl tree_6lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by
  change (_ && everyKey _ tree_6lrlrrl && everyKey _ tree_6lrlrrr) = true
  rw [ok_tree_6lrlrrl, ok_tree_6lrlrrr]
  decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v85,v0,v1,v2,v3,v4] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v61,v0,v1,v2,v275,v3,v4] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrlll : BinaryTree (List W) := (.node [v100,v94,v0,v1,v3,v4,v5] (.node [v101,v0,v1,v2,v3,v4,v5] (.node [v400,v401,v1,v3,v4,v5] (.node [v400,v0,v1,v133,v3,v4,v5] (.node [v400,v0,v1,v2,v3,v4,v88] .nil .nil) (.node [v400,v401,v1,v2,v3,v4,v5] .nil .nil)) (.node [v101,v0,v1,v2,v3,v4] (.node [v101,v0,v1,v83,v2,v3,v4] .nil .nil) .nil)) (.node [v1682,v0,v1,v2,v3,v4,v5] (.node [v1683,v0,v1,v2,v3,v4,v5] (.node [v1684,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1685,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1686,v0,v1,v2,v3,v4,v5] (.node [v1687,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v100,v0,v1,v83,v2,v3,v4] (.node [v100,v84,v0,v1,v2,v3,v4] (.node [v100,v94,v0,v3,v4,v5] (.node [v100,v94,v0,v2,v3,v4,v5] .nil .nil) (.node [v100,v126,v0,v1,v3,v4,v5] .nil .nil)) (.node [v100,v0,v200,v2,v3,v4,v5] (.node [v100,v86,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v100,v0,v1,v2,v3,v4,v195] (.node [v100,v0,v1,v2,v3,v4,v5] (.node [v100,v0,v1,v2,v193,v3,v4] .nil .nil) .nil) (.node [v100,v0,v1,v2,v3,v4,v88] (.node [v100,v0,v1,v2,v3,v4,v90] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlll : everyKey (rowOK 5 tree_5) tree_6lrrlll = true := by decide +kernel
def tree_6lrrllr : BinaryTree (List W) := (.node [v399,v0,v1,v2,v111,v3,v4] (.node [v1688,v0,v1,v2,v3,v4,v5] (.node [v1689,v0,v1,v2,v3,v4,v5] (.node [v699,v0,v1,v2,v3,v4,v5] (.node [v699,v0,v1,v83,v2,v3,v4] .nil .nil) (.node [v1690,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1691,v0,v1,v2,v3,v4,v5] (.node [v1692,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v399,v0,v409,v1,v2,v3,v5] (.node [v399,v86,v0,v1,v2,v3,v4] (.node [v399,v84,v0,v1,v2,v3,v4] .nil .nil) (.node [v399,v0,v397,v1,v2,v3,v5] .nil .nil)) (.node [v399,v0,v1,v83,v2,v3,v4] (.node [v399,v0,v1,v410,v2,v3,v5] .nil .nil) .nil))) (.node [v399,v0,v1,v3,v4,v265,v5] (.node [v399,v0,v1,v2,v3,v4,v88] (.node [v399,v0,v1,v2,v3,v4,v112] (.node [v399,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v399,v0,v1,v2,v3,v4,v90] .nil .nil)) (.node [v399,v0,v1,v2,v3,v260,v5] (.node [v399,v0,v1,v2,v3,v317,v5] .nil .nil) .nil)) (.node [v1693,v0,v1,v2,v3,v4,v5] (.node [v524,v0,v1,v2,v3,v4,v5] (.node [v524,v0,v1,v83,v2,v3,v4] .nil .nil) .nil) (.node [v444,v86,v0,v1,v2,v3,v4] (.node [v444,v84,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrllr : everyKey (rowOK 5 tree_5) tree_6lrrllr = true := by decide +kernel
def tree_6lrrll : BinaryTree (List W) := .node [v100,v0,v1,v275,v3,v4,v5] tree_6lrrlll tree_6lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by
  change (_ && everyKey _ tree_6lrrlll && everyKey _ tree_6lrrllr) = true
  rw [ok_tree_6lrrlll, ok_tree_6lrrllr]
  decide +kernel
def tree_6lrrlrl : BinaryTree (List W) := (.node [v341,v0,v1,v2,v3,v4,v5] (.node [v353,v0,v1,v2,v3,v4,v90] (.node [v444,v0,v1,v3,v4,v5,v718] (.node [v444,v0,v1,v2,v3,v4,v90] (.node [v444,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v444,v0,v1,v2,v3,v4,v88] .nil .nil)) (.node [v353,v0,v1,v2,v3,v4,v5] (.node [v449,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v341,v0,v1,v183,v2,v4,v5] (.node [v341,v84,v0,v1,v2,v3,v4] (.node [v448,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v341,v86,v0,v1,v2,v3,v4] .nil .nil)) (.node [v341,v0,v1,v122,v2,v3,v4] (.node [v341,v0,v1,v83,v2,v3,v4] .nil .nil) .nil))) (.node [v105,v0,v1,v2,v3,v4,v5] (.node [v341,v0,v1,v3,v4,v5,v224] (.node [v341,v0,v1,v2,v3,v4,v90] (.node [v341,v0,v1,v2,v3,v4,v123] .nil .nil) (.node [v341,v0,v1,v2,v3,v4,v88] .nil .nil)) (.node [v1694,v0,v1,v2,v3,v4,v5] (.node [v1695,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1696,v0,v1,v2,v3,v4,v5] (.node [v105,v0,v1,v3,v4,v5,v96] (.node [v105,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v1697,v0,v1,v2,v3,v4,v5] (.node [v710,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlrl : everyKey (rowOK 5 tree_5) tree_6lrrlrl = true := by decide +kernel
def tree_6lrrlrr : BinaryTree (List W) := (.node [v1698,v0,v1,v2,v3,v4,v5] (.node [v113,v0,v1,v2,v3,v4,v5] (.node [v722,v0,v1,v2,v3,v4,v5] (.node [v596,v0,v1,v83,v2,v3,v4] (.node [v340,v0,v1,v2,v3,v4,v88] .nil .nil) (.node [v596,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v113,v0,v1,v183,v2,v3,v5] (.node [v1699,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v116,v0,v1,v2,v3,v4] (.node [v116,v0,v1,v183,v2,v3,v4] (.node [v113,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v1700,v0,v1,v2,v3,v4,v5] (.node [v116,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1701,v0,v1,v2,v3,v4,v5] (.node [v128,v0,v1,v83,v2,v3,v4] (.node [v128,v94,v0,v1,v2,v3,v4] (.node [v1702,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v128,v84,v0,v1,v2,v3,v4] .nil .nil)) (.node [v128,v0,v1,v2,v3,v4,v5] (.node [v128,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v94,v86,v0,v1,v2,v3,v4] (.node [v94,v84,v0,v1,v2,v3,v4] (.node [v94,v69,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v94,v0,v6,v2,v3,v4,v5] (.node [v94,v0,v200,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlrr : everyKey (rowOK 5 tree_5) tree_6lrrlrr = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := .node [v340,v0,v1,v2,v3,v4,v5] tree_6lrrlrl tree_6lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by
  change (_ && everyKey _ tree_6lrrlrl && everyKey _ tree_6lrrlrr) = true
  rw [ok_tree_6lrrlrl, ok_tree_6lrrlrr]
  decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v444,v0,v1,v83,v2,v3,v4] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrll : BinaryTree (List W) := (.node [v131,v0,v1,v2,v3,v4,v5] (.node [v749,v0,v1,v2,v3,v4,v5] (.node [v94,v0,v1,v2,v3,v4,v88] (.node [v94,v0,v1,v2,v3,v4,v5] (.node [v94,v0,v1,v83,v2,v3,v4] .nil .nil) (.node [v94,v0,v1,v2,v3,v4,v90] .nil .nil)) (.node [v94,v0,v2,v275,v3,v4,v5] (.node [v94,v0,v1,v2,v3,v220,v5] .nil .nil) .nil)) (.node [v131,v86,v0,v1,v2,v3,v4] (.node [v1703,v0,v1,v2,v3,v4,v5] (.node [v698,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v131,v126,v0,v1,v2,v3,v4] .nil .nil)) (.node [v131,v0,v1,v2,v3,v4] (.node [v131,v0,v1,v83,v2,v3,v4] .nil .nil) .nil))) (.node [v126,v0,v1,v83,v2,v3,v4] (.node [v126,v0,v401,v1,v3,v4,v5] (.node [v126,v163,v1,v2,v3,v4,v5] (.node [v126,v84,v0,v1,v2,v3,v4] .nil .nil) (.node [v126,v86,v0,v1,v2,v3,v4] .nil .nil)) (.node [v126,v0,v1,v209,v2,v3,v5] (.node [v126,v0,v200,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v126,v0,v1,v2,v3,v4,v88] (.node [v126,v0,v1,v2,v3,v4,v90] (.node [v126,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v126,v0,v1,v133,v3,v4,v5] (.node [v126,v0,v1,v2,v3,v177,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrll : everyKey (rowOK 5 tree_5) tree_6lrrrll = true := by decide +kernel
def tree_6lrrrlr : BinaryTree (List W) := (.node [v1704,v0,v1,v2,v3,v4,v5] (.node [v764,v0,v1,v2,v3,v4,v5] (.node [v1705,v0,v1,v2,v3,v4,v5] (.node [v126,v1,v133,v3,v4,v5] (.node [v126,v1,v2,v133,v3,v4,v5] .nil .nil) (.node [v1706,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v761,v0,v1,v2,v3,v4,v5] (.node [v760,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1707,v0,v1,v2,v3,v4,v5] (.node [v1708,v0,v1,v2,v3,v4,v5] (.node [v707,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1709,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v771,v0,v1,v2,v3,v4,v5] (.node [v771,v84,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v69,v0,v1,v2,v3,v4,v5] (.node [v69,v0,v6,v1,v2,v4,v5] (.node [v69,v86,v0,v1,v2,v3,v4] (.node [v69,v84,v0,v1,v2,v3,v4] .nil .nil) (.node [v69,v0,v200,v2,v3,v4,v5] .nil .nil)) (.node [v69,v0,v1,v83,v2,v3,v4] (.node [v69,v0,v1,v151,v2,v3,v4] .nil .nil) .nil)) (.node [v69,v0,v1,v2,v3,v4,v88] (.node [v69,v0,v1,v2,v3,v4,v90] (.node [v69,v0,v1,v2,v3,v4,v154] .nil .nil) .nil) (.node [v611,v0,v1,v2,v3,v4,v5] (.node [v69,v0,v2,v3,v160,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrlr : everyKey (rowOK 5 tree_5) tree_6lrrrlr = true := by decide +kernel
def tree_6lrrrl : BinaryTree (List W) := .node [v126,v59,v1,v2,v3,v4,v5] tree_6lrrrll tree_6lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by
  change (_ && everyKey _ tree_6lrrrll && everyKey _ tree_6lrrrlr) = true
  rw [ok_tree_6lrrrll, ok_tree_6lrrrlr]
  decide +kernel
def tree_6lrrrrl : BinaryTree (List W) := (.node [v1710,v0,v1,v2,v3,v4,v5] (.node [v395,v0,v409,v1,v2,v3,v5] (.node [v395,v84,v0,v1,v2,v3,v4] (.node [v777,v0,v1,v2,v3,v4,v5] (.node [v777,v84,v0,v1,v2,v3,v4] .nil .nil) (.node [v776,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v395,v0,v397,v1,v2,v3,v5] (.node [v395,v86,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v395,v0,v1,v2,v3,v4,v88] (.node [v395,v0,v1,v2,v3,v4,v5] (.node [v395,v0,v1,v83,v2,v3,v4] .nil .nil) (.node [v395,v0,v1,v2,v3,v4,v90] .nil .nil)) (.node [v395,v0,v2,v3,v4,v286,v5] (.node [v395,v0,v1,v2,v3,v317,v5] .nil .nil) .nil))) (.node [v84,v84,v0,v1,v2,v3,v4] (.node [v135,v86,v0,v1,v2,v3,v4] (.node [v135,v84,v0,v1,v2,v3,v4] (.node [v781,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v135,v137,v0,v1,v2,v3,v4] .nil .nil)) (.node [v135,v0,v1,v2,v3,v4,v5] (.node [v135,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v84,v402,v0,v1,v2,v3,v4] (.node [v84,v163,v0,v1,v2,v3,v4] (.node [v84,v137,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v84,v0,v783,v1,v2,v3,v4] (.node [v84,v86,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrrl = true := by decide +kernel
def tree_6lrrrrr : BinaryTree (List W) := (.node [v84,v0,v1,v183,v2,v3,v4] (.node [v84,v0,v6,v1,v2,v3,v4] (.node [v84,v0,v397,v1,v2,v3,v4] (.node [v84,v0,v198,v1,v2,v3,v4] (.node [v84,v0,v200,v1,v2,v3,v4] .nil .nil) (.node [v84,v0,v59,v1,v2,v3,v4] .nil .nil)) (.node [v84,v0,v371,v1,v2,v3,v4] (.node [v84,v0,v415,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v84,v0,v512,v1,v2,v3,v4] (.node [v84,v0,v409,v1,v2,v3,v4] (.node [v84,v0,v557,v1,v2,v3,v4] .nil .nil) .nil) (.node [v84,v0,v1,v1,v2,v3,v4] (.node [v84,v0,v831,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v84,v0,v1,v2,v653,v3,v4] (.node [v84,v0,v1,v2,v133,v3,v4] (.node [v84,v0,v1,v83,v2,v3,v4] (.node [v84,v0,v1,v410,v2,v3,v4] .nil .nil) (.node [v84,v0,v1,v2,v741,v3,v4] .nil .nil)) (.node [v84,v0,v1,v2,v403,v3,v4] (.node [v84,v0,v1,v2,v275,v3,v4] .nil .nil) .nil)) (.node [v84,v0,v1,v2,v3,v160,v4] (.node [v84,v0,v1,v2,v3,v174,v4] (.node [v84,v0,v1,v2,v3,v139,v4] .nil .nil) .nil) (.node [v84,v0,v1,v2,v3,v4] (.node [v84,v0,v1,v2,v3,v553,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrrr = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := .node [v84,v0,v401,v1,v2,v3,v4] tree_6lrrrrl tree_6lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by
  change (_ && everyKey _ tree_6lrrrrl && everyKey _ tree_6lrrrrr) = true
  rw [ok_tree_6lrrrrl, ok_tree_6lrrrrr]
  decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v1711,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v94,v0,v1,v189,v2,v3,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v400,v0,v1,v2,v3,v4,v90] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v1712,v0,v1,v2,v3,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rlllll : BinaryTree (List W) := (.node [v84,v0,v2,v3,v4,v90] (.node [v84,v0,v1,v2,v3,v4,v90] (.node [v84,v0,v1,v2,v3,v4,v260] (.node [v84,v0,v1,v2,v3,v4,v286] (.node [v84,v0,v1,v2,v3,v4,v317] .nil .nil) (.node [v84,v0,v1,v2,v3,v4,v265] .nil .nil)) (.node [v84,v0,v1,v2,v3,v4,v894] (.node [v84,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v84,v0,v1,v2,v3,v4,v96] (.node [v84,v0,v1,v2,v3,v4,v88] (.node [v84,v0,v1,v2,v3,v4,v718] .nil .nil) (.node [v84,v0,v1,v2,v3,v4,v555] .nil .nil)) (.node [v84,v0,v2,v3,v4,v5,v90] (.node [v84,v0,v1,v2,v3,v4,v224] .nil .nil) .nil))) (.node [v137,v0,v1,v2,v3,v4,v90] (.node [v137,v0,v371,v2,v3,v4,v5] (.node [v819,v0,v1,v2,v3,v4,v5] (.node [v817,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v137,v86,v0,v1,v2,v3,v4] .nil .nil)) (.node [v137,v0,v1,v2,v3,v4,v5] (.node [v137,v0,v1,v83,v2,v3,v4] .nil .nil) .nil)) (.node [v137,v371,v1,v2,v3,v4,v5] (.node [v137,v0,v2,v3,v4,v5,v96] (.node [v137,v0,v1,v2,v3,v4,v88] .nil .nil) .nil) (.node [v137,v1,v2,v3,v4,v317,v5] (.node [v137,v371,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllll : everyKey (rowOK 5 tree_5) tree_6rlllll = true := by decide +kernel
def tree_6rllllr : BinaryTree (List W) := (.node [v143,v1,v2,v3,v4,v5] (.node [v76,v0,v1,v2,v3,v4,v5] (.node [v120,v0,v2,v3,v4,v5,v224] (.node [v120,v0,v1,v2,v3,v4,v5] (.node [v521,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v120,v0,v2,v3,v4,v5] .nil .nil)) (.node [v76,v0,v1,v2,v3,v4] (.node [v1713,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v864,v0,v1,v2,v3,v4,v5] (.node [v1714,v0,v1,v2,v3,v4,v5] (.node [v76,v0,v1,v2,v3,v4,v88] .nil .nil) (.node [v826,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v143,v409,v1,v2,v3,v4,v5] (.node [v143,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v142,v0,v6,v1,v2,v3,v4] (.node [v1715,v0,v1,v2,v3,v4,v5] (.node [v145,v0,v1,v2,v3,v4] (.node [v145,v0,v409,v1,v2,v3,v4] .nil .nil) (.node [v145,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1716,v0,v1,v2,v3,v4,v5] (.node [v1717,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1718,v0,v1,v2,v3,v4,v5] (.node [v142,v0,v1,v2,v3,v4,v5] (.node [v142,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v859,v86,v0,v1,v2,v3,v4] (.node [v1719,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllllr : everyKey (rowOK 5 tree_5) tree_6rllllr = true := by decide +kernel
def tree_6rllll : BinaryTree (List W) := .node [v1720,v0,v1,v2,v3,v4,v5] tree_6rlllll tree_6rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by
  change (_ && everyKey _ tree_6rlllll && everyKey _ tree_6rllllr) = true
  rw [ok_tree_6rlllll, ok_tree_6rllllr]
  decide +kernel
def tree_6rlllrl : BinaryTree (List W) := (.node [v1721,v0,v1,v2,v3,v4,v5] (.node [v163,v0,v1,v2,v3,v4,v298] (.node [v163,v0,v6,v1,v2,v4,v5] (.node [v163,v0,v59,v1,v2,v4,v5] (.node [v163,v86,v0,v1,v2,v3,v4] .nil .nil) (.node [v163,v0,v297,v1,v2,v3,v4] .nil .nil)) (.node [v163,v0,v1,v2,v3,v4,v5] (.node [v163,v0,v1,v83,v2,v3,v4] .nil .nil) .nil)) (.node [v163,v401,v1,v2,v3,v4,v5] (.node [v163,v0,v1,v2,v3,v4,v88] (.node [v163,v0,v1,v2,v3,v4,v90] .nil .nil) (.node [v163,v0,v1,v2,v174,v4,v5] .nil .nil)) (.node [v163,v1,v2,v174,v4,v5] (.node [v163,v1,v2,v3,v174,v4,v5] .nil .nil) .nil))) (.node [v1722,v0,v1,v2,v3,v4,v5] (.node [v613,v0,v1,v2,v3,v4,v5] (.node [v157,v0,v1,v2,v3,v4] (.node [v1723,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v157,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1724,v0,v1,v2,v3,v4,v5] (.node [v869,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v865,v86,v0,v1,v2,v3,v4] (.node [v877,v0,v1,v2,v3,v4,v5] (.node [v1725,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v402,v86,v0,v1,v2,v3,v4] (.node [v865,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllrl : everyKey (rowOK 5 tree_5) tree_6rlllrl = true := by decide +kernel
def tree_6rlllrr : BinaryTree (List W) := (.node [v885,v0,v1,v2,v3,v4,v5] (.node [v402,v1,v2,v3,v4,v317,v5] (.node [v402,v0,v1,v2,v3,v4,v90] (.node [v402,v0,v1,v83,v2,v3,v4] (.node [v402,v0,v409,v1,v2,v3,v5] .nil .nil) (.node [v402,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v402,v0,v1,v2,v3,v317,v5] (.node [v402,v0,v1,v2,v3,v4,v88] .nil .nil) .nil)) (.node [v1726,v0,v1,v2,v3,v4,v5] (.node [v1727,v0,v1,v2,v3,v4,v5] (.node [v402,v1,v2,v3,v317,v5] .nil .nil) (.node [v882,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1728,v0,v1,v2,v3,v4,v5] (.node [v886,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v86,v0,v102,v1,v2,v3,v4] (.node [v86,v86,v0,v1,v2,v3,v4] (.node [v889,v0,v1,v2,v3,v4,v5] (.node [v1729,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1730,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v86,v0,v401,v1,v2,v3,v4] (.node [v86,v0,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v86,v0,v575,v1,v2,v3,v4] (.node [v86,v0,v59,v1,v2,v3,v4] (.node [v86,v0,v200,v1,v2,v3,v4] .nil .nil) .nil) (.node [v86,v0,v504,v1,v2,v3,v4] (.node [v86,v0,v397,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllrr : everyKey (rowOK 5 tree_5) tree_6rlllrr = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := .node [v402,v0,v397,v1,v2,v3,v5] tree_6rlllrl tree_6rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by
  change (_ && everyKey _ tree_6rlllrl && everyKey _ tree_6rlllrr) = true
  rw [ok_tree_6rlllrl, ok_tree_6rlllrr]
  decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v859,v0,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrll : BinaryTree (List W) := (.node [v86,v0,v1,v2,v3,v158,v4] (.node [v86,v0,v1,v410,v2,v3,v4] (.node [v86,v0,v409,v1,v2,v3,v4] (.node [v86,v0,v780,v1,v2,v3,v4] (.node [v86,v0,v371,v1,v2,v3,v4] .nil .nil) (.node [v86,v0,v6,v1,v2,v3,v4] .nil .nil)) (.node [v86,v0,v1,v183,v2,v3,v4] (.node [v86,v0,v831,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v86,v0,v1,v2,v275,v3,v4] (.node [v86,v0,v1,v2,v750,v3,v4] (.node [v86,v0,v1,v83,v2,v3,v4] .nil .nil) (.node [v86,v0,v1,v2,v133,v3,v4] .nil .nil)) (.node [v86,v0,v1,v2,v653,v3,v4] (.node [v86,v0,v1,v2,v403,v3,v4] .nil .nil) .nil))) (.node [v86,v0,v1,v2,v3,v4,v286] (.node [v86,v0,v1,v2,v3,v4] (.node [v86,v0,v1,v2,v3,v160,v4] (.node [v86,v0,v1,v2,v3,v174,v4] .nil .nil) (.node [v86,v0,v1,v2,v3,v553,v4] .nil .nil)) (.node [v86,v0,v1,v2,v3,v4,v317] (.node [v86,v0,v1,v2,v3,v4,v283] .nil .nil) .nil)) (.node [v86,v0,v1,v2,v3,v4,v5] (.node [v86,v0,v1,v2,v3,v4,v260] (.node [v86,v0,v1,v2,v3,v4,v265] .nil .nil) .nil) (.node [v86,v0,v1,v2,v3,v4,v98] (.node [v86,v0,v1,v2,v3,v4,v894] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrll : everyKey (rowOK 5 tree_5) tree_6rllrll = true := by decide +kernel
def tree_6rllrlr : BinaryTree (List W) := (.node [v169,v0,v1,v2,v3,v4,v5] (.node [v86,v1,v2,v3,v4,v894] (.node [v86,v0,v1,v2,v3,v4,v96] (.node [v86,v0,v1,v2,v3,v4,v88] (.node [v86,v0,v1,v2,v3,v4,v718] .nil .nil) (.node [v86,v0,v1,v2,v3,v4,v555] .nil .nil)) (.node [v86,v1,v2,v3,v4,v5,v894] (.node [v86,v0,v1,v2,v3,v4,v224] .nil .nil) .nil)) (.node [v406,v0,v1,v2,v3,v4,v5] (.node [v171,v0,v1,v2,v3,v4] (.node [v171,v0,v371,v1,v2,v3,v4] .nil .nil) (.node [v171,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v169,v0,v1,v2,v3,v4] (.node [v405,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v167,v0,v1,v2,v3,v4,v5] (.node [v404,v0,v1,v2,v3,v4,v5] (.node [v175,v0,v1,v2,v3,v4] (.node [v169,v0,v1,v2,v3,v4,v90] .nil .nil) (.node [v175,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v167,v0,v1,v2,v3,v4] (.node [v408,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v121,v0,v1,v2,v3,v4,v5] (.node [v407,v0,v1,v2,v3,v4,v5] (.node [v167,v0,v1,v2,v3,v4,v88] .nil .nil) .nil) (.node [v121,v1,v2,v3,v4,v5,v224] (.node [v121,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrlr : everyKey (rowOK 5 tree_5) tree_6rllrlr = true := by decide +kernel
def tree_6rllrl : BinaryTree (List W) := .node [v86,v0,v1,v2,v3,v4,v90] tree_6rllrll tree_6rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by
  change (_ && everyKey _ tree_6rllrll && everyKey _ tree_6rllrlr) = true
  rw [ok_tree_6rllrll, ok_tree_6rllrlr]
  decide +kernel
def tree_6rllrrl : BinaryTree (List W) := (.node [v0,v1731,v1,v2,v3,v4,v5] (.node [v0,v417,v1,v2,v3,v4,v5] (.node [v0,v783,v1,v2,v3,v4,v5] (.node [v0,v1732,v1,v2,v3,v4,v5] (.node [v0,v1733,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1734,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v491,v1,v2,v3,v4,v5] (.node [v0,v362,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v282,v1,v2,v3,v4,v5] (.node [v0,v282,v397,v1,v2,v3,v4] (.node [v0,v416,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v282,v1,v2,v3,v4] .nil .nil)) (.node [v0,v1735,v1,v2,v3,v4,v5] (.node [v0,v892,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1736,v1,v2,v3,v4,v5] (.node [v0,v289,v1,v2,v3,v4] (.node [v0,v1737,v1,v2,v3,v4,v5] (.node [v0,v516,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v289,v59,v1,v2,v3,v4] .nil .nil)) (.node [v0,v579,v1,v2,v3,v4,v5] (.node [v0,v289,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1738,v1,v2,v3,v4,v5] (.node [v0,v583,v1,v2,v3,v4,v5] (.node [v0,v936,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1739,v1,v2,v3,v4,v5] (.node [v0,v1740,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrrl : everyKey (rowOK 5 tree_5) tree_6rllrrl = true := by decide +kernel
def tree_6rllrrr : BinaryTree (List W) := (.node [v0,v1741,v1,v2,v3,v4,v5] (.node [v0,v895,v1,v2,v3,v4,v5] (.node [v0,v288,v401,v1,v2,v3,v4] (.node [v0,v192,v1,v2,v3,v4,v5] (.node [v0,v192,v1,v2,v3,v4] .nil .nil) (.node [v0,v1742,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v288,v1,v2,v3,v4,v5] (.node [v0,v288,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v687,v1,v2,v3,v4,v5] (.node [v0,v1743,v1,v2,v3,v4,v5] (.node [v0,v1744,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1745,v1,v2,v3,v4,v5] (.node [v0,v1746,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v401,v1,v2,v3,v4,v90] (.node [v0,v401,v1,v83,v2,v3,v4] (.node [v0,v691,v1,v2,v3,v4,v5] (.node [v0,v691,v1,v83,v2,v3,v4] .nil .nil) (.node [v0,v1747,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v401,v1,v2,v3,v4,v305] (.node [v0,v401,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v102,v1,v2,v3,v4,v5] (.node [v0,v102,v1,v2,v3,v4] (.node [v0,v401,v1,v2,v3,v4,v88] .nil .nil) .nil) (.node [v0,v1748,v1,v2,v3,v4,v5] (.node [v0,v1749,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrrr : everyKey (rowOK 5 tree_5) tree_6rllrrr = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := .node [v0,v192,v200,v1,v2,v3,v4] tree_6rllrrl tree_6rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by
  change (_ && everyKey _ tree_6rllrrl && everyKey _ tree_6rllrrr) = true
  rw [ok_tree_6rllrrl, ok_tree_6rllrrr]
  decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v0,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v86,v0,v415,v1,v2,v3,v4] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrlll : BinaryTree (List W) := (.node [v0,v198,v1,v2,v3,v4] (.node [v0,v200,v1,v2,v3,v4,v88] (.node [v0,v200,v1,v2,v3,v4,v5] (.node [v0,v200,v6,v2,v3,v4,v5] (.node [v0,v988,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v200,v1,v83,v2,v3,v4] .nil .nil)) (.node [v0,v200,v1,v2,v3,v4,v90] (.node [v0,v200,v1,v2,v3,v4,v194] .nil .nil) .nil)) (.node [v0,v1750,v1,v2,v3,v4,v5] (.node [v0,v200,v2,v275,v3,v4,v5] (.node [v0,v200,v1,v275,v3,v4,v5] .nil .nil) (.node [v0,v200,v275,v3,v4,v5] .nil .nil)) (.node [v0,v791,v1,v2,v3,v4,v5] (.node [v0,v1751,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1752,v1,v2,v3,v4,v5] (.node [v0,v1753,v1,v2,v3,v4,v5] (.node [v0,v1754,v1,v2,v3,v4,v5] (.node [v0,v198,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v997,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1755,v1,v2,v3,v4,v5] (.node [v0,v1756,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v59,v1,v2,v3,v4,v5] (.node [v0,v59,v1,v83,v2,v3,v4] (.node [v0,v1757,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v59,v1,v2,v3,v4,v90] (.node [v0,v59,v1,v2,v3,v4,v300] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlll : everyKey (rowOK 5 tree_5) tree_6rlrlll = true := by decide +kernel
def tree_6rlrllr : BinaryTree (List W) := (.node [v0,v1758,v1,v2,v3,v4,v5] (.node [v0,v397,v1,v2,v3,v4,v5] (.node [v0,v1759,v1,v2,v3,v4,v5] (.node [v0,v1760,v1,v2,v3,v4,v5] (.node [v0,v575,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1761,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v397,v1,v2,v403,v3,v5] (.node [v0,v397,v1,v83,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v397,v1,v2,v3,v286,v5] (.node [v0,v397,v1,v2,v3,v4,v90] (.node [v0,v397,v1,v2,v3,v4,v290] .nil .nil) (.node [v0,v397,v1,v2,v3,v4,v88] .nil .nil)) (.node [v0,v504,v1,v2,v3,v4,v5] (.node [v0,v397,v1,v2,v3,v265,v5] .nil .nil) .nil))) (.node [v0,v336,v1,v2,v3,v4,v88] (.node [v0,v415,v1,v2,v3,v4,v88] (.node [v0,v415,v1,v2,v3,v4,v5] (.node [v0,v415,v1,v83,v2,v3,v4] .nil .nil) (.node [v0,v415,v1,v2,v3,v4,v90] .nil .nil)) (.node [v0,v336,v1,v2,v3,v4,v5] (.node [v0,v414,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v371,v1,v2,v3,v4,v5] (.node [v0,v371,v1,v83,v2,v3,v4] (.node [v0,v418,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v371,v1,v2,v3,v4,v90] (.node [v0,v371,v1,v2,v3,v4,v316] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrllr : everyKey (rowOK 5 tree_5) tree_6rlrllr = true := by decide +kernel
def tree_6rlrll : BinaryTree (List W) := .node [v0,v59,v1,v2,v3,v4,v88] tree_6rlrlll tree_6rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by
  change (_ && everyKey _ tree_6rlrlll && everyKey _ tree_6rlrllr) = true
  rw [ok_tree_6rlrlll, ok_tree_6rlrllr]
  decide +kernel
def tree_6rlrlrl : BinaryTree (List W) := (.node [v0,v1762,v1,v2,v3,v4,v5] (.node [v0,v374,v1,v2,v3,v4,v5] (.node [v0,v1763,v1,v2,v3,v4,v5] (.node [v0,v129,v1,v2,v3,v4,v5] (.node [v0,v1764,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1765,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1766,v1,v2,v3,v4,v5] (.node [v0,v896,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1767,v1,v2,v3,v4,v5] (.node [v0,v780,v1,v2,v3,v4,v5] (.node [v0,v374,v1,v2,v3,v4,v90] .nil .nil) (.node [v0,v1014,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1768,v1,v2,v3,v4,v5] (.node [v0,v1769,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v6,v1,v2,v3,v4,v5] (.node [v0,v1770,v1,v2,v3,v4,v5] (.node [v0,v297,v1,v2,v3,v4,v5] (.node [v0,v297,v1,v2,v3,v4] .nil .nil) (.node [v0,v1771,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v6,v1,v83,v2,v3,v4] (.node [v0,v1772,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v6,v1,v2,v3,v4,v88] (.node [v0,v6,v1,v2,v3,v4,v90] (.node [v0,v6,v1,v2,v3,v4,v156] .nil .nil) .nil) (.node [v0,v6,v2,v3,v160,v4,v5] (.node [v0,v6,v1,v2,v160,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlrl : everyKey (rowOK 5 tree_5) tree_6rlrlrl = true := by decide +kernel
def tree_6rlrlrr : BinaryTree (List W) := (.node [v0,v409,v1,v2,v3,v4,v5] (.node [v0,v1036,v1,v2,v3,v4,v5] (.node [v0,v557,v1,v2,v3,v4,v5] (.node [v0,v1773,v1,v2,v3,v4,v5] (.node [v0,v1774,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v558,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1775,v1,v2,v3,v4,v5] (.node [v0,v1776,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1777,v1,v2,v3,v4,v5] (.node [v0,v1778,v1,v2,v3,v4,v5] (.node [v0,v1035,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v409,v1,v2,v403,v3,v5] (.node [v0,v409,v1,v83,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v409,v2,v3,v286,v5] (.node [v0,v409,v1,v2,v3,v286,v5] (.node [v0,v409,v1,v2,v3,v4,v90] (.node [v0,v409,v1,v2,v3,v4,v147] .nil .nil) (.node [v0,v409,v1,v2,v3,v4,v88] .nil .nil)) (.node [v0,v409,v2,v3,v4,v286,v5] (.node [v0,v409,v1,v2,v3,v265,v5] .nil .nil) .nil)) (.node [v0,v512,v1,v2,v3,v4,v5] (.node [v0,v793,v1,v2,v3,v4,v5] (.node [v0,v517,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1779,v1,v2,v3,v4,v5] (.node [v0,v1780,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlrr : everyKey (rowOK 5 tree_5) tree_6rlrlrr = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := .node [v0,v6,v2,v160,v4,v5] tree_6rlrlrl tree_6rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by
  change (_ && everyKey _ tree_6rlrlrl && everyKey _ tree_6rlrlrr) = true
  rw [ok_tree_6rlrlrl, ok_tree_6rlrlrr]
  decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v371,v1,v2,v3,v4,v88] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrll : BinaryTree (List W) := (.node [v0,v352,v1,v2,v3,v4,v5] (.node [v0,v831,v1,v2,v3,v4,v88] (.node [v0,v831,v1,v83,v2,v3,v4] (.node [v0,v1781,v1,v2,v3,v4,v5] (.node [v0,v820,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1046,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v831,v1,v2,v3,v4,v90] (.node [v0,v831,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1047,v1,v2,v3,v4,v5] (.node [v0,v831,v2,v3,v4,v90] (.node [v0,v831,v2,v3,v4,v5,v90] .nil .nil) (.node [v0,v1782,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1048,v1,v2,v3,v4,v5] (.node [v0,v1049,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v119,v2,v3,v4,v5] (.node [v0,v210,v1,v2,v3,v4,v88] (.node [v0,v370,v1,v2,v3,v4,v5] (.node [v0,v1039,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v210,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v119,v1,v2,v3,v4,v5] (.node [v0,v1052,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1,v2,v3,v4,v90] (.node [v0,v1,v1,v2,v3,v4,v5] (.node [v0,v119,v2,v3,v4,v5,v224] .nil .nil) .nil) (.node [v0,v1,v1783,v2,v3,v4,v5] (.node [v0,v1,v1784,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrll : everyKey (rowOK 5 tree_5) tree_6rlrrll = true := by decide +kernel
def tree_6rlrrlr : BinaryTree (List W) := (.node [v0,v1,v1785,v2,v3,v4,v5] (.node [v0,v1,v170,v2,v3,v4,v5] (.node [v0,v1,v1582,v2,v3,v4,v5] (.node [v0,v1,v269,v2,v3,v4] (.node [v0,v1,v804,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v269,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v170,v2,v3,v4] (.node [v0,v1,v1584,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1786,v2,v3,v4,v5] (.node [v0,v1,v1787,v2,v3,v4,v5] (.node [v0,v1,v527,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v803,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1788,v2,v3,v4,v5] (.node [v0,v1,v526,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v1078,v2,v3,v4,v5] (.node [v0,v1,v75,v2,v3,v4,v5] (.node [v0,v1,v151,v2,v3,v4,v5] (.node [v0,v1,v151,v2,v3,v4] .nil .nil) (.node [v0,v1,v1789,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v73,v2,v3,v4,v5] (.node [v0,v1,v73,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v209,v2,v3,v5] (.node [v0,v1,v209,v2,v3,v4,v5] (.node [v0,v1,v1081,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v189,v2,v3,v4,v5] (.node [v0,v1,v1790,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrlr : everyKey (rowOK 5 tree_5) tree_6rlrrlr = true := by decide +kernel
def tree_6rlrrl : BinaryTree (List W) := .node [v0,v1,v1791,v2,v3,v4,v5] tree_6rlrrll tree_6rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by
  change (_ && everyKey _ tree_6rlrrll && everyKey _ tree_6rlrrlr) = true
  rw [ok_tree_6rlrrll, ok_tree_6rlrrlr]
  decide +kernel
def tree_6rlrrrl : BinaryTree (List W) := (.node [v0,v1,v183,v2,v3,v18,v5] (.node [v0,v1,v1085,v83,v2,v3,v4] (.node [v0,v1,v309,v2,v3,v4,v5] (.node [v0,v1,v797,v2,v3,v4,v5] (.node [v0,v1,v1792,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v701,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1793,v2,v3,v4,v5] (.node [v0,v1,v1794,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v183,v2,v3,v4,v90] (.node [v0,v1,v183,v83,v2,v3,v4] (.node [v0,v1,v1085,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v183,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v183,v2,v3,v4,v88] (.node [v0,v1,v183,v2,v3,v4,v125] .nil .nil) .nil))) (.node [v0,v1,v706,v2,v3,v4,v5] (.node [v0,v1,v226,v2,v3,v4] (.node [v0,v1,v183,v3,v4,v5,v224] (.node [v0,v1,v183,v2,v4,v5,v224] .nil .nil) (.node [v0,v1,v183,v4,v5,v224] .nil .nil)) (.node [v0,v1,v617,v2,v3,v4,v5] (.node [v0,v1,v226,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1795,v2,v3,v4,v5] (.node [v0,v1,v1796,v2,v3,v4,v5] (.node [v0,v1,v600,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1797,v2,v3,v4,v5] (.node [v0,v1,v1798,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrrl : everyKey (rowOK 5 tree_5) tree_6rlrrrl = true := by decide +kernel
def tree_6rlrrrr : BinaryTree (List W) := (.node [v0,v1,v1799,v2,v3,v4,v5] (.node [v0,v1,v410,v2,v3,v4,v88] (.node [v0,v1,v410,v2,v403,v3,v5] (.node [v0,v1,v1106,v2,v3,v4,v5] (.node [v0,v1,v1106,v83,v2,v3,v4] .nil .nil) (.node [v0,v1,v410,v83,v2,v3,v4] .nil .nil)) (.node [v0,v1,v410,v2,v3,v4,v90] (.node [v0,v1,v410,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v410,v3,v265,v5] (.node [v0,v1,v410,v3,v4,v265,v5] (.node [v0,v1,v410,v2,v3,v265,v5] .nil .nil) .nil) (.node [v0,v1,v1109,v2,v3,v4,v5] (.node [v0,v1,v1800,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v83,v83,v2,v3,v4] (.node [v0,v1,v1801,v2,v3,v4,v5] (.node [v0,v1,v1110,v2,v3,v4,v5] (.node [v0,v1,v1802,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1101,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1115,v2,v3,v4,v5] (.node [v0,v1,v1803,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v83,v2,v133,v3,v4] (.node [v0,v1,v83,v2,v752,v3,v4] (.node [v0,v1,v83,v2,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v83,v2,v275,v3,v4] (.node [v0,v1,v83,v2,v199,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrrr : everyKey (rowOK 5 tree_5) tree_6rlrrrr = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := .node [v0,v1,v1102,v2,v3,v4,v5] tree_6rlrrrl tree_6rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by
  change (_ && everyKey _ tree_6rlrrrl && everyKey _ tree_6rlrrrr) = true
  rw [ok_tree_6rlrrrl, ok_tree_6rlrrrr]
  decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v189,v2,v3,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1040,v1,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v988,v1,v83,v2,v3,v4] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrllll : BinaryTree (List W) := (.node [v0,v1,v83,v2,v3,v4,v718] (.node [v0,v1,v83,v2,v3,v4,v286] (.node [v0,v1,v83,v2,v3,v553,v4] (.node [v0,v1,v83,v2,v3,v174,v4] (.node [v0,v1,v83,v2,v653,v3,v4] .nil .nil) (.node [v0,v1,v83,v2,v3,v160,v4] .nil .nil)) (.node [v0,v1,v83,v2,v3,v4,v317] (.node [v0,v1,v83,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v83,v2,v3,v4,v5] (.node [v0,v1,v83,v2,v3,v4,v265] (.node [v0,v1,v83,v2,v3,v4,v257] .nil .nil) (.node [v0,v1,v83,v2,v3,v4,v260] .nil .nil)) (.node [v0,v1,v83,v2,v3,v4,v90] (.node [v0,v1,v83,v2,v3,v4,v894] .nil .nil) .nil))) (.node [v0,v1,v83,v3,v4,v718] (.node [v0,v1,v83,v2,v3,v4,v96] (.node [v0,v1,v83,v2,v3,v4,v88] (.node [v0,v1,v83,v2,v3,v4,v227] .nil .nil) (.node [v0,v1,v83,v2,v3,v4,v555] .nil .nil)) (.node [v0,v1,v83,v3,v4,v5,v718] (.node [v0,v1,v83,v2,v3,v4,v224] .nil .nil) .nil)) (.node [v0,v1,v452,v2,v3,v4,v5] (.node [v0,v1,v122,v2,v3,v4,v5] (.node [v0,v1,v122,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v454,v2,v3,v4,v5] (.node [v0,v1,v451,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllll : everyKey (rowOK 5 tree_5) tree_6rrllll = true := by decide +kernel
def tree_6rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v1804,v3,v4,v5] (.node [v0,v1,v215,v2,v3,v4,v5] (.node [v0,v1,v222,v2,v3,v4,v5] (.node [v0,v1,v176,v2,v3,v4,v5] (.node [v0,v1,v176,v2,v3,v4] .nil .nil) (.node [v0,v1,v222,v2,v3,v4] .nil .nil)) (.node [v0,v1,v215,v2,v3,v4] (.node [v0,v1,v222,v2,v3,v4,v90] .nil .nil) .nil)) (.node [v0,v1,v80,v3,v4,v5] (.node [v0,v1,v455,v2,v3,v4,v5] (.node [v0,v1,v215,v2,v3,v4,v88] .nil .nil) (.node [v0,v1,v80,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v80,v3,v4,v5,v96] .nil .nil) .nil))) (.node [v0,v1,v2,v458,v3,v4,v5] (.node [v0,v1,v2,v363,v3,v4,v5] (.node [v0,v1,v2,v1805,v3,v4,v5] (.node [v0,v1,v2,v1806,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v604,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v460,v3,v4,v5] (.node [v0,v1,v2,v459,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1119,v3,v4,v5] (.node [v0,v1,v2,v111,v3,v4,v5] (.node [v0,v1,v2,v111,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1807,v3,v4,v5] (.node [v0,v1,v2,v1808,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlllr : everyKey (rowOK 5 tree_5) tree_6rrlllr = true := by decide +kernel
def tree_6rrlll : BinaryTree (List W) := .node [v0,v1,v453,v2,v3,v4,v5] tree_6rrllll tree_6rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by
  change (_ && everyKey _ tree_6rrllll && everyKey _ tree_6rrlllr) = true
  rw [ok_tree_6rrllll, ok_tree_6rrlllr]
  decide +kernel
def tree_6rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v1809,v3,v4,v5] (.node [v0,v1,v2,v1121,v3,v4,v5] (.node [v0,v1,v2,v193,v3,v4,v5] (.node [v0,v1,v2,v1810,v3,v4,v5] (.node [v0,v1,v2,v1811,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v193,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1812,v3,v4,v5] (.node [v0,v1,v2,v741,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v303,v3,v4] (.node [v0,v1,v2,v1813,v3,v4,v5] (.node [v0,v1,v2,v757,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1814,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1120,v3,v4,v5] (.node [v0,v1,v2,v303,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v311,v3,v4,v5] (.node [v0,v1,v2,v313,v3,v4,v5] (.node [v0,v1,v2,v1815,v3,v4,v5] (.node [v0,v1,v2,v1593,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1816,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v311,v3,v4] (.node [v0,v1,v2,v313,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1817,v3,v4,v5] (.node [v0,v1,v2,v1818,v3,v4,v5] (.node [v0,v1,v2,v1819,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1820,v3,v4,v5] (.node [v0,v1,v2,v1821,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllrl : everyKey (rowOK 5 tree_5) tree_6rrllrl = true := by decide +kernel
def tree_6rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v1822,v3,v4,v5] (.node [v0,v1,v2,v755,v3,v4,v5] (.node [v0,v1,v2,v752,v3,v4,v5] (.node [v0,v1,v2,v302,v3,v4] (.node [v0,v1,v2,v302,v133,v3,v4] .nil .nil) (.node [v0,v1,v2,v302,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v756,v3,v4,v5] (.node [v0,v1,v2,v750,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v133,v3,v4,v88] (.node [v0,v1,v2,v133,v3,v4,v90] (.node [v0,v1,v2,v133,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1823,v3,v4,v5] (.node [v0,v1,v2,v1824,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v199,v3,v4,v5] (.node [v0,v1,v2,v188,v3,v4] (.node [v0,v1,v2,v1825,v3,v4,v5] (.node [v0,v1,v2,v1826,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v188,v275,v3,v4] .nil .nil)) (.node [v0,v1,v2,v199,v3,v4] (.node [v0,v1,v2,v188,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v991,v3,v4,v5] (.node [v0,v1,v2,v292,v3,v4,v5] (.node [v0,v1,v2,v1118,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v275,v3,v4,v90] (.node [v0,v1,v2,v275,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllrr : everyKey (rowOK 5 tree_5) tree_6rrllrr = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := .node [v0,v1,v2,v1827,v3,v4,v5] tree_6rrllrl tree_6rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by
  change (_ && everyKey _ tree_6rrllrl && everyKey _ tree_6rrllrr) = true
  rw [ok_tree_6rrllrl, ok_tree_6rrllrr]
  decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v534,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v1828,v3,v4,v5] (.node [v0,v1,v2,v403,v3,v260,v5] (.node [v0,v1,v2,v403,v3,v4,v89] (.node [v0,v1,v2,v403,v3,v4,v5] (.node [v0,v1,v2,v1829,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v403,v3,v4,v90] .nil .nil)) (.node [v0,v1,v2,v403,v3,v317,v5] (.node [v0,v1,v2,v403,v3,v4,v88] .nil .nil) .nil)) (.node [v0,v1,v2,v619,v3,v4,v5] (.node [v0,v1,v2,v403,v260,v5] (.node [v0,v1,v2,v403,v4,v260,v5] .nil .nil) (.node [v0,v1,v2,v533,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v643,v3,v4,v5] (.node [v0,v1,v2,v506,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v653,v3,v4,v88] (.node [v0,v1,v2,v1245,v3,v4,v5] (.node [v0,v1,v2,v1830,v3,v4,v5] (.node [v0,v1,v2,v1831,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1246,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v653,v3,v4,v90] (.node [v0,v1,v2,v653,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1832,v3,v4,v5] (.node [v0,v1,v2,v653,v4,v88] (.node [v0,v1,v2,v653,v4,v5,v88] .nil .nil) .nil) (.node [v0,v1,v2,v339,v3,v4,v5] (.node [v0,v1,v2,v1273,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrll : everyKey (rowOK 5 tree_5) tree_6rrlrll = true := by decide +kernel
def tree_6rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1833,v4,v5] (.node [v0,v1,v2,v91,v3,v4,v5] (.node [v0,v1,v2,v185,v3,v4,v90] (.node [v0,v1,v2,v324,v3,v4,v5] (.node [v0,v1,v2,v1250,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v185,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1249,v3,v4,v5] (.node [v0,v1,v2,v1253,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v3,v4,v88] (.node [v0,v1,v2,v91,v4,v5,v96] (.node [v0,v1,v2,v91,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1834,v4,v5] (.node [v0,v1,v2,v3,v1835,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v233,v4,v5] (.node [v0,v1,v2,v3,v1565,v4,v5] (.node [v0,v1,v2,v3,v180,v4] (.node [v0,v1,v2,v3,v642,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v180,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v233,v4] (.node [v0,v1,v2,v3,v1568,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v625,v4,v5] (.node [v0,v1,v2,v3,v1836,v4,v5] (.node [v0,v1,v2,v3,v536,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v538,v4,v5] (.node [v0,v1,v2,v3,v1837,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrlr : everyKey (rowOK 5 tree_5) tree_6rrlrlr = true := by decide +kernel
def tree_6rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v1251,v3,v4,v5] tree_6rrlrll tree_6rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by
  change (_ && everyKey _ tree_6rrlrll && everyKey _ tree_6rrlrlr) = true
  rw [ok_tree_6rrlrll, ok_tree_6rrlrlr]
  decide +kernel
def tree_6rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1838,v4,v5] (.node [v0,v1,v2,v3,v139,v4,v5] (.node [v0,v1,v2,v3,v141,v4,v5] (.node [v0,v1,v2,v3,v152,v4] (.node [v0,v1,v2,v3,v1839,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v152,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v139,v4] (.node [v0,v1,v2,v3,v1840,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v624,v4,v5] (.node [v0,v1,v2,v3,v248,v5] (.node [v0,v1,v2,v3,v248,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1841,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v320,v4,v5] (.node [v0,v1,v2,v3,v1592,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v299,v4,v5] (.node [v0,v1,v2,v3,v1842,v4,v5] (.node [v0,v1,v2,v3,v1843,v4,v5] (.node [v0,v1,v2,v3,v1844,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1845,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v299,v4] (.node [v0,v1,v2,v3,v299,v174,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v158,v4,v5] (.node [v0,v1,v2,v3,v158,v4] (.node [v0,v1,v2,v3,v898,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v179,v4,v5] (.node [v0,v1,v2,v3,v860,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrrl : everyKey (rowOK 5 tree_5) tree_6rrlrrl = true := by decide +kernel
def tree_6rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v160,v4,v5] (.node [v0,v1,v2,v3,v264,v4,v5] (.node [v0,v1,v2,v3,v8,v4,v5] (.node [v0,v1,v2,v3,v174,v4,v88] (.node [v0,v1,v2,v3,v174,v4,v90] .nil .nil) (.node [v0,v1,v2,v3,v8,v160,v5] .nil .nil)) (.node [v0,v1,v2,v3,v314,v4,v5] (.node [v0,v1,v2,v3,v8,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v623,v4,v5] (.node [v0,v1,v2,v3,v807,v4,v5] (.node [v0,v1,v2,v3,v1846,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1031,v4,v5] (.node [v0,v1,v2,v3,v1032,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v553,v4,v555] (.node [v0,v1,v2,v3,v553,v4,v5] (.node [v0,v1,v2,v3,v160,v4,v88] (.node [v0,v1,v2,v3,v160,v4,v90] .nil .nil) (.node [v0,v1,v2,v3,v160,v4,v161] .nil .nil)) (.node [v0,v1,v2,v3,v553,v4,v88] (.node [v0,v1,v2,v3,v553,v4,v90] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1847,v4,v5] (.node [v0,v1,v2,v3,v553,v555] (.node [v0,v1,v2,v3,v553,v5,v555] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1848,v4,v5] (.node [v0,v1,v2,v3,v333,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrrr : everyKey (rowOK 5 tree_5) tree_6rrlrrr = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v174,v4,v5] tree_6rrlrrl tree_6rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by
  change (_ && everyKey _ tree_6rrlrrl && everyKey _ tree_6rrlrrr) = true
  rw [ok_tree_6rrlrrl, ok_tree_6rrlrrr]
  decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1849,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v275,v3,v4,v88] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v392,v5] (.node [v0,v1,v2,v3,v81,v4,v5] (.node [v0,v1,v2,v3,v1850,v4,v5] (.node [v0,v1,v2,v3,v1314,v4,v5] (.node [v0,v1,v2,v3,v326,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1314,v4,v90] .nil .nil)) (.node [v0,v1,v2,v3,v1316,v4,v88] (.node [v0,v1,v2,v3,v1316,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v118,v5] (.node [v0,v1,v2,v3,v81,v5,v96] (.node [v0,v1,v2,v3,v81,v5] .nil .nil) (.node [v0,v1,v2,v3,v118,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v4,v5] (.node [v0,v1,v2,v3,v118,v5,v224] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v599,v5] (.node [v0,v1,v2,v3,v4,v1851,v5] (.node [v0,v1,v2,v3,v4,v443,v5] (.node [v0,v1,v2,v3,v4,v1852,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1853,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v87,v5] (.node [v0,v1,v2,v3,v4,v87] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1854,v5] (.node [v0,v1,v2,v3,v4,v1855,v5] (.node [v0,v1,v2,v3,v4,v178,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1856,v5] (.node [v0,v1,v2,v3,v4,v1857,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlll : everyKey (rowOK 5 tree_5) tree_6rrrlll = true := by decide +kernel
def tree_6rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v897,v5] (.node [v0,v1,v2,v3,v4,v220,v5] (.node [v0,v1,v2,v3,v4,v146] (.node [v0,v1,v2,v3,v4,v20,v5] (.node [v0,v1,v2,v3,v4,v1858,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1859,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v778,v5] (.node [v0,v1,v2,v3,v4,v146,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v291] (.node [v0,v1,v2,v3,v4,v177,v5] (.node [v0,v1,v2,v3,v4,v1860,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1861,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v291,v5] (.node [v0,v1,v2,v3,v4,v291,v317] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1862,v5] (.node [v0,v1,v2,v3,v4,v317,v90] (.node [v0,v1,v2,v3,v4,v149,v5] (.node [v0,v1,v2,v3,v4,v283,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v317,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1863,v5] (.node [v0,v1,v2,v3,v4,v317,v88] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1864,v5] (.node [v0,v1,v2,v3,v4,v1865,v5] (.node [v0,v1,v2,v3,v4,v1866,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1867,v5] (.node [v0,v1,v2,v3,v4,v1868,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrllr : everyKey (rowOK 5 tree_5) tree_6rrrllr = true := by decide +kernel
def tree_6rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1869,v5] tree_6rrrlll tree_6rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by
  change (_ && everyKey _ tree_6rrrlll && everyKey _ tree_6rrrllr) = true
  rw [ok_tree_6rrrlll, ok_tree_6rrrllr]
  decide +kernel
def tree_6rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v265,v5] (.node [v0,v1,v2,v3,v4,v18,v5] (.node [v0,v1,v2,v3,v4,v286,v5] (.node [v0,v1,v2,v3,v4,v1870,v5] (.node [v0,v1,v2,v3,v4,v806,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v318,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v286,v88] (.node [v0,v1,v2,v3,v4,v286,v90] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1124,v5] (.node [v0,v1,v2,v3,v4,v110,v265] (.node [v0,v1,v2,v3,v4,v110] .nil .nil) (.node [v0,v1,v2,v3,v4,v110,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v92,v5] (.node [v0,v1,v2,v3,v4,v257,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v260,v5] (.node [v0,v1,v2,v3,v4,v626,v5] (.node [v0,v1,v2,v3,v4,v265,v88] (.node [v0,v1,v2,v3,v4,v265,v90] .nil .nil) (.node [v0,v1,v2,v3,v4,v1871,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v266,v5] (.node [v0,v1,v2,v3,v4,v1872,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1873,v5] (.node [v0,v1,v2,v3,v4,v260,v88] (.node [v0,v1,v2,v3,v4,v260,v90] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v307,v5] (.node [v0,v1,v2,v3,v4,v307] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlrl : everyKey (rowOK 5 tree_5) tree_6rrrlrl = true := by decide +kernel
def tree_6rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1874] (.node [v0,v1,v2,v3,v4,v5,v148] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v124,v5] (.node [v0,v1,v2,v3,v4,v124] .nil .nil) (.node [v0,v1,v2,v3,v4,v124,v224] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1875] (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1876] (.node [v0,v1,v2,v3,v4,v5,v82] (.node [v0,v1,v2,v3,v4,v5,v1877] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v155] (.node [v0,v1,v2,v3,v4,v5,v1878] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v1879] (.node [v0,v1,v2,v3,v4,v5,v112] (.node [v0,v1,v2,v3,v4,v5,v306] (.node [v0,v1,v2,v3,v4,v5,v315] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v195] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1880] (.node [v0,v1,v2,v3,v4,v5,v123] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1881] (.node [v0,v1,v2,v3,v4,v5,v154] (.node [v0,v1,v2,v3,v4,v5,v1882] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1883] (.node [v0,v1,v2,v3,v4,v5,v298] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlrr : everyKey (rowOK 5 tree_5) tree_6rrrlrr = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v307,v96] tree_6rrrlrl tree_6rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by
  change (_ && everyKey _ tree_6rrrlrl && everyKey _ tree_6rrrlrr) = true
  rw [ok_tree_6rrrlrl, ok_tree_6rrrlrr]
  decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1884,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v718] (.node [v0,v1,v2,v3,v4,v5,v156] (.node [v0,v1,v2,v3,v4,v5,v300] (.node [v0,v1,v2,v3,v4,v5,v305] (.node [v0,v1,v2,v3,v4,v5,v894] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v194] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v316] (.node [v0,v1,v2,v3,v4,v5,v290] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v125] (.node [v0,v1,v2,v3,v4,v5,v98] (.node [v0,v1,v2,v3,v4,v5,v147] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v90] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1123] (.node [v0,v1,v2,v3,v4,v5,v1885] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v555] (.node [v0,v1,v2,v3,v4,v5,v227] (.node [v0,v1,v2,v3,v4,v5,v1149] (.node [v0,v1,v2,v3,v4,v5,v1886] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v89] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v931] (.node [v0,v1,v2,v3,v4,v5,v88] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1887] (.node [v0,v1,v2,v3,v4,v5,v1315] (.node [v0,v1,v2,v3,v4,v5,v1888] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v96] (.node [v0,v1,v2,v3,v4,v5,v1317] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrll : everyKey (rowOK 5 tree_5) tree_6rrrrll = true := by decide +kernel
def tree_6rrrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v82] (.node [v0,v1,v2,v3,v4,v5,v1889] (.node [v0,v1,v2,v3,v4,v5,v1890] (.node [v0,v1,v2,v3,v4,v5,v1891] (.node [v0,v1,v2,v3,v4,v5,v1892] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1893] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1894] (.node [v0,v1,v2,v3,v4,v5,v1895] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v920] (.node [v0,v1,v2,v3,v4,v5,v1896] (.node [v0,v1,v2,v3,v4,v5,v161] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1897] .nil .nil)) (.node [v0,v1,v2,v3,v4,v148] (.node [v0,v1,v2,v3,v4,v5,v1154] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v154] (.node [v0,v1,v2,v3,v4,v195] (.node [v0,v1,v2,v3,v4,v315] (.node [v0,v1,v2,v3,v4,v155] .nil .nil) (.node [v0,v1,v2,v3,v4,v306] .nil .nil)) (.node [v0,v1,v2,v3,v4,v123] (.node [v0,v1,v2,v3,v4,v112] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v894,v88] (.node [v0,v1,v2,v3,v4,v894,v90] (.node [v0,v1,v2,v3,v4,v298] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v194] (.node [v0,v1,v2,v3,v4,v305] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrlr : everyKey (rowOK 5 tree_5) tree_6rrrrlr = true := by decide +kernel
def tree_6rrrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v224] tree_6rrrrll tree_6rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by
  change (_ && everyKey _ tree_6rrrrll && everyKey _ tree_6rrrrlr) = true
  rw [ok_tree_6rrrrll, ok_tree_6rrrrlr]
  decide +kernel
def tree_6rrrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v90,v224] (.node [v0,v1,v2,v3,v4,v90,v90] (.node [v0,v1,v2,v3,v4,v147] (.node [v0,v1,v2,v3,v4,v316] (.node [v0,v1,v2,v3,v4,v290] .nil .nil) (.node [v0,v1,v2,v3,v4,v156] .nil .nil)) (.node [v0,v1,v2,v3,v4,v90] (.node [v0,v1,v2,v3,v4,v98] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v90,v555] (.node [v0,v1,v2,v3,v4,v90,v1149] (.node [v0,v1,v2,v3,v4,v90,v718] .nil .nil) (.node [v0,v1,v2,v3,v4,v90,v88] .nil .nil)) (.node [v0,v1,v2,v3,v4,v90,v96] (.node [v0,v1,v2,v3,v4,v90,v1315] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v88] (.node [v0,v1,v2,v3,v4,v718,v88] (.node [v0,v1,v2,v3,v4,v90,v920] (.node [v0,v1,v2,v3,v4,v90,v161] .nil .nil) (.node [v0,v1,v2,v3,v4,v125] .nil .nil)) (.node [v0,v1,v2,v3,v4,v227] (.node [v0,v1,v2,v3,v4,v89] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v88,v555] (.node [v0,v1,v2,v3,v4,v88,v931] (.node [v0,v1,v2,v3,v4,v88,v88] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v88,v96] (.node [v0,v1,v2,v3,v4,v88,v1317] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrrl = true := by decide +kernel
def tree_6rrrrrr : BinaryTree (List W) := (.node [v0,v1,v3,v4,v92,v5] (.node [v0,v1,v2,v3,v177,v5] (.node [v0,v1,v2,v3,v178,v5] (.node [v0,v1,v2,v3,v4,v88,v1154] (.node [v0,v1,v2,v3,v4,v88,v161] .nil .nil) (.node [v0,v1,v2,v3,v4,v161] .nil .nil)) (.node [v0,v1,v2,v3,v220,v5] (.node [v0,v1,v2,v3,v20,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v18,v5] (.node [v0,v1,v2,v3,v317,v265,v5] (.node [v0,v1,v2,v3,v317,v286,v5] .nil .nil) .nil) (.node [v0,v1,v403,v3,v4,v92,v5] (.node [v0,v1,v2,v3,v265,v260,v5] .nil .nil) .nil))) (.node [v371,v1,v2,v3,v4,v5,v96] (.node [v59,v1,v2,v3,v174,v4,v5] (.node [v401,v59,v1,v2,v3,v4,v5] (.node [v0,v1,v3,v4,v265,v5,v224] .nil .nil) (.node [v401,v1,v2,v133,v3,v4,v5] .nil .nil)) (.node [v415,v1,v2,v3,v4,v5,v894] (.node [v397,v1,v2,v3,v4,v317,v5] .nil .nil) .nil)) (.node [v409,v1,v2,v3,v4,v149,v5] (.node [v129,v1,v2,v3,v4,v5,v224] (.node [v129,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1,v2,v3,v4,v317,v5,v96] (.node [v1,v2,v3,v4,v149,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrrr = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v88,v224] tree_6rrrrrl tree_6rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by
  change (_ && everyKey _ tree_6rrrrrl && everyKey _ tree_6rrrrrr) = true
  rw [ok_tree_6rrrrrl, ok_tree_6rrrrrr]
  decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v300] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v899] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1898,v4,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v83,v2,v403,v3,v4] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v84,v0,v1,v2,v3,v4,v778] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v70,v0,v1,v2,v3,v4,v5] (.node [v394,v0,v1,v2,v3,v4,v5] (.node [v36,v0,v1,v2,v3,v4,v5] (.node [v428,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v4] .nil .nil)) (.node [v488,v0,v1,v2,v3,v4,v5] (.node [v481,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v396,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v63,v0,v1,v2,v3,v4,v5] (.node [v489,v0,v1,v2,v3,v4,v5] (.node [v377,v0,v1,v2,v3,v4,v5] (.node [v398,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v58,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v61,v0,v1,v2,v3,v4] (.node [v378,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v61,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v69,v0,v1,v2,v3,v4,v5] (.node [v444,v0,v1,v2,v3,v4,v5] (.node [v100,v0,v1,v2,v3,v4,v5] (.node [v400,v0,v1,v2,v3,v4,v5] (.node [v79,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v399,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v94,v0,v1,v2,v3,v4,v5] (.node [v341,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v126,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v137,v0,v1,v2,v3,v4,v5] (.node [v84,v0,v1,v2,v3,v4] (.node [v395,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v84,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v402,v0,v1,v2,v3,v4,v5] (.node [v163,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v86,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v653,v3,v4,v5] (.node [v0,v831,v1,v2,v3,v4,v5] (.node [v0,v415,v1,v2,v3,v4,v5] (.node [v0,v59,v1,v2,v3,v4,v5] (.node [v0,v200,v1,v2,v3,v4,v5] (.node [v0,v401,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v397,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v6,v1,v2,v3,v4,v5] (.node [v0,v371,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v409,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v83,v2,v3,v4,v5] (.node [v0,v1,v410,v2,v3,v4,v5] (.node [v0,v1,v183,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v83,v2,v3,v4] .nil .nil)) (.node [v0,v1,v2,v275,v3,v4,v5] (.node [v0,v1,v2,v133,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v403,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v90] (.node [v0,v1,v2,v3,v4,v286,v5] (.node [v0,v1,v2,v3,v553,v4,v5] (.node [v0,v1,v2,v3,v160,v4,v5] (.node [v0,v1,v2,v3,v174,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v317,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v260,v5] (.node [v0,v1,v2,v3,v4,v265,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v894] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v96] (.node [v0,v1,v2,v3,v4,v5,v88] (.node [v0,v1,v2,v3,v4,v5,v718] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v555] .nil .nil)) (.node [v0,v1,v2,v3,v4,v90] (.node [v0,v1,v2,v3,v4,v5,v224] .nil .nil) (.node [v0,v1,v2,v3,v4,v88] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v86,v0,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [14, 9]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005619840) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123245

open PEqualNP.Outside.L_meta_123245 in
theorem PEqualNP.Outside.L_meta_123245 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 4005619840) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005619840) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4007717024 * 2 ^ 32 + 4005619840) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

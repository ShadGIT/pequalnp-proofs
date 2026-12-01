import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123259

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

def v0 : W := 0x63c71f8e38ffff2346168c28d9b6
def v1 : W := 0xbc78e7f1cf1e3f3870c5e18e162d
def v2 : W := 0xc07ff8fff01fc7c02da85bf00f43
def v3 : W := 0xff80ff01ffe3f8d680fb0155a2d8
def v4 : W := 0xffff0001fffc00edff0000fb7c00
def v5 : W := 0xfffffffe000000ffdb7fb6000000
def v6 : W := 0x4047188e301fc700040008200902
def v7 : W := 0xe3fffffe38e3f8c2093a12008090
def v8 : W := 0xff800001ffe000c4800000512000
def v9 : W := 0x63801f0038e3f802001200008090
def v10 : W := 0xfffff8ffffe000c4892812512000
def v11 : W := 0xc07ff8fe000000c0092812000000
def v12 : W := 0xffc7188fffffc7c4840008712902
def v13 : W := 0x1f01fc700248049f00f43
def v14 : W := 0xdfbff87ff7e1c01b36d36da6cf9b
def v15 : W := 0x43f818f030fdc7eef03ee0dbb4f5
def v16 : W := 0x3f80f8fe0fe3c72dd2a85b0b7343
def v17 : W := 0x1fc700248049a00f43
def v18 : W := 0xfffff8ffffffc7c4ada85bf12f43
def v19 : W := 0x7fff00001ff83b7ffb01aeded8
def v20 : W := 0x4387e7f030e23fd58fc5e1756a2d
def v21 : W := 0x3fff07fe0ffc3f16ad535aa5ad9b
def v22 : W := 0x9c381f8fc703ffceb9168cd3a5b6
def v23 : W := 0x7c071f0e3f01f8f85d6dba7e196e
def v24 : W := 0xfffff8fffffc00edff2812fb7c00
def v25 : W := 0xffffffffffe3f8d689fb1355a2d8
def v26 : W := 0xa3b8e771c8e038e36bbed7d8d6f5
def v27 : W := 0x9c47e08fc71c07f5c6ed8d7d7b6e
def v28 : W := 0x7000003f81200d3010482d8
def v29 : W := 0x1ffffc700248049fb7f43
def v30 : W := 0x1f8ffff00248049f8dff7
def v31 : W := 0x1f7e1c000248049a6cf9b
def v32 : W := 0x1ff1fff00248049fe1f6f
def v33 : W := 0x1ffffff00248049f5afdb
def v34 : W := 0x1ffffff00248049aedfbf
def v35 : W := 0xff000003f81200fb010482d8
def v36 : W := 0x3f800701f01fc73ff6d7edf00f43
def v37 : W := 0xf87e0001c01200d36d04839b
def v38 : W := 0x7f00ffffe3f8295b84b755a2d8
def v39 : W := 0x4387180fcf1e3fc7abba578e162d
def v40 : W := 0x47008e001c072146048c285926
def v41 : W := 0x9c38e07038ffffdc9d693a28d9b6
def v42 : W := 0xffffffffffe000ffdb7fb6512000
def v43 : W := 0xfffe0003ff1200d7ed0483bf
def v44 : W := 0xfff00003ff1200ffe10482fd
def v45 : W := 0xff8e0003ff1200ff8d0483fe
def v46 : W := 0xfffe0003f81200ffb70482d8
def v47 : W := 0xfffffffc0012247fb6fb7c00
def v48 : W := 0xfffe0003ff1200fb5b0483db
def v49 : W := 0x7f008e001c07297f048caa5d26
def v50 : W := 0x7f00fe001c07297604ecaa5d27
def v51 : W := 0xffff0001ffe000eddb0000512000
def v52 : W := 0xff800001fffc00c4a40000fb7c00
def v53 : W := 0x7ff8fe001fc7002da85ba00f43
def v54 : W := 0xff800001ffffc7c4a48049f12f43
def v55 : W := 0xffff00fffffc00edff04b6fb7c00
def v56 : W := 0x7ffffe0000003b5b7fb6000000
def v57 : W := 0x20400780081e3f20400480081024
def v58 : W := 0xff80ff01ffe3f81200d301048298
def v59 : W := 0xfffffffe0000003b5257a4000000
def v60 : W := 0x7fffffffe0003b5b7fb6512000
def v61 : W := 0xc07ff8fff01fc700248049a00f03
def v62 : W := 0xffff0001fffc0029760000aa5c00
def v63 : W := 0x3f80070008e0383fd257a408d0b4
def v64 : W := 0x2380070008e0382342168408d0b4
def v65 : W := 0x3f800001fffc002df60000fb7c00
def v66 : W := 0x3f800701ffe3f81680d30155a2d8
def v67 : W := 0x3f8007000fe0383b5257a40ed0bc
def v68 : W := 0xc07ffffe000000d2097fb6000000
def v69 : W := 0xc07ffffe0003f8d209fb130482d8
def v70 : W := 0x3f80f8fffffc002df62812fb7c00
def v71 : W := 0xfffff8fe000000eddb2812000000
def v72 : W := 0xfffffffe0fe000ffdb7fb60b7000
def v73 : W := 0x63c71f8e38ffff02041208208992
def v74 : W := 0x4387180e30e1c0c68d3a1a71a9d2
def v75 : W := 0xff800001ffe000edd200005b7000
def v76 : W := 0xc07ff8fe000000e95b2cb6000000
def v77 : W := 0xfffffffe000000d6897b12000000
def v78 : W := 0xffff0001fffc00c4ad0000f12c00
def v79 : W := 0x3fff07ffffe3f81689d31355a2d8
def v80 : W := 0xffff00fffffc07edff005afb7d03
def v81 : W := 0xfffffffe0fe038ffdb7fb605a098
def v82 : W := 0x9c38e071c70000d4a9e953d52649
def v83 : W := 0x3ffff8fe0fffc704ada85ba12f43
def v84 : W := 0xe3fffffe38ffffe34f3e9e28d9b6
def v85 : W := 0xe3fffffe08e038e34b3e9608d0b4
def v86 : W := 0xbc7fe7fe000000395b45b6000000
def v87 : W := 0xff870001ffe000c58f0000716800
def v88 : W := 0xbc78e7f1cf1e3f1020c141840609
def v89 : W := 0xc000f801f003c0c000a801500240
def v90 : W := 0xffc7008ffffc07e5c6048c797926
def v91 : W := 0x43f8e7f030fe3ffcf0c5e1df362d
def v92 : W := 0xfffffffe30e1c0ffdb7fb651a0d0
def v93 : W := 0xffff00f1fffc07edff04e0fb7c25
def v94 : W := 0x63c7188e38ffc721460008285902
def v95 : W := 0xff801f01ffe3f8c680120051a090
def v96 : W := 0xffc71f8fffffffe7c6168c79f9b6
def v97 : W := 0x63c7008e38fc072146048c285926
def v98 : W := 0x63c71f8e38e3f823421684008090
def v99 : W := 0xc07ff8fe301fc7c00d281a200902
def v100 : W := 0x63c71f8e08e0382342168408d0b4
def v101 : W := 0xfffffffe0f0038ffdb7fb60e102c
def v102 : W := 0xfc7ffffe000000f8596db2000000
def v103 : W := 0xbff80001cffc002df200008b7400
def v104 : W := 0xc3fff8fe000000c78b3a16000000
def v105 : W := 0xbc78e7f03f01f8385445a87e196e
def v106 : W := 0x7c071f0fcf1e3ff879edf38e162d
def v107 : W := 0xffff180ffffdc0edff281afb7d42
def v108 : W := 0xbc7818f1cf1dc72a703ee08a94f5
def v109 : W := 0xc07f07fff01c3fd22d535af48d9b
def v110 : W := 0xfffff8ffffe000eddb2cb6512000
def v111 : W := 0xff80f801ffe000c4802800512000
def v112 : W := 0xc07ff8fe301fc7c0092812000000
def v113 : W := 0xc07ff8fff00000c0092812500000
def v114 : W := 0xff801f01ffe3f8c4800000512000
def v115 : W := 0xff80008fffe007c480048c512126
def v116 : W := 0xffff00000fe3c7eddb80490b7343
def v117 : W := 0xff80ff000ffc3fd6a47b48a5ad9b
def v118 : W := 0xffff00fe0003f8eddb84b70482d8
def v119 : W := 0xfffff8ffffe000eddb28125b7000
def v120 : W := 0xfffff8ffffe000eddb2812512000
def v121 : W := 0xffffff01ffe3f8d689fb0155a2d8
def v122 : W := 0xfffff801fffc00edff2800fb7c00
def v123 : W := 0xffffe071fffc00edff2812fb7c00
def v124 : W := 0xffffffffffe3f8c6893a1251a090
def v125 : W := 0xffffe0f1fffc00edff0000fb7c00
def v126 : W := 0xffffff01fffff8fffffb01fffed8
def v127 : W := 0xfffff8fff01fc7c4ada85bf00f43
def v128 : W := 0xfffffffff01fc7fffffffff00f43
def v129 : W := 0xc07ff8fe08e038c009281208d0b4
def v130 : W := 0x63c71f8fc8e038236296c5d8d6f5
def v131 : W := 0xffffffffcf0000ffdb7fb6000000
def v132 : W := 0xffffffffc70000ffdb7fb6512000
def v133 : W := 0xfffffffff00000ffdb7fb6500000
def v134 : W := 0x63c7e08e38fc073146ed8d2c5b6e
def v135 : W := 0x9c7fe0fe000000fddb6db6000000
def v136 : W := 0x9c471f8fc71fffe7c6168c79f9b6
def v137 : W := 0xffc70001fffc00e5c60000797800
def v138 : W := 0xffb80001ffe000ccb90000d32400
def v139 : W := 0xbfb80001cfe000edfb0000db7400
def v140 : W := 0xffff008ffffc07edff048cfb7d26
def v141 : W := 0xfffffffe38e3f8ffdb7fb6008090
def v142 : W := 0xa3b8e77038ffffe34f3e9e28d9b6
def v143 : W := 0xdc7ff8fe000000dc996932000000
def v144 : W := 0xffff188fffffc7edff0008fb7d02
def v145 : W := 0xfffffffe08e038ffdb7fb608d0b4
def v146 : W := 0xffc71f8fffffff2346168c28d9b6
def v147 : W := 0xe3fffffe38ffff2346168c28d9b6
def v148 : W := 0xdfbff87e0000001b125324000000
def v149 : W := 0xdfbf0001f7e00009360000a24c00
def v150 : W := 0xdfbf0001f7e000cdbf0000f36c00
def v151 : W := 0xdfbff87e000000df9b7b36000000
def v152 : W := 0xfc7fffffcf1e3ff879edf38e162d
def v153 : W := 0xfffffffe081e3fffdb7fb6081024
def v154 : W := 0xe07ffffe081e3fe0492c92081024
def v155 : W := 0xffffffffffffff3b76d7edaedfbf
def v156 : W := 0xffff0781fffe3fedff0480fb7c24
def v157 : W := 0xfff8e7f1fffe3ffcf0c5e1df362d
def v158 : W := 0xffc00781fffe3fe4c00480593024
def v159 : W := 0xfc7fffffcf1e3f3870c5e18e162d
def v160 : W := 0xfff8e7f1fffe3f3870c5e18e162d
def v161 : W := 0xe3fffffe000000e34b3e96000000
def v162 : W := 0xfffff8ffffffc7c48d281a712902
def v163 : W := 0xfff80001fffc00ecf00000db3400
def v164 : W := 0x38ffff0004000828d9b6
def v165 : W := 0x9c38e070000000dc996932000000
def v166 : W := 0x3f8000080010482d8
def v167 : W := 0xffff00fe000000eddb04b6000000
def v168 : W := 0x3c700008049000343
def v169 : W := 0xffff00000fe000eddb00000b7000
def v170 : W := 0x1c0700240048a00d03
def v171 : W := 0xff80ff000fe038d6807b0005a098
def v172 : W := 0x301fc700040008200902
def v173 : W := 0x3001c000040008700942
def v174 : W := 0xbc78e7f00f0038385045a00e102c
def v175 : W := 0x8e0380000000008d0b4
def v176 : W := 0x63c71f8ff8ffff236696cdf8dff7
def v177 : W := 0x1c0000000208041d00641
def v178 : W := 0x63c71f8fffffff236696cdaedfbf
def v179 : W := 0x1c01e0700248049a00f03
def v180 : W := 0x1c01e0700208041800601
def v181 : W := 0xbc78e7f1ff1fff3874c5e9fe1f6f
def v182 : W := 0x1c01c0700248049f00f43
def v183 : W := 0x1cf1e3f002080418e162d
def v184 : W := 0x4387180e000000c78b3a16000000
def v185 : W := 0x1f8e0003ff0200168c0081b6
def v186 : W := 0x9c380001c70000ccb90000d32400
def v187 : W := 0x1cf1e3f00248049ae5f2f
def v188 : W := 0x4387180e30e1c0c78b3a1651a0d0
def v189 : W := 0x1cf1e3f00248049ae1f2f
def v190 : W := 0xbc78e7f1ffffff3874c5e9aedfbf
def v191 : W := 0x1f01c0000240000f00c00
def v192 : W := 0xffff0001ffffc7edff8049fb7f43
def v193 : W := 0x1f003c000008001500240
def v194 : W := 0xff80ff01ffffffd6a4fb49f5afdb
def v195 : W := 0x1f001c000248049f00f43
def v196 : W := 0x1f01fc700248049a00f03
def v197 : W := 0x3f8007000000003fd257a4000000
def v198 : W := 0xf8fe0003c70000a85b000343
def v199 : W := 0x3f8000000fe0002dd200000b7000
def v200 : W := 0xe7f000023f1000c5e104022d
def v201 : W := 0x4387000030e000c58f0000716800
def v202 : W := 0x7f0000001c00297f0000aa5c00
def v203 : W := 0xff000003ff1200fb490483db
def v204 : W := 0x9c00e001c70000d480e901552248
def v205 : W := 0x7800f0001c07287004e08a1425
def v206 : W := 0x4380180030e1c0c6803a0051a0d0
def v207 : W := 0x7f00fe001c07002d005aa00d03
def v208 : W := 0x3f8007000fe0381680530005a098
def v209 : W := 0x8038e071c00000c029a853d00641
def v210 : W := 0x3c0007000f0038385045a00e102c
def v211 : W := 0x4007180e3001c0c00d281a700942
def v212 : W := 0x3f8007000fe0383fd257a405a098
def v213 : W := 0x3f8007000f00383fd257a40e102c
def v214 : W := 0x3f8007000fe0003fd257a40b7000
def v215 : W := 0x4387180e30e1c00306120c20c992
def v216 : W := 0x9c38e071c700001830c161860609
def v217 : W := 0xe3fffffff8ffffe36fbedff8dff7
def v218 : W := 0xbc780001cf1c00287000008a1400
def v219 : W := 0xffffe7f1fffe3ffdffc5e1ff7e2d
def v220 : W := 0xffc7ff8ffffffff7c6ff8d7dfbfe
def v221 : W := 0x63c7000038fc0021460000285800
def v222 : W := 0xffff1f8fffffffefff168cfbfdb6
def v223 : W := 0xbc00e701cf02381000c101040208
def v224 : W := 0xfff8fff1fffffffef0ffe1dfb6fd
def v225 : W := 0x8078e0f1c01e0700208041800601
def v226 : W := 0xfc7fffffff1ffff87dedfbfe1f6f
def v227 : W := 0xc07f0001f01c00c02d0000f00c00
def v228 : W := 0xfffff8ffffffc7edffa85bfb7f43
def v229 : W := 0xffffffffffffffd6adfb5bf5afdb
def v230 : W := 0xc07ff8fe0003c7c009a85b000343
def v231 : W := 0xc07ff8fe3001c0c00d281a700942
def v232 : W := 0xc07ff8fe001c07c02d285aa00d03
def v233 : W := 0xc07ff8fff003c0c009a813500240
def v234 : W := 0xc07ff8ffc01e07c029a853800601
def v235 : W := 0xc07ff8ffc00000c029a853d00641
def v236 : W := 0xc07ff8fff01c00c02d2812f00c00
def v237 : W := 0xffff0001cffc00edfb00008b7400
def v238 : W := 0xff800001fffc00c4a40000f12c00
def v239 : W := 0xffff0001cfe000edfb0000db7400
def v240 : W := 0xffff0001fffdc0edff0008fb7d42
def v241 : W := 0xffff0001ffe000eddb00005b7000
def v242 : W := 0xffff0001fffc07edff0048fb7d03
def v243 : W := 0xffff0001ffffc7edff0008fb7d02
def v244 : W := 0x1f01fc700248049fa1f67
def v245 : W := 0xc07ff8ffffffc7c02da85bfb7f43
def v246 : W := 0xc07ff8ffff1fffc02da85bfe1f6f
def v247 : W := 0xc07ff8fff8ffffc02da85bf8dff7
def v248 : W := 0xc07ff8ffffffffc02da85bf5afdb
def v249 : W := 0x1f01fc700248049f85f67
def v250 : W := 0x1f0ffc700248049f0cfd3
def v251 : W := 0x1f01fff00248049f40f6f
def v252 : W := 0x1f01fc7c02da85bf00f43
def v253 : W := 0x1f01fc700248049fa5f43
def v254 : W := 0x1f01fff00248049f08ff7
def v255 : W := 0x1f01fff00248049f48fdb
def v256 : W := 0x1f71fc700248049f32f43
def v257 : W := 0x1f0ffc700248049f1afd3
def v258 : W := 0x1f0ffc700248049f16f43
def v259 : W := 0x1f71fc700248049f60f4b
def v260 : W := 0x1f71fc700248049f52f4b
def v261 : W := 0x1f8ffff00248049a8dfb7
def v262 : W := 0x1f8ffc700248049f85f43
def v263 : W := 0x1f8ffff00248049f08fd3
def v264 : W := 0x1ff1fff00248049f40f4b
def v265 : W := 0x1ff1fff00248049ae1f2f
def v266 : W := 0x1ff1fc700248049fa1f43
def v267 : W := 0x1ffe3f80000800155a2d8
def v268 : W := 0x7f00fe000000295b04b6000000
def v269 : W := 0x1ffe00000000000512000
def v270 : W := 0x1fffc0000240000fb7c00
def v271 : W := 0xfffe00000012007fb6000000
def v272 : W := 0x1ffffc700248049f12f43
def v273 : W := 0x1f81fff00248049f81f67
def v274 : W := 0x1ffffff00248049fedfff
def v275 : W := 0x1ffffff00248049fdffff
def v276 : W := 0x1ffffff00248049fbfff7
def v277 : W := 0x70000003812005300048098
def v278 : W := 0xc07f00fff01c07c02d005af00d03
def v279 : W := 0x1ffffff00248049ffffdb
def v280 : W := 0x1ffffff00248049ffbfff
def v281 : W := 0x1ffffff00248049ff7f6f
def v282 : W := 0x1ffffff00248049ffffbf
def v283 : W := 0x8e0000070000048c000126
def v284 : W := 0x1ffffff00248049ffffff
def v285 : W := 0x18000001c002003a000080d0
def v286 : W := 0xbc7800f1cf1c07287004e08a1425
def v287 : W := 0x63c7ff8e38ffff3346ff8d2cdbfe
def v288 : W := 0x1f000003f802001200008090
def v289 : W := 0x63c7fffe38ffff3346d7ed2cdbbf
def v290 : W := 0xe7000000381200fb010482d8
def v291 : W := 0xe0000000001000e901040248
def v292 : W := 0xe7000002381200d301048298
def v293 : W := 0xe7000002381000c101040208
def v294 : W := 0xbc78fff1cf1fff3a70ffe18e96fd
def v295 : W := 0xe7f000023f1200d7e10482bd
def v296 : W := 0x4387180e30e1c0c58f281a716942
def v297 : W := 0xbc78ffffcf1fff3a70d7ed8e97bf
def v298 : W := 0xf8000003c00000a801000240
def v299 : W := 0xc07ffffff01fffd22dfb5bf48fdb
def v300 : W := 0xf8000001c01200fb010482d8
def v301 : W := 0xe7f000023f1200d7e50482bd
def v302 : W := 0xf8fe00000000002812000000
def v303 : W := 0xff0000000012007b00000000
def v304 : W := 0xfffffffe0003f8ffdbffb70482d8
def v305 : W := 0xf8fff01fc70024a85bf00f43
def v306 : W := 0xff000003f81200d301048298
def v307 : W := 0x7f00fe001c00297f04b6aa5c00
def v308 : W := 0x7f00f0001c07297f04e0aa5c25
def v309 : W := 0x7f00fe001c07297f005aaa5d03
def v310 : W := 0xbc78e7f0000000385045a0000000
def v311 : W := 0xffffffffcf1e3ffffbfff78e162d
def v312 : W := 0x63c71f8e00000023421684000000
def v313 : W := 0xfffffffe38ffffffdf7fbe28d9b6
def v314 : W := 0xc07ffffe000000d2097b12000000
def v315 : W := 0xff80f801ffe3c0c480a801512240
def v316 : W := 0xff800701ffe038d680530055a098
def v317 : W := 0xff800001ffe3f8c480800155a2d8
def v318 : W := 0xff801801ffe1c0c6803a0051a0d0
def v319 : W := 0xff80e701ffe238d480c101552208
def v320 : W := 0xff80e001ffe000d480e901552248
def v321 : W := 0xff80ff01ffe000d6807b00512000
def v322 : W := 0xff80ff00000000d6807b00000000
def v323 : W := 0xffffffffffe3f8ffdbffb755a2d8
def v324 : W := 0xffffe7fe000000fddb45b6000000
def v325 : W := 0xffffe0fe000000fddb6db6000000
def v326 : W := 0xfffffffe0003f8ffdb7fb6008090
def v327 : W := 0xfffff8fe000000eddb2cb6000000
def v328 : W := 0xfffffffe0001c0ffdb7fb60080d0
def v329 : W := 0xfffffffe000038ffdb7fb6048098
def v330 : W := 0xff80fff1ffe3ffd680ffe155a2fd
def v331 : W := 0xff80ff8fffe3ffd680ff8d55a3fe
def v332 : W := 0xff80ffffffe3ffd680fb5b55a3db
def v333 : W := 0xff80ffffffe3f8d680ffb755a2d8
def v334 : W := 0xff000003f81200ffa10482fc
def v335 : W := 0xff000003f81200ff850482fc
def v336 : W := 0xff8e0003f81200ff850482d8
def v337 : W := 0xff0e0003f81200fb170482d8
def v338 : W := 0xff000003ff1200fb090483fe
def v339 : W := 0xff000003f8d680fb0155a2d8
def v340 : W := 0xff000003ff1200fb410482fd
def v341 : W := 0xff0e0003f81200fb0d0483da
def v342 : W := 0xff01ffe3f81200fb0155a2d8
def v343 : W := 0xff700003f81200fb530482d9
def v344 : W := 0xff700003f81200fb330482d8
def v345 : W := 0xff0e0003f81200fb1b0483da
def v346 : W := 0xff800003ff1200ff810482fc
def v347 : W := 0xff700003f81200fb610482d9
def v348 : W := 0xfff00003ff1200d7e10482bd
def v349 : W := 0xff8e0003ff1200fb090483da
def v350 : W := 0xff8e0003ff1200d78d0483be
def v351 : W := 0xfff00003f81200ffa10482d8
def v352 : W := 0xfff00003ff1200fb410482d9
def v353 : W := 0xfffe0003f81200fb130482d8
def v354 : W := 0xff000003f81200ffa50482d8
def v355 : W := 0xffff0000000000eddb0000000000
def v356 : W := 0xfffe0003ff1200fff70482fd
def v357 : W := 0xfffe0003ff1200ffbf0483fe
def v358 : W := 0xfffe0003ff1200ffed0483ff
def v359 : W := 0xfffe0003ff1200ffdf0483ff
def v360 : W := 0xfffe0003ff1200ffff0483db
def v361 : W := 0xfffe0003ff1200ffff0483bf
def v362 : W := 0xfffe0003ff1200fffb0483ff
def v363 : W := 0xfffe0003ff1200ffff0483ff
def v364 : W := 0x400081f01fc700248049f00f43
def v365 : W := 0xfffffffffffc00ffff7fb6fb7c00
def v366 : W := 0x47ff8e001fff3346ff8d2cdbfe
def v367 : W := 0x63ff1f8e38ffff2b7f168caaddb6
def v368 : W := 0x63ff1ffe38ffff2b7616ecaaddb7
def v369 : W := 0x471f8e001fff2346168c28d9b6
def v370 : W := 0x9c000001c70000c4800000512000
def v371 : W := 0x78e7f0001e3f3870c5e18e162d
def v372 : W := 0x4380000030e000c4800000512000
def v373 : W := 0xbc7fe7ffcf1e3f3976c5edae5f2f
def v374 : W := 0x43801801ffe3f8c680ba0155a2d8
def v375 : W := 0x7f008e001c072976048caa5d26
def v376 : W := 0x7f00fe00000000090012000000
def v377 : W := 0x63801f01ffe3f80200920155a2d8
def v378 : W := 0xffff00fffffc07edff04ecfb7d27
def v379 : W := 0x7f00fe001c07287d04faaa1d27
def v380 : W := 0x7f00fe001c07216f04dea85d27
def v381 : W := 0x7f00fe001c07295f04be285926
def v382 : W := 0xff800001ffe000c4890000512000
def v383 : W := 0x7f00fe001c07297f04faaa5d27
def v384 : W := 0x7f00fe001c07297f04deaa5d27
def v385 : W := 0x7f00fe001c07297f04beaa5d26
def v386 : W := 0x7f00fe001c07297f04ecaa5d27
def v387 : W := 0x7f00fff01fc7002d805bf00f43
def v388 : W := 0x7f00fe001c07297f04feaa5d27
def v389 : W := 0x7fe0fe000000395b6db6000000
def v390 : W := 0x78fff0001fff3a70ffe18e96fd
def v391 : W := 0x7ff8fe00000000092812000000
def v392 : W := 0x7fe7fe000000395b45b6000000
def v393 : W := 0x7ff8fe000000295b2cb6000000
def v394 : W := 0x3f8000000fe00004800000012000
def v395 : W := 0x7ff8fff01fc7002da85bf00f43
def v396 : W := 0x7ffffe00000012097fb6000000
def v397 : W := 0x2000ff000803f81200fb010482d8
def v398 : W := 0x7ffffe001fff122dfb5ba48fdb
def v399 : W := 0x7ffffe0003f83b5bffb70482d8
def v400 : W := 0x7ffffe001fff3b76d7edaedfbf
def v401 : W := 0x20400781f81fff206484c9f81f67
def v402 : W := 0x20400781cf1e3f206084c18e162d
def v403 : W := 0x2040078038ffff2044048828d9b6
def v404 : W := 0x2040ff80081fff3240ff810c92fc
def v405 : W := 0x2040e7f0081e3f3040c5e10c122d
def v406 : W := 0x20401f8e081fff2240168c0891b6
def v407 : W := 0x7fc71f8e3fffff3b5657ac2ed9be
def v408 : W := 0x7fc71f8e38ffff3fd657ac28d9b6
def v409 : W := 0x2380070038ffff2346168c28d9b6
def v410 : W := 0x8038e070000000c0092812000000
def v411 : W := 0x23800701f8ffff236696cdf8dff7
def v412 : W := 0x3c000701ff1fff3874c5e9fe1f6f
def v413 : W := 0x3c000701cf1e3f3870c5e18e162d
def v414 : W := 0x4007180e000000c0092812000000
def v415 : W := 0xbff8e7f1cffe3f3b72d7e58ed6bd
def v416 : W := 0x4007f8fe3003c7c00da85b700b43
def v417 : W := 0x4047f8fe301fc70004a85b200b43
def v418 : W := 0x3f800001ffe00004800000512000
def v419 : W := 0x3f800001cffc002df200008b7400
def v420 : W := 0x3f800001cfe0002df20000db7400
def v421 : W := 0x3f800001fffc0004a40000fb7c00
def v422 : W := 0x3f800001ffe0002dd200005b7000
def v423 : W := 0x3f800001ffffc72df68049fb7f43
def v424 : W := 0x3f8007000fe03837c257840df0bc
def v425 : W := 0x3f8007000fe0382fd216840bf0b4
def v426 : W := 0xc07ff8fe000000c4892812000000
def v427 : W := 0x3f8007000fe0383fd257a40df0bc
def v428 : W := 0xfffffffe0fe038ffdb7fb60ed0bc
def v429 : W := 0x3f8007000fe0383fd257a40bf0b4
def v430 : W := 0x3f8007000fe0383ed057a00fb0bc
def v431 : W := 0x3f8007000fe0383fd257a40ff0bc
def v432 : W := 0x3f8007000fe0383fd257a40fb0bc
def v433 : W := 0x3f8007000fe0383fd257a40ed0bc
def v434 : W := 0x3f80070008e0383b5257a408d0b4
def v435 : W := 0x3f800701ffffff3b76d7edaedfbf
def v436 : W := 0x3f800701ffffff16a4d349f5afdb
def v437 : W := 0x3f80ff01ffe3f81680fb0155a2d8
def v438 : W := 0x3f80ff000fe3f81680fb0105a2d8
def v439 : W := 0x3fff0001fffc002dff0000fb7c00
def v440 : W := 0x4007180ff01fc7c02da85bf00f43
def v441 : W := 0x40001801f01fc700248049f00f43
def v442 : W := 0x3ffffffe0000003fdb7fb6000000
def v443 : W := 0x4000ff003003f8d200fb015482d8
def v444 : W := 0x4000ff003003f81200fb010482d8
def v445 : W := 0x40001801f01fc7c024a849f00f43
def v446 : W := 0xc3fff8fff0ffc7c6adba5bf1afd3
def v447 : W := 0x4047188e00000000000000000000
def v448 : W := 0x4007ff0e3003f8d20dfb1b748bda
def v449 : W := 0x4047188ff01fc700248049f00f43
def v450 : W := 0xe3fffffff8ffff236696cda8dfb7
def v451 : W := 0xe3fffffff8ffffc22dba5bf08fd3
def v452 : W := 0x4047188e301fc7c00d281a700942
def v453 : W := 0x407ff8fe301fc7002da85ba00f43
def v454 : W := 0x407f18fe301dc7c02d285af00d43
def v455 : W := 0x40471f8e301fff0204168c2089b6
def v456 : W := 0x4047ff8e301fff1204fb09248bda
def v457 : W := 0x407f18fe301fc7002d005aa00d03
def v458 : W := 0x407ff8fe301fc7c02da85bf00f43
def v459 : W := 0x43801801f0ffc7c6a4ba49f1afd3
def v460 : W := 0xff87ff0fffe3f8d68dfb1b75abda
def v461 : W := 0x4387180e30e1c0c78f3a1e71e9d2
def v462 : W := 0x4387180e30e1c0c78f3a1a71e9d2
def v463 : W := 0x4387180e30e1c0c78f3a1e71e992
def v464 : W := 0x4387180e30e1c0c78f3a1e71a9d2
def v465 : W := 0x4380ff0030e3f8d680fb0155a2d8
def v466 : W := 0x43c71f8e30ffff2346168c28d9b6
def v467 : W := 0x43c71f8e30ffff0306168c20c9b6
def v468 : W := 0x43fffffe000000ffdb7fb6000000
def v469 : W := 0x6380000038e00000000000000000
def v470 : W := 0x63801f01f8ffff02249249f08fd3
def v471 : W := 0xffc7ff8fffffff3346d78d2cdbbe
def v472 : W := 0xffc7ff8fffffffd684fb0975abda
def v473 : W := 0x63801f0038ffff0204120828d9b6
def v474 : W := 0x63801f0038e3f8c6803a0051a0d0
def v475 : W := 0x63871f0e38ffff0306120c28d9b6
def v476 : W := 0x6380ff0038e3f81200fb010482d8
def v477 : W := 0x63871f0e38ffff2346168c28d9b6
def v478 : W := 0xffff1f8fffffff2b76168caaddb6
def v479 : W := 0x43871f8e38ffff0306168c28d9b6
def v480 : W := 0x63c71f8e081e3f23421684081024
def v481 : W := 0x63c7078038fe3f21460480285824
def v482 : W := 0x63c71f0038fff82346120028d890
def v483 : W := 0xfffffffe38ffff3b5657ac28d9b6
def v484 : W := 0x63c71f8e301fc72346168c200902
def v485 : W := 0x63c71f8e38ffff0204120828d9b6
def v486 : W := 0x63c71f8fcf1e3f236296c58e162d
def v487 : W := 0x63c71f8e38ffff234216840890b4
def v488 : W := 0x63c71f8e38ffff21460488285926
def v489 : W := 0x63c71f8e38ffff0306120c20c992
def v490 : W := 0x63c71f8e38ffff224416882899b6
def v491 : W := 0x63c71f8e38ffff2346168c208992
def v492 : W := 0x63c71f8e38ffff2346120828d992
def v493 : W := 0x63fffffe0000003b5b7fb6000000
def v494 : W := 0x63c7e7f038fe3f3146c5e12c5a2d
def v495 : W := 0x7f801f01ffe3f8d680fb0155a2d8
def v496 : W := 0x7f801f003fe3f81680530005a098
def v497 : W := 0x7f801f003fe1f8d6807b0055a0d8
def v498 : W := 0x7f801f01ffe3f81680d30155a2d8
def v499 : W := 0x7f870001fffc00edff0000fb7c00
def v500 : W := 0x7fc70001fffc002df60000fb7c00
def v501 : W := 0x63c71f8e38ffff0204168c2089b6
def v502 : W := 0x807fe0fe000000295b04b6000000
def v503 : W := 0xfc7fffffff1fffd02de95bf40f4b
def v504 : W := 0x8078e0f000000000000000000000
def v505 : W := 0x8038e071f01fc7c02da85bf00f43
def v506 : W := 0xfc7fffffff1fff3874c5e9ae1f2f
def v507 : W := 0x8078e0f1f01fc700248049f00f43
def v508 : W := 0x807fe0fe00000000090012000000
def v509 : W := 0x8078f8ffc01fc70020a85b800743
def v510 : W := 0x807ff8ffc01fc7002da85ba00f43
def v511 : W := 0x807fe0fe000000e95b2cb6000000
def v512 : W := 0x807fe0fe000000c0092812000000
def v513 : W := 0x807ff8ffc01fc7c02da85bf00f43
def v514 : W := 0x9c00ff01c703f8d680fb0155a2d8
def v515 : W := 0x9c7fe0fe000000dc996932000000
def v516 : W := 0x9c78e7f1c71e3f3870c5e18e162d
def v517 : W := 0x9c3fe07e000000dd9b6936000000
def v518 : W := 0x9c78e7f1c71e3f1830c5e186062d
def v519 : W := 0x9c7fe0fe000000395b45b6000000
def v520 : W := 0x9c7ffffe000000ffdb7fb6000000
def v521 : W := 0x9fb80001c7e000cdbb0000d36400
def v522 : W := 0xfff8fff1ffffffd6a0fb41d5a6d9
def v523 : W := 0xbc000001cf000000000000000000
def v524 : W := 0xfff8fff1ffffff3a70d7e18e96bd
def v525 : W := 0xbc00ff01cf03f81200fb010482d8
def v526 : W := 0xbc00e701ffe3f81000c10155a2d8
def v527 : W := 0xbc38e771cf1e3f3870c5e18e162d
def v528 : W := 0xbc38e771cf1e3f1830c1618e162d
def v529 : W := 0x9c38e7f1cf1e3f1830c5e18e162d
def v530 : W := 0xbff8e7f1cffe3f3df2c5e18f762d
def v531 : W := 0xffffe7f1fffe3f3976c5e1ae5e2d
def v532 : W := 0xbc781f8fcf1fff2a70168c8a95b6
def v533 : W := 0xbc780781cf1e3f287004808a1424
def v534 : W := 0xbc7fe7ffcf1e3f397bc5f78e162d
def v535 : W := 0xffffffffcf1e3f3b72d7e58e162d
def v536 : W := 0xbc78e7f0081e3f385045a0081024
def v537 : W := 0xbc78e7f1cf1c3f3870c5e18e162d
def v538 : W := 0xbc78e7f038ffff385445a828d9b6
def v539 : W := 0xbc7fe7fe000000fddb6db6000000
def v540 : W := 0xbc78e7f1cf1e3f3870c1418e1609
def v541 : W := 0xbc78e7f1cf1e3f3060c5c18c162d
def v542 : W := 0xbc78e7f1cf1e3f1830c161860609
def v543 : W := 0xbc78e7f1cf1e3f1020c5e184062d
def v544 : W := 0xbc78e7f1cf1e3f287084c18a1625
def v545 : W := 0xbc78e7f1cf1e3f387045a08a1424
def v546 : W := 0xbc78e7f1cf1e3f3850c5a10c122c
def v547 : W := 0xbc7fe7fe000000395245a4000000
def v548 : W := 0xbc7fe7fe000000385945b2000000
def v549 : W := 0xbc78e7f1cf1e3f3870c5e1840609
def v550 : W := 0xbf80e701ffe3f81680d30155a2d8
def v551 : W := 0xbf800001cfe0002dd200000b7000
def v552 : W := 0xbc7ffffe0000003b5b7fb6000000
def v553 : W := 0xbf800001cfe00004800000012000
def v554 : W := 0xbf800001cfe000edd200005b7000
def v555 : W := 0xbf800001cfe000c4800000512000
def v556 : W := 0xbf80e701ffe3f8d680fb0155a2d8
def v557 : W := 0xbfb80001cfe000ccb90000d32400
def v558 : W := 0xbfb80001cfe0002df200008b7400
def v559 : W := 0xbc78e7f1cf1e3f1020c1418e162d
def v560 : W := 0xbfffe7fe0000003fdb57b6000000
def v561 : W := 0xbff80001cffc00297200008a5400
def v562 : W := 0xbfb80001fffc00edff0000fb7c00
def v563 : W := 0xbff80001cffc002cf000008b3400
def v564 : W := 0xbff80001fffc002df60000fb7c00
def v565 : W := 0xbff80001cffc00edfb0000db7400
def v566 : W := 0xbfff0001cffc00edff0000fb7c00
def v567 : W := 0xbfff0001cffc002dff0000ab7c00
def v568 : W := 0xc0000001f01fc7c0248049f00f43
def v569 : W := 0xc0000001f00000c0000000500000
def v570 : W := 0xbfffe7fe000000ffdb7fb6000000
def v571 : W := 0xc000f800000000c0002800000000
def v572 : W := 0xc000ff000003f8d200fb010482d8
def v573 : W := 0xc000f801f01fc7c024a849f00f43
def v574 : W := 0xc07f188ff01fc7c02d0008f00d02
def v575 : W := 0xc078f8f1f01fc7c020a841d00641
def v576 : W := 0xc03ff87e000000c0092812000000
def v577 : W := 0xc000ff01f003f8d200fb015482d8
def v578 : W := 0xc047f88ff01fc7c004a809700b42
def v579 : W := 0xc07f0000000000c0090000000000
def v580 : W := 0xc07f0001f01fc7c02d8049f00f43
def v581 : W := 0xc07f180ff01dc0c02d281af00d42
def v582 : W := 0xc07ff8fe00000000000000000000
def v583 : W := 0xff800701ffe3f8d680d30155a2d8
def v584 : W := 0xffff0001ffe000c4890000512000
def v585 : W := 0xffff180ffffc00edff2812fb7c00
def v586 : W := 0xffff00fffffc00edff0012fb7c00
def v587 : W := 0xffff188ffffc00edff0000fb7c00
def v588 : W := 0xc07ffffff01fc7d22dfffff00f43
def v589 : W := 0xfff8fff1ffe3f8d680fb0155a2d8
def v590 : W := 0xff87ff0fffe3f8d689fb1355a2d8
def v591 : W := 0xff80ffffffe3f8d680fb1355a2d8
def v592 : W := 0xffc7ff8fffe3f8d680fb0155a2d8
def v593 : W := 0xffb8ff71ffe3f8d689fb1355a2d8
def v594 : W := 0xc07ff8fff01fc7e97facfff00f43
def v595 : W := 0xdc7ff8fff71fc7ccbda85bf32f43
def v596 : W := 0xc3fff8fff0ffc7c5afa85bf16f43
def v597 : W := 0xc3fff8fff01fc7c7afba5ff00f43
def v598 : W := 0xdc7ff8fff01fc7dcbde97bf00f43
def v599 : W := 0xdc7ff8fff71fc7d83de97bf60f4b
def v600 : W := 0xdc7ff8fff71fc7d4ade95bf52f4b
def v601 : W := 0xfc7ffffff01fc7f87dedfbf00f43
def v602 : W := 0xe3fffffff01fc7e36fbedff00f43
def v603 : W := 0xc07ff8fe000000c8192832000000
def v604 : W := 0xfffffffff01fc7d6adfb5bf00f43
def v605 : W := 0xfffffffe301fc7ffdf7fbe200902
def v606 : W := 0xc07ff8fe000000c10b2816000000
def v607 : W := 0xc07ff8fe000000c0092cb6000000
def v608 : W := 0xc07ff8fe000000c0092812500040
def v609 : W := 0xc07ff8fe000000c2093a16000000
def v610 : W := 0xfffff8fffffc00edff2cb6fb7c00
def v611 : W := 0xc07ff8fe000000e95b2812000000
def v612 : W := 0xc07ff8fe000000e14b2c96000000
def v613 : W := 0xc07ff8fe000000d0096932000000
def v614 : W := 0xc07ff8fe000000e8592cb2000000
def v615 : W := 0xc07ff8fe001fc7c02da85ba00f43
def v616 : W := 0xc07ff8fe001e07c0092812000000
def v617 : W := 0xc07ff8fe3001c0c0092812500040
def v618 : W := 0xfffff8ffffffc7edff281afb7d02
def v619 : W := 0xc07ff8fe301fc700040008200902
def v620 : W := 0xc07ff8fe301dc7c02d285af00d43
def v621 : W := 0xc07ff8fe301fc7c02d285aa00d03
def v622 : W := 0xc07ff8fe301fc7c00da85b200b43
def v623 : W := 0xc07ff8fe301fc7c00d281a700942
def v624 : W := 0xc07ff8ffc01fc7c029a85b800743
def v625 : W := 0xc07ff8fff01dc7c02da85bf00f43
def v626 : W := 0xc07ff8fff01fc70024a85ba00f43
def v627 : W := 0xc07ff8fff01fc700248049f00f43
def v628 : W := 0xc07ff8fff01fc7c00da81b700b42
def v629 : W := 0xc07ff8fff01fc7002d805ba00f03
def v630 : W := 0xc07ff8fe3003c0c0092812000000
def v631 : W := 0xfffff8fff01fc7edffa85bf00f43
def v632 : W := 0xc07ff8fff01fc7c02da85ba00f03
def v633 : W := 0xc07ff8fff01fc7c02d281af00d02
def v634 : W := 0xc07ff8fff01fc7c029a853d00641
def v635 : W := 0xc07ff8fff01fc7c02d8049f00f03
def v636 : W := 0xc07ffffe000000d0096db2000000
def v637 : W := 0xc07ffffe000000c2093e96000000
def v638 : W := 0xc07ffffe000000fb5b7fb6000000
def v639 : W := 0xc3fff8fe000000efdb3eb6000000
def v640 : W := 0xc3fff8fe000000c6893a12000000
def v641 : W := 0xc3fff8fe000000c30b3a16000000
def v642 : W := 0xc3bff87e000000c78b3a16000000
def v643 : W := 0xc3fff8fe000000c58b2812000000
def v644 : W := 0xdc3ff87e000000dc996932000000
def v645 : W := 0xc3fffffe000000d78b7fb6000000
def v646 : W := 0xc3fff8fe30e1c0c6893a1251a0d0
def v647 : W := 0xdc7ff8fe000000d4896912000000
def v648 : W := 0xdc7ff8fe000000cc992812000000
def v649 : W := 0xdfb80001f7e000ccb90000d32400
def v650 : W := 0xdc7ffffe000000de997fb6000000
def v651 : W := 0xdc7ff8fe000000fddb6db6000000
def v652 : W := 0xdf870001f7e000c58f0000716800
def v653 : W := 0xdf800001f7e000c4800000512000
def v654 : W := 0xdfbf0001fffc00cdbf0000fb7c00
def v655 : W := 0xe07ffffe000000e0492c92000000
def v656 : W := 0xdfff0001f7fc00edff0000fb7c00
def v657 : W := 0xdfbffffe000000df9b7fb6000000
def v658 : W := 0xdfff0001f7fc00cdbf0000f36c00
def v659 : W := 0xdffff8fe000000ffdb7fb6000000
def v660 : W := 0xdffff8fe000000df9b7b36000000
def v661 : W := 0xe3fff8fe000000e14b2812000000
def v662 : W := 0xe380ff01f8e3f8c200ba015082d0
def v663 : W := 0xe3fffffe000000c2093a12000000
def v664 : W := 0xe3fffffe00000023421684000000
def v665 : W := 0xdc7ff8fe000000d8196932000000
def v666 : W := 0xe3fffffe000000f34b7fb6000000
def v667 : W := 0xe3fffffe000000e7cb3e96000000
def v668 : W := 0xe3fffffe000000eb5b3eb6000000
def v669 : W := 0xfc7ffffe000000385045a0000000
def v670 : W := 0xfc7ff8fe000000e8592812000000
def v671 : W := 0xfc00ff01ff03f8d000e901540248
def v672 : W := 0xfc7ffffe000000d0096912000000
def v673 : W := 0xff800001ffe00000000000000000
def v674 : W := 0xfc7ffffe0f0038f8596db20e102c
def v675 : W := 0xfc7ffffe000000fa597fb6000000
def v676 : W := 0xfc7ffffe000000f95b6db6000000
def v677 : W := 0xfc7ffffe000000fcd96db2000000
def v678 : W := 0xff800000000000c4800000000000
def v679 : W := 0xff80ff0038e3f8d6807b00008090
def v680 : W := 0xff80ff000003f8d680fb010482d8
def v681 : W := 0xfffffffe30e000ffdb7fb6512000
def v682 : W := 0xfffff8fe000000c4892812000000
def v683 : W := 0xfffffffe0fe000ffdb7fb6012000
def v684 : W := 0xfffffffe38e000ffdb7fb6000000
def v685 : W := 0xff80ff01fffff8d6a4fb01fffed8
def v686 : W := 0xff80ff01ffe3f8ffd2fb015ff2d8
def v687 : W := 0xff87ff0fffe3f8d78bfb1755a2d8
def v688 : W := 0xff87ff01ffe3f8d78ffb0175ead8
def v689 : W := 0xc07ff8fff01fc7c024a849f00f43
def v690 : W := 0xff800001fffc00edf60000fb7c00
def v691 : W := 0xffb8ff71ffe3f8de99fb3355a2d8
def v692 : W := 0xffb8ff71ffe3f8d6a9fb53d5a6d9
def v693 : W := 0xffb8ff71ffe3f8deb0fb61d7a6d9
def v694 : W := 0xfff8ff01fffff8fef0fb01dfb6d8
def v695 : W := 0xffc7ff01fffff8f7c6fb017dfad8
def v696 : W := 0xffffff01ffe3f8ffdbfb0155a2d8
def v697 : W := 0xffff1f01fffff8efff1200fbfc90
def v698 : W := 0xffffff01fffff8d6adfb01f5aed8
def v699 : W := 0xff800001ffe000c5820000516000
def v700 : W := 0xff800001ffe000c4840000716800
def v701 : W := 0xff800001ffe000c48000005b7000
def v702 : W := 0xff800001ffe000c4802800512040
def v703 : W := 0xff800001ffe000c4a00000d32400
def v704 : W := 0xff800001ffe000ecd000005b3000
def v705 : W := 0xff800001ffe000e5c20000597000
def v706 : W := 0xff800001ffe000cc900000532000
def v707 : W := 0xff800001ffe000edd20000512000
def v708 : W := 0xff801f01ffe3f802001200008090
def v709 : W := 0xff800001fffc00c4a00000db3400
def v710 : W := 0xff800001fffc00c4840000797800
def v711 : W := 0xff801801ffe1c0c4802800512040
def v712 : W := 0xff800701ffe238c4800000512000
def v713 : W := 0xff801f01ffe1f8d6807b0055a0d8
def v714 : W := 0xff801801ffe3c0c4800000512000
def v715 : W := 0xff801f01ffe3f8d680530055a098
def v716 : W := 0xffffffffffe3f8ffdb7fb651a090
def v717 : W := 0xff801f01ffe3f8c680920155a2d8
def v718 : W := 0xff801f01ffe3f8c6803a0051a0d0
def v719 : W := 0xff80e701ffe3f8d480c10155a2d8
def v720 : W := 0xffffffffffe000ffdb7fb65b7000
def v721 : W := 0xff80ff01ffe3f8d480e901552248
def v722 : W := 0xff80ff01ffe1f8d680fb0155a2d8
def v723 : W := 0xff80ff0030e1c0d6807b0051a0d0
def v724 : W := 0xff80ff01ffe3f81680d30105a298
def v725 : W := 0xff80ff01ffe3f81200fb010482d8
def v726 : W := 0xff80ff01ffe3f81200d30155a2d8
def v727 : W := 0xff80ff01ffe3f8d200fb015482d8
def v728 : W := 0xff80ff01ffe3f8c680ba0151a2d0
def v729 : W := 0xff870001ffe000c48d0000712800
def v730 : W := 0xff80ff01ffe3f8d680d30155a298
def v731 : W := 0xff80ff01ffe3f8d6807b0051a090
def v732 : W := 0xff80ff01ffe3f8d680fb01048298
def v733 : W := 0xff870001ffe000c58b0000512000
def v734 : W := 0xff870001ffe000c5860000716800
def v735 : W := 0xff87180fffe1c0c48d281a712942
def v736 : W := 0xff870001fffc00c5af0000fb7c00
def v737 : W := 0xff870001ffe000eddf00007b7800
def v738 : W := 0xffb80001ffe000cc990000512000
def v739 : W := 0xffb80001ffe000c4a90000d12400
def v740 : W := 0xffbfff7e000000ffdb7fb6000000
def v741 : W := 0xffbf0001ffe000cdbf0000f36c00
def v742 : W := 0xffb80001ffe000edfb0000db7400
def v743 : W := 0xffb80001fffc00ccbd0000fb7c00
def v744 : W := 0xffbfff7e000000df9b7b36000000
def v745 : W := 0xffbf0001ffe000edff0000fb7c00
def v746 : W := 0xffc70001ffe000e5c20000512000
def v747 : W := 0xffc00001fffc00e4c00000593000
def v748 : W := 0xffc70001fffc00c4840000712800
def v749 : W := 0xffc70001fffc0021460000285800
def v750 : W := 0xfff80001fffc00287000008a1400
def v751 : W := 0xffc70001fffc00e5e60000fb7c00
def v752 : W := 0xffc70001fffc00e5cf0000797800
def v753 : W := 0xffc70001fffc00edd600007b7800
def v754 : W := 0xfff80001ffe000ecd00000512000
def v755 : W := 0xfff80001fffc00ecf40000fb7c00
def v756 : W := 0xfff80001fffc00c4a00000d12400
def v757 : W := 0xfff80001fffc00edf20000db7400
def v758 : W := 0xfff80001fffc00ecf90000db3400
def v759 : W := 0xffb80001ffe000ccb00000d32400
def v760 : W := 0xffff0001ffe000eddf0000716800
def v761 : W := 0xffff0001f7e000edff0000f36c00
def v762 : W := 0xffff0001fffc0029760000fb7c00
def v763 : W := 0xffff0001ffe000edfb0000d32400
def v764 : W := 0xffff0001fffc002df60000ab7c00
def v765 : W := 0xffff0001fffc00297f0000aa5c00
def v766 : W := 0xffff0001fffc00c5af0000f16c00
def v767 : W := 0xffff0001fffc00c4ad0000fb7c00
def v768 : W := 0xffff0001fffc00e5ef0000f97c00
def v769 : W := 0xffff0001fffc00ccbd0000f32c00
def v770 : W := 0xfffff8fe000000efdb3a16000000
def v771 : W := 0xffff0001fffc00edfb0000db3400
def v772 : W := 0xffff0001fffc00eddf0000797800
def v773 : W := 0xffff0001fffc00ecfd0000fb3c00
def v774 : W := 0xffff0001fffc00edf60000fb7c00
def v775 : W := 0xffff0001fffc00edff0000f12c00
def v776 : W := 0xffff0001fffc00edff0000aa5c00
def v777 : W := 0xfffff87e000000ffdb7b36000000
def v778 : W := 0xfffffffe0000003fd257a4000000
def v779 : W := 0xfffff8fe0fe000eddb28120b7000
def v780 : W := 0xfffff8fe000000fddb6932000000
def v781 : W := 0xfffffffe0000003b5b57b6000000
def v782 : W := 0xfffffffe0000003b527fb6000000
def v783 : W := 0xfffffffe000000d78b7b16000000
def v784 : W := 0xfffffffe000000d6897fb6000000
def v785 : W := 0xfffffffe000000efdb3e96000000
def v786 : W := 0xfffffffe000000de997b32000000
def v787 : W := 0xffff0001fffc00e97f0000fa5c00
def v788 : W := 0xfffffffe000000ffdb7fb6512040
def v789 : W := 0xfffffffe000000ffd27fa4000000
def v790 : W := 0xfffffffe000000fddb6db2000000
def v791 : W := 0xfffffffe000000fb5b7fb6000000
def v792 : W := 0xfffffffe000000fed97fb2000000
def v793 : W := 0xfffffffe000000ffdb7b12000000
def v794 : W := 0xfffffffe000000ffdb57a4000000
def v795 : W := 0xfffffffe000000ffdb7fb60a5000
def v796 : W := 0xfffffffe000000ffdb7fb60a1024
def v797 : W := 0xfffffffe000000ffdb7fb6085024
def v798 : W := 0xfffffffe000000ffdb7fb6512000
def v799 : W := 0xfffffffe000000ffdb7fb6500040
def v800 : W := 0xfffffffe001c07ffdb7fb6081024
def v801 : W := 0xfffffffe000038ffdb7fb604002c
def v802 : W := 0xfffffffe000038ffdb7fb60080b4
def v803 : W := 0xfffffffe00023fffdb7fb6000024
def v804 : W := 0xfffffffe00e000ffdb7fb6016000
def v805 : W := 0xfffffffe00e000ffdb7fb600c090
def v806 : W := 0xfffffffe001e07ffdb7fb6000000
def v807 : W := 0xfffffffe070000ffdb7fb6032000
def v808 : W := 0xfffffffe00e000ffdb7fb601a090
def v809 : W := 0xfffffffe0f1e3fffdb7fb60e102c
def v810 : W := 0xfffffffe08e038ffdb7fb6008090
def v811 : W := 0xfffffffe081c00ffdb7fb6081000
def v812 : W := 0xfffffffe080038ffdb7fb6081024
def v813 : W := 0xfffffffe070000ffdb7fb6060008
def v814 : W := 0xfffffffe080238ffdb7fb6000000
def v815 : W := 0xfffffffe08e000ffdb7fb6085000
def v816 : W := 0xfffffffe0f0000ffdb7fb60a1000
def v817 : W := 0xfffffffe08fe3fffdb7fb608d0b4
def v818 : W := 0xfffffffe0f0038ffdb7fb6040008
def v819 : W := 0xfffffffe0fe038ffdb7fb60bf0b4
def v820 : W := 0xfffffffe0fe0383b5257a40ed0bc
def v821 : W := 0xfffffffe0fe038d6897b1205a098
def v822 : W := 0xfffffffe0fe038ffdb7fb60f702c
def v823 : W := 0xfffffffe0fe038ffdb7fb60df0bc
def v824 : W := 0xfffffffe0fe038ffdb7fb60ff098
def v825 : W := 0xfffffffe0fe038ffdb7fb60fb0bc
def v826 : W := 0xfffffffe070000ffdb7fb6052008
def v827 : W := 0xfffffffe000000f7cb7f96000000
def v828 : W := 0xfff800f1fffc07ecf004e0db3425
def v829 : W := 0xfffffffe38e3f8ffdb7fb608d0b4
def v830 : W := 0xfffffffe3003c0ffdb7fb6000000
def v831 : W := 0xfffffffe30e1c0ffdb7fb6008090
def v832 : W := 0xfffffffe3fe1f8ffdb7fb655a0d8
def v833 : W := 0xfffffffe38ffffffdb7fb60890b4
def v834 : W := 0xfffffffe38e3f8ffdb7fb651a0d0
def v835 : W := 0xfffffffe3fe3f8ffdb7fb605a098
def v836 : W := 0xffff0001fffc00edff0484fb7c24
def v837 : W := 0xffffffffffe038ffdb7fb655a098
def v838 : W := 0xffffffffffe1c0ffdb7fb651a0d0
def v839 : W := 0xffff0001fffc00edff2800fb7c40
def v840 : W := 0xffff0001fffc00edff04a4fb7c00
def v841 : W := 0xffff0001fffc00edff04a0fb7c24
def v842 : W := 0xffff0001fffc00edff2812fb7c40
def v843 : W := 0xffff0001fffc00edff2812fb7c00
def v844 : W := 0xffff0081fffe07edff0000fb7c00
def v845 : W := 0xffff000ffffc00edff0016fb7c00
def v846 : W := 0xffff0001fffe3fedff0000fb7c24
def v847 : W := 0xffff0001fffc07edff0040fb7c25
def v848 : W := 0xffff000ffffc00edff000cfb7d02
def v849 : W := 0xffff0071fffc00edff0052fb7c01
def v850 : W := 0xffff0071fffc00edff0032fb7c00
def v851 : W := 0xffff000ffffc00edff001afb7d02
def v852 : W := 0xffff0081fffc07edff0480fb7c24
def v853 : W := 0xffff0071fffc00edff0060fb7c01
def v854 : W := 0xffff00f1fffc00edff04a0fb7c00
def v855 : W := 0xffff008ffffc07edff0008fb7d02
def v856 : W := 0xffff008ffffc00edff0484fb7c00
def v857 : W := 0xffff00f1fffc07edff0040fb7c01
def v858 : W := 0xffff00ffffe000eddb04b6512000
def v859 : W := 0xffff00fffffc07c4ad005af12d03
def v860 : W := 0xffff00fffffc07297604ecaa5d27
def v861 : W := 0xffff0001fffc07edff0008fb7d26
def v862 : W := 0xffff07f1fffe3fedff04e0fb7c25
def v863 : W := 0xffff0701fffc38edff0480fb7c24
def v864 : W := 0xffff00fffffc07edff04f6fb7c25
def v865 : W := 0xffff00fffffc07edff04defb7d27
def v866 : W := 0xffff00fffffc07edff04befb7d26
def v867 : W := 0xffff00fffffc07edff04fefb7d03
def v868 : W := 0xffff00fffffc07edff04fafb7d27
def v869 : W := 0xffff0781fffc00edff0480fb7c00
def v870 : W := 0xffff0701fffe38edff0000fb7c00
def v871 : W := 0xffff078ffffe3fedff048cfb7d26
def v872 : W := 0xffff180ffffdc0edff0008fb7d02
def v873 : W := 0xffff1801ffffc0edff0000fb7c00
def v874 : W := 0xffff1801fffdc0edff2800fb7c40
def v875 : W := 0xffff18fffffdc7edff285afb7d43
def v876 : W := 0xffff188fffffc7edff281afb7d42
def v877 : W := 0xffff188fffffc7edff048cfb7d26
def v878 : W := 0xffff1f8fffffffedff0488fb7d26
def v879 : W := 0xffff18ffffffc7edff005afb7d03
def v880 : W := 0xfffff8fffffdc0edff281afb7d42
def v881 : W := 0xfffff8fffffc07edff285afb7d03
def v882 : W := 0xff80ff71ffe3f8d680fb5355a2d9
def v883 : W := 0xff80ff01ffe3f8d689fb1355a2d8
def v884 : W := 0xff80ff01ffe3f8d689fb0155a2d8
def v885 : W := 0xff80ff71ffe3f8d680fb3355a2d8
def v886 : W := 0xff80ff0fffe3f8d680fb1755a2d8
def v887 : W := 0xff80fff1ffe3ffd680fb4155a2d9
def v888 : W := 0xff80ff71ffe3f8d680fb6155a2d9
def v889 : W := 0xc07ff8fff01fc7c4ada85bf00f43
def v890 : W := 0xc07ff8ffffffc7c02da85bf12f43
def v891 : W := 0xc07ff8fff71fc7c02da85bf52f4b
def v892 : W := 0xc07ff8fff0ffc7c02da85bf16f43
def v893 : W := 0xc07ff8fff01fc7c4ada85bf12f43
def v894 : W := 0xc07ff8fff71fc7c02da85bf32f43
def v895 : W := 0xc07ff8ffff1fffc02da85bf40f4b
def v896 : W := 0xc07ff8fff71fc7c02da85bf60f4b
def v897 : W := 0xc3fff8fff0ffc7c4ada85bf12f43
def v898 : W := 0xdc7ff8fff71fc7c4ada85bf12f43
def v899 : W := 0xfc7ff8ffff1fc7c02da85bf00f43
def v900 : W := 0xe3fff8fff8ffc7c02da85bf00f43
def v901 : W := 0xbc78e7f1cf1e3f3972c5e18e562d
def v902 : W := 0xbc78e7f1cf1e3f3972c5e58e562d
def v903 : W := 0xbc78e7f1cf1e3f3972c5e58e162d
def v904 : W := 0xe07ffffff81fffc02da85bf00f43
def v905 : W := 0x7fc71f8e3fffff2b56168c2ad9b6
def v906 : W := 0xfc78fff1ff1fff3870c5e18e162d
def v907 : W := 0xbff8e7f1cffe3f3972c5e18e562d
def v908 : W := 0x63c71f8e38ffff2b5616ac28d9b6
def v909 : W := 0x63c71f8e38ffff2b56168c2ad9b6
def v910 : W := 0xffffe7f1cf1e3f3972c5e18e162d
def v911 : W := 0x63ff1ffe38ffff2b5616ac28d9b6
def v912 : W := 0x63c71f8e38ffff2b5616ac2ad9b6
def v913 : W := 0x9c38e071c70000dcb9e973d72649
def v914 : W := 0x9c38e071c70000dcb9e973d52649
def v915 : W := 0x9c38e071c70000dcb9e953d72649
def v916 : W := 0xffff1f8e38ffff2b56168c28d9b6
def v917 : W := 0xbc7fe7ffcf1e3f3972c5e58e162d
def v918 : W := 0xffc0ff81ffffffd680fb0155a2d8
def v919 : W := 0xfffffffe3001c0ffdb7fb6500040
def v920 : W := 0xffb8ff01ffe3f8deb9fb01d7a6d8
def v921 : W := 0x1c07002000408a1425
def v922 : W := 0xc4802800512040
def v923 : W := 0x21420484085024
def v924 : W := 0x0
def v925 : W := 0x295204a4000000
def v926 : W := 0x295200000a5000
def v927 : W := 0x285004a00a1024
def v928 : W := 0xc0092812500040
def v929 : W := 0x23f0000804104022d
def v930 : W := 0xc4892812000000
def v931 : W := 0xc4890000512000
def v932 : W := 0x1c0000240000aa5c00
def v933 : W := 0x3ff000000080081b6
def v934 : W := 0x1c0700040008285926
def v935 : W := 0xfe000000000000b7000
def v936 : W := 0x81e3f00000000081024
def v937 : W := 0xf0038000000000e102c
def v938 : W := 0xfe0380000000005a098
def v939 : W := 0x30e1c00004000820c992
def v940 : W := 0x30e1c00000000051a0d0
def v941 : W := 0x30e00000040000716800
def v942 : W := 0x38fc0000040000285800
def v943 : W := 0x38e3f800000000008090
def v944 : W := 0x1c7000000008001552248
def v945 : W := 0x1cf023800008001040208
def v946 : W := 0x1c7000000208041860609
def v947 : W := 0x1c7000000200000d32400
def v948 : W := 0x1cf1c00002000008a1400
def v949 : W := 0x1fffe3f00248041ff7e2d
def v950 : W := 0x1ffffff00240008fbfdb6
def v951 : W := 0x1fffff800248001fffed8
def v952 : W := 0x1ffffff00208041dfb6fd
def v953 : W := 0x1ffffff000480097dfbfe
def v954 : W := 0x78000023f00000480000024
def v955 : W := 0x700000000120057a4000000
def v956 : W := 0xf0000007000004e0000025
def v957 : W := 0xfe0000070000005a000103
def v958 : W := 0xfe000000000004b6000000
def v959 : W := 0x700000038100045a004002c
def v960 : W := 0x700000038020016840080b4
def v961 : W := 0x188e0003c700000008000102
def v962 : W := 0x180e00000002003a16000000
def v963 : W := 0x180e0001c00200120c008192
def v964 : W := 0x180e0001c00000281a000142
def v965 : W := 0x1f8e00000002001684000000
def v966 : W := 0x1f8e38ffff0204168c28d9b6
def v967 : W := 0xe07000000010006932000000
def v968 : W := 0xe0700000000000a853000241
def v969 : W := 0xe0f000020700008041000201
def v970 : W := 0xe0700000001000c161040209
def v971 : W := 0xe7f0000000100045a0000000
def v972 : W := 0xe7f1cf1e3f1020c5e18e162d
def v973 : W := 0x38000000000008390000820400
def v974 : W := 0xfffe0003ff12007fbe0081b6
def v975 : W := 0xfffe0003c71200ffff000343
def v976 : W := 0xfffe00023f1200fff704022d
def v977 : W := 0xfffe0003ff0200bedf0083f7
def v978 : W := 0xfffe0003ff1000edfb04036f
def v979 : W := 0x7000e0000000106000c204902
def v980 : W := 0x7000e000000000d001a200902
def v981 : W := 0x70000000000010f0000204800
def v982 : W := 0x7000e000000010b0016000000
def v983 : W := 0x470000001c0021460000285800
def v984 : W := 0x38007000000008300060820401
def v985 : W := 0x38007000000008190032000000
def v986 : W := 0x38007000000000290052800401
def v987 : W := 0x400080001e0700000000000000
def v988 : W := 0x400080001c0720400480081024
def v989 : W := 0x47008e001c0700040008200902
def v990 : W := 0x47008e00000021420484000000
def v991 : W := 0x7f0000000000295b0000000000
def v992 : W := 0x7800f0000000285004a0000000
def v993 : W := 0x47008e38ffff2146048c28d9b6
def v994 : W := 0x780000001c00287000008a1400
def v995 : W := 0x7800f0001c0700200040800401
def v996 : W := 0x7800f1cf1e3f287084e18e162d
def v997 : W := 0x7f0000001c00002d0000a00c00
def v998 : W := 0x7f0001fffc00297f0000fb7c00
def v999 : W := 0x7f00fe001c07297b04f68a1425
def v1000 : W := 0x7f00fe001c07297f04fea00d03
def v1001 : W := 0x380000000e0000680120001a090
def v1002 : W := 0x380000000000007821204000000
def v1003 : W := 0x380000000e00005820000016000
def v1004 : W := 0x380000000e0000302120400c090
def v1005 : W := 0x1c00000007000014804100052008
def v1006 : W := 0x1c0000000700000c900000032000
def v1007 : W := 0x1c0000000000001c904120000000
def v1008 : W := 0x1c00000007000018104120060008
def v1009 : W := 0x2380000008e00021420000085000
def v1010 : W := 0x2040078000000020400480000000
def v1011 : W := 0x20400000081c0020400000081000
def v1012 : W := 0x2000070008023800000000000000
def v1013 : W := 0x2047078e081e3f2146048c285926
def v1014 : W := 0x207807f0081e3f287004e08a1425
def v1015 : W := 0x2380070008e03802001200008090
def v1016 : W := 0x2380070000000023421684000000
def v1017 : W := 0x23801f8e08e3ff2342168c08d1b6
def v1018 : W := 0x2000070008003820400480081024
def v1019 : W := 0x3c000700000000385045a0000000
def v1020 : W := 0x3c0000000f0000285000000a1000
def v1021 : W := 0x23c7078e08fc3f2346168c28d9b6
def v1022 : W := 0x3c0007000f003810004100040008
def v1023 : W := 0x3c7807f00f1c3f387045e08e142d
def v1024 : W := 0x3c4007800f1e3f385045a00e102c
def v1025 : W := 0x3c00e7f00f023f3850c5e10e122d
def v1026 : W := 0x3f8000000000002dd20000000000
def v1027 : W := 0x3f80070000000016805300000000
def v1028 : W := 0x3f8007000fe0383fd253000ff098
def v1029 : W := 0x3f8007000fe0383dd245a00f702c
def v1030 : W := 0x400018003001c0c0002800500040
def v1031 : W := 0x3fff00000ffc002dff0000ab7c00
def v1032 : W := 0x3f80fffe0000003fd27fb6000000
def v1033 : W := 0x3fff07fe0000003fdb57b6000000
def v1034 : W := 0x4007180e3001c000040008200902
def v1035 : W := 0x40070000300000c00d0000700800
def v1036 : W := 0x400018003003c000000000000000
def v1037 : W := 0x40470000301c0000040000200800
def v1038 : W := 0x4047188e301fc72146048c285926
def v1039 : W := 0x4047188e38ffff0004000828d9b6
def v1040 : W := 0x4380180030e1c002001200008090
def v1041 : W := 0x43801800000000c6803a00000000
def v1042 : W := 0x4387180e30e000c78f3a16716800
def v1043 : W := 0x43870001fffc00c5af0000fb7c00
def v1044 : W := 0x4387000030e00001060000204800
def v1045 : W := 0x43870000000000c58b0000000000
def v1046 : W := 0x4387180e00000003021204000000
def v1047 : W := 0x4387180030e1c0c78f3a0071e8d0
def v1048 : W := 0x4387180e3001c0c78f3a1e700942
def v1049 : W := 0x4387180e30e1c0c30f3a1e70c9d2
def v1050 : W := 0x4387180e30e1c0c78f3a1e20c992
def v1051 : W := 0x4387180e30e1c0c7863a0c71e9d2
def v1052 : W := 0x4387180e30e1c0c78f120c71e992
def v1053 : W := 0x4387fffe000000d78b7fb6000000
def v1054 : W := 0x43871f8e30e3ff0306168c20c9b6
def v1055 : W := 0x4387180e38ffff0306120c28d9b6
def v1056 : W := 0x43c7188e30fdc72346168c28d9b6
def v1057 : W := 0x23c0078008fe3f2342168408d0b4
def v1058 : W := 0x63801f0000000002001200000000
def v1059 : W := 0x60471f8e381fff20440488281926
def v1060 : W := 0x43ff18fe000000efdb3eb6000000
def v1061 : W := 0x43ff000030fc00edff0000fb7c00
def v1062 : W := 0x63801f0038e3f82342168408d0b4
def v1063 : W := 0x63c01f8038ffff224016800890b4
def v1064 : W := 0x63801f8e38e3ff0200168c0081b6
def v1065 : W := 0x63871f0e38e3f80306120c20c992
def v1066 : W := 0x63871f0e38e1f82346168c28d9b6
def v1067 : W := 0x63c7000000000021420000000000
def v1068 : W := 0x63c7000038ffff2146000828d9b6
def v1069 : W := 0x63c7000038fc00e5cf0000797800
def v1070 : W := 0x63c7070038fc382346168428d8b4
def v1071 : W := 0x63c70001fffc0021660000fb7c00
def v1072 : W := 0x63c71f8e000000e7cb3e96000000
def v1073 : W := 0x63c71f8e30e1c02346168c20c992
def v1074 : W := 0x63c71f8e001c072346168c285926
def v1075 : W := 0x63c71f8e0003ff2342168c0081b6
def v1076 : W := 0x63c71f8e38fc0023461684285800
def v1077 : W := 0x63c7fffe00000033427fb6000000
def v1078 : W := 0x63c71f8e38ffffe7c63e8c79f9f6
def v1079 : W := 0x63c71f8e38ffffe34f3e9e78d9f6
def v1080 : W := 0x63c71f8e38ffffe7cf3e9e28d9b6
def v1081 : W := 0x63c71f8e38ffffe7cf168c79f9b6
def v1082 : W := 0x63c71f8fffffff2366168cfbfdb6
def v1083 : W := 0x63c71f8fffffff2346968d7dfbfe
def v1084 : W := 0x63c7fffe38ffff33467fbe28d9b6
def v1085 : W := 0x63c7fffe38ffff2346bedf28dbf7
def v1086 : W := 0x63ff000038fc00297f0000aa5c00
def v1087 : W := 0x63ff1ffe38ffff2b5f16be28d9b6
def v1088 : W := 0x63ff1ffe38ffff236f16dea8ddb7
def v1089 : W := 0x63ff1ffe0000002b5b16b6000000
def v1090 : W := 0x63c7180e38fdc02346120c28d992
def v1091 : W := 0x8000e001c0020000008001000200
def v1092 : W := 0x7f871f0e000000ffdb7fb6000000
def v1093 : W := 0x7f8700003fe000eddf00007b7800
def v1094 : W := 0x7fc71f8e0000003fd257a4000000
def v1095 : W := 0x7fc700003ffc002dd600002b7800
def v1096 : W := 0x7fc71f8e3fffff37c6578c2df9be
def v1097 : W := 0x7fc71f8e3fffff2fd6168c2bf9b6
def v1098 : W := 0x8000e001c00000c000a801500240
def v1099 : W := 0x80380001c00000c0290000d00400
def v1100 : W := 0x8038e071c0000000208041800601
def v1101 : W := 0x8038f8ffc003c7c029a85bd00743
def v1102 : W := 0x80780001c01c0000200000800400
def v1103 : W := 0x8078e0f1cf1e3f002080418e162d
def v1104 : W := 0x8078e0f1c01e07287084e18a1625
def v1105 : W := 0x8078e0f1c01e07c029a853d00641
def v1106 : W := 0x8078e7f1c01e3f1020c5e184062d
def v1107 : W := 0x807fe0ffc01e07002d805ba00f03
def v1108 : W := 0x807fe0ffc01c07c02da85bf00f43
def v1109 : W := 0x9c00e001c700001000c101040208
def v1110 : W := 0x9c00e000000000d4806900000000
def v1111 : W := 0x9c380001fffc00ccbd0000fb7c00
def v1112 : W := 0x9c00e001ffe3f8d480e90155a2d8
def v1113 : W := 0x9c380001c7000008300000820400
def v1114 : W := 0x9c380000000000cc990000000000
def v1115 : W := 0x9c38e07000000018104120000000
def v1116 : W := 0x9c38e001c70000dcb9e901d72648
def v1117 : W := 0x9c38e071c00000dcb9e973d00641
def v1118 : W := 0x9c38fffe000000de997fb6000000
def v1119 : W := 0x9c38e071c70000dcb96932d32400
def v1120 : W := 0x9c38e071c70000d839e973d60649
def v1121 : W := 0x9c38e071c70000ccb9a853d32641
def v1122 : W := 0x9c38e071c70000dcb0e961d72649
def v1123 : W := 0x9c38e071c70000dc99e933552248
def v1124 : W := 0x9c38e071cf1e3f1830c1618e162d
def v1125 : W := 0x9c38e071c70000dcb9e973860609
def v1126 : W := 0x9c38e071c70000dcb9c161d72609
def v1127 : W := 0x9c38e7f1c7023f1830c5e186062d
def v1128 : W := 0x9c7f0001c71c00edff0000fb7c00
def v1129 : W := 0x9c78e0f1c71e071830c161860609
def v1130 : W := 0x9c78e0f1c71c073870c5e18e162d
def v1131 : W := 0xa078e7f1c81e3f206084c1881625
def v1132 : W := 0xbc00e70000000010004100000000
def v1133 : W := 0xbc00e701cf02383850c5a10e122c
def v1134 : W := 0xbc00e701cf1e3f1020c1418e162d
def v1135 : W := 0xbc00e701cf0238d480e901552248
def v1136 : W := 0xbc00e7f1cf023f1000c5e104022d
def v1137 : W := 0xbc40e781cf1e3f3040c5810c122c
def v1138 : W := 0xbc38e771cf02381830c161860609
def v1139 : W := 0xbc38e771cf00383870c5e18e162d
def v1140 : W := 0xbc78000000000028500000000000
def v1141 : W := 0xbc780001fffc0028740000fb7c00
def v1142 : W := 0xbc780001cf1e3f287080418e162d
def v1143 : W := 0xbc780001cf1c00ecf90000db3400
def v1144 : W := 0xbc780701cf1c38387045a08e142c
def v1145 : W := 0xbc78e701cf1e383870c1018e1608
def v1146 : W := 0xbc78e0f1cf1e07287080418a1601
def v1147 : W := 0xbc78e071cf1c003870c1618e1609
def v1148 : W := 0xbc78e7f0000000fcd96db2000000
def v1149 : W := 0xbc78e7f0001c07387045e08a1425
def v1150 : W := 0xbc78e7f000023f3850c5e104022d
def v1151 : W := 0xbc7fe7f1cf1e3f397fc5e1ae5e2d
def v1152 : W := 0xbc78e7f1cf1e3ffcf9edf38e162d
def v1153 : W := 0xbc78e7f1cf1c00387045a08a1400
def v1154 : W := 0xbc78e7f1cf02383850c5a1040208
def v1155 : W := 0xbc78e7f1c700003870c5e1860609
def v1156 : W := 0xbc78e7f1cf1e3ffcf0ede1df366d
def v1157 : W := 0xbc78e7f1cf1e3ff879edf3de166d
def v1158 : W := 0xbc78e7f1cf1e3ffcf9c5e1df362d
def v1159 : W := 0xbc78fffe0000003a507fb6000000
def v1160 : W := 0xbc78e7f1ffffff3870c5e1dfb6fd
def v1161 : W := 0xbc78e7f1fffe3f3874c5e1ff7e2d
def v1162 : W := 0xbc78ffffcf1fff3870edfb8e176f
def v1163 : W := 0xbc78ffffcf1e3f3a70fff78e162d
def v1164 : W := 0xbc7f0001cf1c00297f0000aa5c00
def v1165 : W := 0xbf80e701cfe038d680fb0155a2d8
def v1166 : W := 0xbc7fe7ffcf1e3f387dc5fbae1f2f
def v1167 : W := 0xbf80e701cfe2381680d30105a298
def v1168 : W := 0xbfb8e770000000ffdb7fb6000000
def v1169 : W := 0xbff8e7f1cf1e3f3ff2d7e58e162d
def v1170 : W := 0xbff8e7f00000003fd257a4000000
def v1171 : W := 0xbff8e7f1cffe3f3ef0d7e18fb6bd
def v1172 : W := 0xbc78e7f1c01e073870c5e1800601
def v1173 : W := 0xc007f80ff003c0c00da81b700b42
def v1174 : W := 0xc000f8fff003c7c000a85b500343
def v1175 : W := 0xc000f801ffe3f8c000a80155a2d8
def v1176 : W := 0xc03ff87ff001c0c02da85bf00f43
def v1177 : W := 0xc038f871f003c0c029a853d00641
def v1178 : W := 0xc07f0001f01c00e97f0000fa5c00
def v1179 : W := 0xc07f0001fffc00c02d0000fb7c00
def v1180 : W := 0xc07fe0f1f01e07c02d8041f00e01
def v1181 : W := 0xc07fe071f01c00c02da853f00e41
def v1182 : W := 0xc07ff801f01fc0c02da801f00e40
def v1183 : W := 0xc07ff8fff01fc7e97fa85bfa5f43
def v1184 : W := 0xc07ff8fff01fc7e87dacfbfa1f67
def v1185 : W := 0xc07ff8fff01fc7e16facdff85f67
def v1186 : W := 0xc3ff0001f0fc00c5af0000f16c00
def v1187 : W := 0xc07ffffff01fffd02dedfbf40f6f
def v1188 : W := 0xc07ffffff01fffc22dbedff08ff7
def v1189 : W := 0xc380f801f0e3c0c680ba0151a2d0
def v1190 : W := 0xc3fff8fff0ffc7c32fba5ff0cfd3
def v1191 : W := 0xdc7f0001f71c00ccbd0000f32c00
def v1192 : W := 0xdc00f801f703c0d480e901552248
def v1193 : W := 0xe3c7ff8ff8ffffe346be8d78dbf6
def v1194 : W := 0xdf80f801f7e1c0d680fb0155a2d8
def v1195 : W := 0xe07ffffff81fffe06dacdbf81f67
def v1196 : W := 0xe3fff8fff8ffc7e16fa85bf85f43
def v1197 : W := 0xe3ff1f8ff8ffffe36f168cf8ddb6
def v1198 : W := 0xe3ff0001f8fc00e16f0000f85c00
def v1199 : W := 0xfc7ff8ffff1fc7e87da85bfa1f43
def v1200 : W := 0xfc78fff1ff1ffff870ede1de166d
def v1201 : W := 0xfc7fe7f1ff1e3ff87dc5e1fe1e2d
def v1202 : W := 0xfc7f0001ff1c00e87d0000fa1c00
def v1203 : W := 0xff80ff00000000ffd27fa4000000
def v1204 : W := 0xff80ff01ffe3f8fed0ffa15fb2fc
def v1205 : W := 0xff80ff01cf0238d680fb01040208
def v1206 : W := 0xff80ff01c70000d680fb01552248
def v1207 : W := 0xff80ff01f003c0d680fb01500240
def v1208 : W := 0xff80ff01ffe3f8f7c2ff855df2fc
def v1209 : W := 0xff80ff01ffe3f8ffd2ffa555a2d8
def v1210 : W := 0xff80ff01ffffffd6a0fb41dfb6fd
def v1211 : W := 0xff80ff01ffffffd684fb097dfbfe
def v1212 : W := 0xff80fffe000000d6807fb6000000
def v1213 : W := 0xffc7ff8e38fffff7c67f8c28d9b6
def v1214 : W := 0xffb8ff70000000de997b32000000
def v1215 : W := 0xff87ff0fffe3f8d786fb0d75ebda
def v1216 : W := 0xff87ff0e000000d78b7b16000000
def v1217 : W := 0xffc0ff81fffffff6c0ff815db2fc
def v1218 : W := 0xffc7ff8e000000f7c27f84000000
def v1219 : W := 0xfff8fff1cf1e3ffef0ffe18e162d
def v1220 : W := 0xffc7ff8fffe3f8f7c2ff8555a2d8
def v1221 : W := 0xfff8fff0000000fed07fa0000000
def v1222 : W := 0xfff8fff1ffe3f8fed0ffa155a2d8
def v1223 : W := 0xffff0000001c00edff0000aa5c00
def v1224 : W := 0xffff0001c70000edfb0000d32400
def v1225 : W := 0xffff000038fc00eddf0000285800
def v1226 : W := 0xffff000030e000eddf0000716800
def v1227 : W := 0xffff0001f01c00edff0000f00c00
def v1228 : W := 0xffff0001cf1c00edfb00008a1400
def v1229 : W := 0xffff0001fffe3fedff8041ff7e2d
def v1230 : W := 0xffff0001ffffffedff0008fbfdb6
def v1231 : W := 0xffff0001fffff8edff8001fffed8
def v1232 : W := 0xffff180ffffc00efff3a16fb7c00
def v1233 : W := 0xffff0701fffc38fdff45a0ff7c2c
def v1234 : W := 0xffff0700000000ffdb57a4000000
def v1235 : W := 0xffff0701fffc38efff1684fbfcb4
def v1236 : W := 0xffff0701fffc00ffff57a4fb7c00
def v1237 : W := 0xffff1801fffdc0efff3a00fbfcd0
def v1238 : W := 0xffff0701fffc38ffff5300fffc98
def v1239 : W := 0xffff180e000000efdb3a16000000
def v1240 : W := 0xffff1f8e38ffffefdf168c28d9b6
def v1241 : W := 0xffff180ffffdc0efff120cfbfd92
def v1242 : W := 0xffff1f8e000000efdb1684000000
def v1243 : W := 0xffff1f8ffffc00efff1684fb7c00
def v1244 : W := 0xffffe001fffc00fdffe901ff7e48
def v1245 : W := 0xfffff801ffffc0edffa801fb7e40
def v1246 : W := 0xffffe7f0000000fddb45a0000000
def v1247 : W := 0xffffe071fffc00fdffc161ff7e09
def v1248 : W := 0xffffe071fffc00fdff6932fb7c00
def v1249 : W := 0xffffe071fffc00edffa853fb7e41
def v1250 : W := 0xffffe701fffe38fdffc101ff7e08
def v1251 : W := 0xffffe0f1fffe07edff8041fb7e01
def v1252 : W := 0xffffe7f1fffc00fdff45a0fb7c00
def v1253 : W := 0xffffe7f1cf1e3ffdfbc5e18e162d
def v1254 : W := 0xffffff00000000ffdb7b00000000
def v1255 : W := 0xffffff01fffc00ffff7b00fb7c00
def v1256 : W := 0xfffffff1ffffffffffffe1fffefd
def v1257 : W := 0xffffff8fffffffffffff8dfffffe
def v1258 : W := 0xfffffffe001c00ffff7fb6aa5c00
def v1259 : W := 0xfffffffe0003c7ffdbffff000343
def v1260 : W := 0xfffffffe00023fffdbfff704022d
def v1261 : W := 0xfffffffe0003ffffdb7fbe0081b6
def v1262 : W := 0xfffffffe001c07ffff7ffea00d03
def v1263 : W := 0xfffffffe001c07fffb7ff68a1425
def v1264 : W := 0xfffffffe001c07ffdf7fbe285926
def v1265 : W := 0xffffe070000000fddb6932000000
def v1266 : W := 0xfffffffff003c0ffdbffb7500240
def v1267 : W := 0xfffffffe30e000ffdf7fb6716800
def v1268 : W := 0xfffffffe3001c0ffdf7fbe700942
def v1269 : W := 0xfffffffe30e1c0ffdf7fbe20c992
def v1270 : W := 0xfffffffe38fc00ffdf7fb6285800
def v1271 : W := 0xffffffffc70000fffbfff7860609
def v1272 : W := 0xffffffffc01e07fffbfff7800601
def v1273 : W := 0xffffffffc00000fffbfff7d00641
def v1274 : W := 0xffffffffc70000fffb7fb6d32400
def v1275 : W := 0xffffffffc70000ffdbffb7552248
def v1276 : W := 0xffffffffcf1c00fffb7fb68a1400
def v1277 : W := 0xffffffffcf0238ffdbffb7040208
def v1278 : W := 0xffffffffffffc7fffffffffb7f43
def v1279 : W := 0xfffffffff01c00ffff7fb6f00c00
def v1280 : W := 0xffffffffff1ffffffffffffe1f6f
def v1281 : W := 0xfffffffff8fffffffffffff8dff7
def v1282 : W := 0xfffffffffffe3ffffffff7ff7e2d
def v1283 : W := 0xfffffffffffffff7efffdffdffff
def v1284 : W := 0xfffffffffffff8ffffffb7fffed8
def v1285 : W := 0xffffffffffffffefffbedffbfff7
def v1286 : W := 0xfffffffffffffffefdfffbffbfff
def v1287 : W := 0xfffffffffffffffdffedfbff7f6f
def v1288 : W := 0xfffffffffffffffb7ffffffedfff
def v1289 : W := 0xffffffffffffffffdfffbf7dfbfe
def v1290 : W := 0xfffffffffffffffffffffff5afdb
def v1291 : W := 0xffffffffffffffffffd7edffffbf
def v1292 : W := 0xffffffffffffffffff7fbefbfdb6
def v1293 : W := 0xfffffffffffffffffbfff7dfb6fd
def v1294 : W := 0xffffffffffffffffffffffaedfbf
def v1295 : W := 0xfffffffffffffffffffb5bffffdb
def v1296 : W := 0xfffffffffffffffff6ffedffffff
def v1297 : W := 0x43c7188e30ffc70306120c20c992

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (4007717088 * 2 ^ 32 + 4001409152) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v6,v1,v7,v8] (.node [v6,v9,v1,v10] .nil .nil) (.node [v9,v1,v11,v12] .nil .nil))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4lll : BinaryTree (List W) := (.node [v13,v2,v14,v3,v4] (.node [v13,v15,v0,v2,v4] (.node [v13,v16,v0,v1,v3] (.node [v17,v0,v1,v3,v18] (.node [v17,v0,v1,v3,v10] .nil .nil) (.node [v13,v19,v0,v1,v2] .nil .nil)) (.node [v13,v20,v0,v2,v3] (.node [v13,v21,v0,v1,v4] .nil .nil) .nil)) (.node [v13,v22,v1,v2,v3] (.node [v13,v0,v1,v3,v10] (.node [v13,v0,v23,v3,v4] .nil .nil) (.node [v13,v0,v1,v24,v25] .nil .nil)) (.node [v13,v26,v1,v3,v4] (.node [v13,v27,v1,v2,v4] .nil .nil) .nil))) (.node [v28,v0,v1,v2,v10] (.node [v29,v16,v0,v1,v3] (.node [v30,v26,v1,v3,v4] (.node [v31,v2,v14,v3,v4] .nil .nil) (.node [v32,v0,v23,v3,v4] .nil .nil)) (.node [v33,v21,v0,v1,v4] (.node [v34,v2,v14,v3,v4] .nil .nil) .nil)) (.node [v35,v36,v0,v1,v3] (.node [v37,v2,v14,v3,v5] (.node [v28,v0,v1,v2,v25] .nil .nil) (.node [v35,v38,v0,v1,v2] .nil .nil)) (.node [v35,v39,v0,v2,v3] (.node [v35,v21,v0,v1,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := (.node [v40,v0,v1,v2,v10] (.node [v35,v2,v14,v3,v5] (.node [v35,v41,v1,v2,v3] (.node [v35,v0,v1,v2,v10] (.node [v35,v0,v23,v3,v5] .nil .nil) (.node [v35,v0,v1,v18,v42] .nil .nil)) (.node [v35,v26,v1,v3,v5] (.node [v35,v27,v1,v2,v5] .nil .nil) .nil)) (.node [v43,v2,v14,v3,v5] (.node [v44,v15,v0,v2,v5] (.node [v45,v27,v1,v2,v5] .nil .nil) (.node [v46,v38,v0,v1,v2] .nil .nil)) (.node [v47,v0,v1,v2,v3] (.node [v48,v21,v0,v1,v5] .nil .nil) .nil))) (.node [v38,v0,v1,v2,v4] (.node [v38,v0,v1,v2,v8] (.node [v49,v22,v1,v2,v5] (.node [v40,v0,v1,v18,v42] .nil .nil) (.node [v50,v2,v14,v4,v5] .nil .nil)) (.node [v38,v0,v1,v2,v51] (.node [v38,v0,v1,v2,v52] .nil .nil) .nil)) (.node [v53,v0,v1,v54,v3] (.node [v53,v19,v0,v1,v5] (.node [v38,v0,v1,v2,v55] .nil .nil) .nil) (.node [v19,v56,v0,v1,v2] (.node [v53,v0,v1,v3,v10] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v35,v15,v0,v2,v5] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrl : BinaryTree (List W) := (.node [v36,v0,v1,v8,v3] (.node [v57,v2,v58,v4,v59] (.node [v60,v0,v1,v2,v3] (.node [v19,v0,v1,v2,v42] (.node [v19,v0,v1,v2,v5] .nil .nil) (.node [v19,v0,v1,v18,v5] .nil .nil)) (.node [v57,v61,v3,v62,v5] (.node [v57,v61,v58,v4,v5] .nil .nil) .nil)) (.node [v63,v41,v1,v3,v4] (.node [v64,v0,v1,v24,v25] (.node [v64,v0,v1,v3,v10] .nil .nil) (.node [v65,v36,v0,v1,v3] .nil .nil)) (.node [v36,v66,v0,v1,v4] (.node [v67,v14,v3,v4,v5] .nil .nil) .nil))) (.node [v16,v0,v1,v68,v3] (.node [v66,v0,v1,v2,v69] (.node [v36,v0,v1,v3,v24] (.node [v36,v0,v1,v3,v4] .nil .nil) (.node [v36,v0,v1,v4,v25] .nil .nil)) (.node [v16,v0,v1,v11,v3] (.node [v66,v0,v1,v2,v10] .nil .nil) .nil)) (.node [v70,v0,v1,v2,v3] (.node [v16,v0,v1,v3,v5] (.node [v16,v0,v1,v3,v71] .nil .nil) (.node [v16,v0,v1,v3,v72] .nil .nil)) (.node [v21,v73,v1,v4,v5] (.node [v21,v74,v0,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := (.node [v6,v0,v1,v3,v10] (.node [v21,v0,v1,v4,v5] (.node [v21,v0,v1,v75,v5] (.node [v21,v0,v1,v76,v4] (.node [v21,v0,v1,v11,v4] .nil .nil) (.node [v21,v0,v1,v8,v5] .nil .nil)) (.node [v21,v0,v1,v4,v77] (.node [v21,v0,v1,v78,v5] .nil .nil) .nil)) (.node [v79,v0,v1,v2,v4] (.node [v21,v0,v1,v80,v5] (.node [v21,v0,v1,v4,v81] .nil .nil) (.node [v21,v82,v1,v4,v5] .nil .nil)) (.node [v6,v9,v1,v11,v8] (.node [v83,v0,v1,v3,v5] .nil .nil) .nil))) (.node [v20,v0,v11,v2,v3] (.node [v6,v1,v84,v4,v25] (.node [v6,v1,v85,v3,v4] (.node [v6,v0,v1,v24,v25] .nil .nil) (.node [v6,v1,v7,v3,v4] .nil .nil)) (.node [v39,v0,v2,v3,v4] (.node [v39,v0,v2,v8,v3] .nil .nil) .nil)) (.node [v15,v0,v11,v2,v4] (.node [v15,v0,v86,v2,v4] (.node [v20,v0,v2,v3,v5] .nil .nil) .nil) (.node [v15,v0,v2,v87,v5] (.node [v15,v0,v2,v8,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v21,v0,v88,v4,v5] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v19,v0,v1,v11,v2] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rll : BinaryTree (List W) := (.node [v73,v88,v89,v4,v5] (.node [v9,v1,v2,v90,v5] (.node [v91,v0,v2,v3,v5] (.node [v15,v0,v2,v4,v92] (.node [v15,v0,v2,v4,v5] .nil .nil) (.node [v15,v0,v2,v93,v5] .nil .nil)) (.node [v9,v0,v1,v18,v42] (.node [v9,v0,v1,v2,v10] .nil .nil) .nil)) (.node [v94,v1,v2,v95,v5] (.node [v9,v1,v96,v18,v5] (.node [v9,v1,v2,v12,v5] .nil .nil) (.node [v97,v1,v2,v95,v5] .nil .nil)) (.node [v98,v1,v99,v3,v4] (.node [v100,v1,v99,v3,v4] .nil .nil) .nil))) (.node [v0,v23,v3,v4,v101] (.node [v0,v23,v102,v3,v4] (.node [v0,v23,v11,v3,v4] (.node [v0,v23,v103,v3,v5] .nil .nil) (.node [v0,v23,v104,v3,v4] .nil .nil)) (.node [v0,v23,v3,v4,v5] (.node [v0,v23,v8,v3,v5] .nil .nil) .nil)) (.node [v0,v105,v2,v3,v4] (.node [v0,v106,v2,v3,v4] (.node [v0,v23,v3,v107,v5] .nil .nil) (.node [v0,v108,v2,v3,v5] .nil .nil)) (.node [v0,v1,v11,v3,v12] (.node [v0,v1,v109,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v110] (.node [v0,v1,v2,v111,v25] (.node [v0,v1,v2,v7,v8] (.node [v0,v1,v99,v4,v25] (.node [v0,v1,v112,v3,v4] .nil .nil) (.node [v0,v1,v113,v3,v18] .nil .nil)) (.node [v0,v1,v2,v114,v5] (.node [v0,v1,v2,v115,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v10] (.node [v0,v1,v2,v3,v116] (.node [v0,v1,v2,v117,v4] .nil .nil) (.node [v0,v1,v2,v3,v118] .nil .nil)) (.node [v0,v1,v2,v3,v119] (.node [v0,v1,v2,v3,v120] .nil .nil) .nil))) (.node [v0,v1,v2,v24,v121] (.node [v0,v1,v2,v122,v25] (.node [v0,v1,v2,v123,v25] (.node [v0,v1,v2,v4,v124] .nil .nil) (.node [v0,v1,v2,v125,v25] .nil .nil)) (.node [v0,v1,v2,v10,v25] (.node [v0,v1,v2,v10,v126] .nil .nil) .nil)) (.node [v0,v1,v3,v127,v42] (.node [v0,v1,v95,v18,v5] (.node [v0,v1,v2,v24,v25] .nil .nil) .nil) (.node [v0,v1,v3,v10,v128] (.node [v0,v1,v3,v10,v18] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v0,v1,v129,v3,v4] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrl : BinaryTree (List W) := (.node [v41,v1,v2,v3,v4] (.node [v130,v1,v2,v3,v4] (.node [v0,v1,v3,v18,v42] (.node [v0,v1,v3,v18,v131] (.node [v0,v1,v3,v18,v132] .nil .nil) (.node [v0,v1,v3,v18,v133] .nil .nil)) (.node [v0,v1,v18,v126,v42] (.node [v0,v1,v24,v128,v25] .nil .nil) .nil)) (.node [v22,v1,v2,v3,v5] (.node [v22,v1,v11,v2,v3] (.node [v134,v1,v2,v3,v5] .nil .nil) (.node [v22,v1,v2,v95,v5] .nil .nil)) (.node [v41,v1,v2,v8,v3] (.node [v41,v1,v99,v3,v4] .nil .nil) .nil))) (.node [v27,v1,v2,v4,v5] (.node [v27,v1,v2,v8,v5] (.node [v27,v135,v1,v2,v4] (.node [v136,v1,v2,v3,v5] .nil .nil) (.node [v27,v1,v11,v2,v4] .nil .nil)) (.node [v27,v1,v2,v137,v5] (.node [v27,v1,v2,v138,v5] .nil .nil) .nil)) (.node [v26,v1,v139,v3,v5] (.node [v27,v1,v2,v140,v5] (.node [v27,v1,v2,v4,v141] .nil .nil) (.node [v142,v1,v2,v3,v4] .nil .nil)) (.node [v26,v1,v143,v3,v4] (.node [v26,v1,v11,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := (.node [v2,v14,v58,v4,v5] (.node [v11,v2,v14,v3,v4] (.node [v26,v1,v3,v144,v5] (.node [v26,v1,v3,v4,v5] (.node [v26,v1,v8,v3,v5] .nil .nil) (.node [v26,v1,v3,v4,v145] .nil .nil)) (.node [v1,v3,v146,v18,v5] (.node [v1,v2,v147,v4,v25] .nil .nil) .nil)) (.node [v2,v148,v14,v3,v4] (.node [v2,v149,v14,v3,v5] (.node [v61,v14,v3,v4,v5] .nil .nil) (.node [v2,v150,v14,v3,v5] .nil .nil)) (.node [v2,v14,v8,v3,v5] (.node [v2,v151,v14,v3,v4] .nil .nil) .nil))) (.node [v2,v147,v152,v3,v4] (.node [v2,v14,v3,v4,v153] (.node [v2,v14,v3,v4,v59] (.node [v2,v14,v3,v62,v5] .nil .nil) (.node [v2,v14,v3,v4,v5] .nil .nil)) (.node [v2,v154,v3,v4,v155] (.node [v2,v14,v3,v156,v5] .nil .nil) .nil)) (.node [v2,v3,v146,v157,v5] (.node [v2,v3,v158,v5,v155] (.node [v2,v84,v159,v3,v4] .nil .nil) .nil) (.node [v2,v3,v156,v153,v155] (.node [v2,v3,v96,v160,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v26,v1,v161,v3,v4] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v1,v3,v162,v5] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v15,v0,v2,v163,v5] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5llllll : BinaryTree (List W) := (.node [v164,v35,v165,v1,v2,v3] (.node [v17,v0,v1,v2,v3,v4] (.node [v17,v53,v0,v1,v8,v3] (.node [v166,v0,v1,v2,v3,v167] (.node [v168,v0,v1,v2,v3,v169] .nil .nil) (.node [v170,v0,v1,v2,v171,v4] .nil .nil)) (.node [v17,v0,v1,v2,v8,v3] (.node [v17,v53,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v172,v0,v1,v11,v3,v4] (.node [v173,v0,v174,v2,v3,v4] (.node [v175,v0,v1,v11,v3,v4] .nil .nil) .nil) (.node [v172,v176,v1,v2,v3,v4] (.node [v172,v0,v1,v99,v3,v4] .nil .nil) .nil))) (.node [v177,v100,v1,v2,v3,v4] (.node [v164,v165,v1,v2,v8,v3] (.node [v164,v176,v1,v2,v3,v4] (.node [v164,v0,v1,v99,v3,v4] .nil .nil) (.node [v164,v178,v1,v2,v3,v4] .nil .nil)) (.node [v164,v41,v1,v2,v3,v4] (.node [v164,v165,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v179,v0,v1,v2,v3,v4] (.node [v180,v0,v181,v2,v3,v4] (.node [v182,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v183,v184,v0,v2,v8,v3] (.node [v183,v35,v184,v0,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllll : everyKey (rowOK 4 tree_4) tree_5llllll = true := by decide +kernel
def tree_5lllllr : BinaryTree (List W) := (.node [v13,v185,v186,v1,v2,v3] (.node [v187,v0,v1,v2,v3,v4] (.node [v183,v0,v181,v2,v3,v4] (.node [v183,v39,v0,v2,v3,v4] (.node [v183,v188,v0,v2,v3,v4] .nil .nil) (.node [v183,v0,v1,v2,v4,v25] .nil .nil)) (.node [v189,v0,v1,v2,v3,v4] (.node [v183,v0,v190,v2,v3,v4] .nil .nil) .nil)) (.node [v191,v0,v1,v2,v3,v192] (.node [v193,v0,v1,v2,v194,v4] (.node [v195,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v196,v0,v1,v2,v3,v4] (.node [v196,v0,v1,v61,v3,v4] .nil .nil) .nil))) (.node [v13,v35,v0,v1,v2,v3] (.node [v13,v35,v197,v0,v1,v3] (.node [v13,v198,v199,v0,v1,v3] (.node [v13,v200,v201,v0,v2,v3] .nil .nil) (.node [v13,v35,v202,v0,v1,v2] .nil .nil)) (.node [v13,v35,v0,v1,v2,v8] (.node [v13,v35,v0,v1,v11,v3] .nil .nil) .nil)) (.node [v13,v44,v0,v1,v2,v3] (.node [v13,v45,v0,v1,v2,v3] (.node [v13,v203,v0,v1,v2,v3] .nil .nil) .nil) (.node [v13,v43,v0,v1,v2,v3] (.node [v13,v46,v0,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllr : everyKey (rowOK 4 tree_4) tree_5lllllr = true := by decide +kernel
def tree_5lllll : BinaryTree (List W) := .node [v183,v184,v0,v2,v3,v4] tree_5llllll tree_5lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by
  change (_ && everyKey _ tree_5llllll && everyKey _ tree_5lllllr) = true
  rw [ok_tree_5llllll, ok_tree_5lllllr]
  decide +kernel
def tree_5llllrl : BinaryTree (List W) := (.node [v13,v65,v0,v1,v2,v3] (.node [v13,v53,v0,v1,v8,v3] (.node [v13,v49,v0,v1,v2,v4] (.node [v13,v40,v204,v1,v2,v4] (.node [v13,v40,v0,v1,v2,v8] .nil .nil) (.node [v13,v205,v206,v0,v2,v4] .nil .nil)) (.node [v13,v50,v0,v1,v2,v4] (.node [v13,v207,v208,v0,v1,v4] .nil .nil) .nil)) (.node [v13,v64,v209,v1,v3,v4] (.node [v13,v57,v2,v3,v4,v155] (.node [v13,v53,v0,v1,v3,v4] .nil .nil) .nil) (.node [v13,v65,v0,v1,v11,v3] (.node [v13,v210,v211,v0,v3,v4] .nil .nil) .nil))) (.node [v13,v212,v0,v1,v3,v4] (.node [v13,v213,v0,v1,v3,v4] (.node [v13,v197,v0,v1,v3,v4] (.node [v13,v197,v0,v1,v8,v3] .nil .nil) (.node [v13,v63,v0,v1,v3,v4] .nil .nil)) (.node [v13,v67,v0,v1,v3,v4] (.node [v13,v214,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v13,v66,v0,v1,v2,v4] (.node [v13,v66,v0,v1,v11,v4] (.node [v13,v36,v0,v1,v3,v4] .nil .nil) .nil) (.node [v13,v215,v216,v2,v3,v4] (.node [v13,v6,v1,v217,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrl : everyKey (rowOK 4 tree_4) tree_5llllrl = true := by decide +kernel
def tree_5llllrr : BinaryTree (List W) := (.node [v13,v0,v1,v11,v8,v3] (.node [v13,v0,v218,v2,v3,v219] (.node [v13,v73,v1,v2,v3,v4] (.node [v13,v9,v1,v2,v220,v4] (.node [v13,v9,v0,v1,v2,v8] .nil .nil) (.node [v13,v221,v1,v2,v3,v222] .nil .nil)) (.node [v13,v0,v223,v2,v224,v4] (.node [v13,v0,v225,v226,v3,v4] .nil .nil) .nil)) (.node [v13,v0,v1,v103,v2,v3] (.node [v13,v0,v1,v139,v2,v3] (.node [v13,v0,v88,v2,v3,v4] .nil .nil) .nil) (.node [v13,v0,v1,v227,v3,v228] (.node [v13,v0,v1,v89,v4,v229] .nil .nil) .nil))) (.node [v13,v0,v1,v99,v3,v4] (.node [v13,v0,v1,v230,v3,v4] (.node [v13,v0,v1,v11,v3,v24] (.node [v13,v0,v1,v11,v3,v4] .nil .nil) (.node [v13,v0,v1,v11,v4,v25] .nil .nil)) (.node [v13,v0,v1,v231,v3,v4] (.node [v13,v0,v1,v232,v3,v4] .nil .nil) .nil)) (.node [v13,v0,v1,v233,v3,v4] (.node [v13,v0,v1,v234,v3,v4] (.node [v13,v0,v1,v235,v3,v4] .nil .nil) .nil) (.node [v13,v0,v1,v61,v3,v4] (.node [v13,v0,v1,v236,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrr : everyKey (rowOK 4 tree_4) tree_5llllrr = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := .node [v13,v74,v0,v2,v3,v4] tree_5llllrl tree_5llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by
  change (_ && everyKey _ tree_5llllrl && everyKey _ tree_5llllrr) = true
  rw [ok_tree_5llllrl, ok_tree_5llllrr]
  decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v13,v48,v0,v1,v2,v3] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrll : BinaryTree (List W) := (.node [v13,v0,v1,v2,v3,v237] (.node [v13,v0,v1,v2,v58,v4] (.node [v13,v0,v1,v2,v238,v3] (.node [v13,v0,v1,v2,v8,v126] (.node [v13,v0,v1,v2,v8,v3] .nil .nil) (.node [v13,v0,v1,v2,v75,v3] .nil .nil)) (.node [v13,v0,v1,v2,v95,v4] (.node [v13,v0,v1,v2,v52,v3] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v3,v137] (.node [v13,v0,v1,v2,v3,v138] (.node [v13,v0,v1,v2,v3,v87] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v239] (.node [v13,v0,v1,v2,v3,v163] .nil .nil) .nil))) (.node [v13,v0,v1,v2,v3,v240] (.node [v13,v0,v1,v2,v3,v78] (.node [v13,v0,v1,v2,v3,v241] (.node [v13,v0,v1,v2,v3,v51] .nil .nil) (.node [v13,v0,v1,v2,v3,v62] .nil .nil)) (.node [v13,v0,v1,v2,v3,v242] (.node [v13,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v3,v93] (.node [v13,v0,v1,v2,v3,v140] (.node [v13,v0,v1,v2,v3,v243] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v80] (.node [v13,v0,v1,v2,v3,v55] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrll : everyKey (rowOK 4 tree_4) tree_5lllrll = true := by decide +kernel
def tree_5lllrlr : BinaryTree (List W) := (.node [v244,v0,v1,v2,v3,v4] (.node [v13,v0,v1,v245,v3,v4] (.node [v13,v0,v1,v2,v4,v25] (.node [v13,v0,v1,v2,v3,v144] (.node [v13,v0,v1,v2,v3,v107] .nil .nil) (.node [v13,v0,v1,v2,v3,v24] .nil .nil)) (.node [v13,v0,v1,v246,v3,v4] (.node [v13,v0,v1,v247,v3,v4] .nil .nil) .nil)) (.node [v13,v0,v1,v3,v4,v18] (.node [v13,v0,v1,v8,v3,v18] (.node [v13,v0,v1,v248,v3,v4] .nil .nil) .nil) (.node [v249,v0,v1,v2,v3,v4] (.node [v13,v82,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v250,v0,v1,v2,v3,v4] (.node [v251,v0,v1,v2,v3,v4] (.node [v252,v0,v1,v2,v3,v4] (.node [v253,v0,v1,v2,v3,v4] .nil .nil) (.node [v254,v0,v1,v2,v3,v4] .nil .nil)) (.node [v255,v0,v1,v2,v3,v4] (.node [v255,v35,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v256,v0,v1,v2,v3,v4] (.node [v257,v0,v1,v2,v3,v4] (.node [v258,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v259,v0,v1,v2,v3,v4] (.node [v260,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlr : everyKey (rowOK 4 tree_4) tree_5lllrlr = true := by decide +kernel
def tree_5lllrl : BinaryTree (List W) := .node [v13,v0,v1,v2,v3,v156] tree_5lllrll tree_5lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by
  change (_ && everyKey _ tree_5lllrll && everyKey _ tree_5lllrlr) = true
  rw [ok_tree_5lllrll, ok_tree_5lllrlr]
  decide +kernel
def tree_5lllrrl : BinaryTree (List W) := (.node [v32,v0,v1,v2,v8,v3] (.node [v30,v0,v1,v2,v3,v4] (.node [v30,v35,v0,v1,v2,v3] (.node [v261,v0,v1,v2,v3,v4] (.node [v262,v0,v1,v2,v3,v4] .nil .nil) (.node [v263,v0,v1,v2,v3,v4] .nil .nil)) (.node [v30,v0,v1,v2,v8,v3] (.node [v30,v6,v1,v217,v3,v4] .nil .nil) .nil)) (.node [v264,v0,v1,v2,v3,v4] (.node [v265,v0,v1,v2,v3,v4] (.node [v266,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v32,v0,v225,v226,v3,v4] (.node [v32,v35,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v267,v268,v0,v1,v2,v4] (.node [v267,v35,v268,v0,v1,v2] (.node [v269,v56,v0,v1,v2,v3] (.node [v32,v0,v1,v2,v3,v4] .nil .nil) (.node [v269,v0,v1,v3,v18,v5] .nil .nil)) (.node [v267,v268,v0,v1,v2,v52] (.node [v267,v268,v0,v1,v2,v8] .nil .nil) .nil)) (.node [v267,v0,v1,v76,v2,v4] (.node [v267,v38,v0,v1,v2,v4] (.node [v267,v268,v0,v1,v2,v55] .nil .nil) .nil) (.node [v267,v0,v1,v2,v4,v77] (.node [v267,v0,v1,v2,v194,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrl : everyKey (rowOK 4 tree_4) tree_5lllrrl = true := by decide +kernel
def tree_5lllrrr : BinaryTree (List W) := (.node [v29,v35,v0,v1,v2,v3] (.node [v270,v0,v1,v2,v3,v24] (.node [v270,v0,v1,v2,v68,v3] (.node [v270,v47,v0,v1,v2,v3] (.node [v270,v271,v0,v1,v2,v3] .nil .nil) (.node [v270,v56,v0,v1,v2,v3] .nil .nil)) (.node [v270,v0,v1,v2,v3,v71] (.node [v270,v0,v1,v2,v3,v192] .nil .nil) .nil)) (.node [v272,v0,v1,v2,v3,v4] (.node [v272,v0,v1,v2,v8,v3] (.node [v270,v0,v1,v3,v18,v5] .nil .nil) .nil) (.node [v272,v0,v1,v3,v4,v18] (.node [v272,v0,v1,v8,v3,v18] .nil .nil) .nil))) (.node [v34,v57,v2,v3,v4,v155] (.node [v34,v35,v0,v1,v2,v3] (.node [v29,v0,v1,v2,v8,v3] (.node [v29,v0,v1,v227,v3,v228] .nil .nil) (.node [v29,v0,v1,v2,v3,v4] .nil .nil)) (.node [v34,v50,v0,v1,v2,v4] (.node [v34,v43,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v34,v0,v1,v2,v8,v3] (.node [v34,v0,v1,v61,v3,v4] (.node [v34,v67,v0,v1,v3,v4] .nil .nil) .nil) (.node [v34,v0,v1,v2,v3,v62] (.node [v34,v0,v1,v2,v58,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrr : everyKey (rowOK 4 tree_4) tree_5lllrrr = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := .node [v267,v0,v1,v2,v4,v25] tree_5lllrrl tree_5lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by
  change (_ && everyKey _ tree_5lllrrl && everyKey _ tree_5lllrrr) = true
  rw [ok_tree_5lllrrl, ok_tree_5lllrrr]
  decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v273,v0,v1,v2,v3,v4] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v13,v0,v1,v2,v150,v3] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrlll : BinaryTree (List W) := (.node [v274,v0,v1,v2,v3,v4] (.node [v33,v0,v1,v2,v8,v3] (.node [v33,v73,v1,v2,v3,v4] (.node [v33,v48,v0,v1,v2,v3] (.node [v33,v35,v0,v1,v2,v3] .nil .nil) (.node [v33,v74,v0,v2,v3,v4] .nil .nil)) (.node [v33,v0,v1,v89,v4,v229] (.node [v33,v0,v88,v2,v3,v4] .nil .nil) .nil)) (.node [v33,v82,v1,v2,v3,v4] (.node [v33,v0,v1,v2,v3,v4] (.node [v33,v0,v1,v2,v3,v78] .nil .nil) .nil) (.node [v275,v0,v1,v2,v3,v4] (.node [v276,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v277,v0,v1,v278,v3,v5] (.node [v279,v0,v1,v2,v3,v4] (.node [v280,v0,v1,v2,v3,v4] (.node [v281,v0,v1,v2,v3,v4] .nil .nil) (.node [v282,v0,v1,v2,v3,v4] .nil .nil)) (.node [v283,v0,v1,v2,v8,v5] (.node [v284,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v28,v0,v1,v11,v2,v3] (.node [v28,v66,v0,v1,v2,v5] (.node [v28,v66,v0,v1,v11,v2] .nil .nil) .nil) (.node [v285,v0,v286,v2,v3,v5] (.node [v28,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlll : everyKey (rowOK 4 tree_4) tree_5llrlll = true := by decide +kernel
def tree_5llrllr : BinaryTree (List W) := (.node [v200,v201,v0,v11,v2,v3] (.node [v185,v186,v1,v2,v3,v5] (.node [v185,v287,v1,v2,v3,v5] (.node [v288,v287,v1,v2,v3,v5] (.node [v288,v0,v1,v2,v95,v5] .nil .nil) (.node [v185,v0,v1,v2,v95,v5] .nil .nil)) (.node [v185,v186,v1,v11,v2,v3] (.node [v185,v289,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v290,v0,v1,v2,v3,v5] (.node [v291,v97,v1,v2,v3,v5] (.node [v185,v22,v1,v2,v3,v5] .nil .nil) .nil) (.node [v292,v0,v1,v2,v3,v5] (.node [v293,v0,v294,v2,v3,v5] .nil .nil) .nil))) (.node [v295,v0,v1,v2,v3,v5] (.node [v200,v0,v1,v3,v18,v5] (.node [v200,v296,v0,v2,v3,v5] (.node [v200,v201,v0,v2,v3,v5] .nil .nil) (.node [v200,v20,v0,v2,v3,v5] .nil .nil)) (.node [v200,v0,v297,v2,v3,v5] (.node [v200,v0,v294,v2,v3,v5] .nil .nil) .nil)) (.node [v298,v0,v1,v299,v3,v5] (.node [v300,v0,v1,v2,v3,v5] (.node [v301,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v302,v0,v1,v2,v4,v25] (.node [v302,v65,v0,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllr : everyKey (rowOK 4 tree_4) tree_5llrllr = true := by decide +kernel
def tree_5llrll : BinaryTree (List W) := .node [v288,v0,v1,v2,v8,v5] tree_5llrlll tree_5llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by
  change (_ && everyKey _ tree_5llrlll && everyKey _ tree_5llrllr) = true
  rw [ok_tree_5llrlll, ok_tree_5llrllr]
  decide +kernel
def tree_5llrlrl : BinaryTree (List W) := (.node [v35,v40,v204,v1,v2,v5] (.node [v198,v0,v1,v3,v78,v5] (.node [v198,v16,v0,v1,v3,v5] (.node [v198,v199,v0,v1,v3,v5] (.node [v198,v199,v0,v1,v68,v3] .nil .nil) (.node [v198,v199,v0,v1,v3,v72] .nil .nil)) (.node [v198,v0,v1,v75,v3,v5] (.node [v198,v0,v1,v299,v3,v5] .nil .nil) .nil)) (.node [v303,v0,v1,v2,v3,v304] (.node [v305,v0,v1,v11,v3,v4] (.node [v198,v0,v1,v3,v18,v5] .nil .nil) .nil) (.node [v306,v0,v1,v2,v3,v5] (.node [v306,v0,v1,v2,v58,v5] .nil .nil) .nil))) (.node [v35,v207,v208,v0,v1,v5] (.node [v35,v49,v0,v1,v2,v5] (.node [v35,v202,v0,v1,v11,v2] (.node [v35,v205,v206,v0,v2,v5] .nil .nil) (.node [v35,v202,v0,v1,v2,v5] .nil .nil)) (.node [v35,v307,v0,v1,v2,v5] (.node [v35,v308,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v35,v53,v0,v1,v8,v5] (.node [v35,v309,v0,v1,v2,v5] (.node [v35,v50,v0,v1,v2,v5] .nil .nil) .nil) (.node [v35,v19,v0,v1,v2,v5] (.node [v35,v53,v0,v1,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrl : everyKey (rowOK 4 tree_4) tree_5llrlrl = true := by decide +kernel
def tree_5llrlrr : BinaryTree (List W) := (.node [v35,v74,v0,v2,v3,v5] (.node [v35,v67,v0,v1,v3,v5] (.node [v35,v64,v209,v1,v3,v5] (.node [v35,v57,v2,v3,v5,v155] (.node [v35,v56,v0,v1,v2,v3] .nil .nil) (.node [v35,v64,v0,v1,v11,v3] .nil .nil)) (.node [v35,v63,v0,v1,v3,v5] (.node [v35,v210,v211,v0,v3,v5] .nil .nil) .nil)) (.node [v35,v6,v0,v1,v11,v3] (.node [v35,v66,v0,v1,v2,v5] (.node [v35,v66,v0,v1,v11,v2] .nil .nil) .nil) (.node [v35,v215,v216,v2,v3,v5] (.node [v35,v6,v1,v217,v3,v5] .nil .nil) .nil))) (.node [v35,v0,v310,v2,v3,v311] (.node [v35,v0,v225,v226,v3,v5] (.node [v35,v312,v1,v2,v3,v313] (.node [v35,v9,v1,v2,v220,v5] .nil .nil) (.node [v35,v73,v1,v2,v3,v5] .nil .nil)) (.node [v35,v0,v223,v2,v224,v5] (.node [v35,v0,v135,v1,v2,v3] .nil .nil) .nil)) (.node [v35,v0,v1,v89,v5,v229] (.node [v35,v0,v1,v86,v2,v3] (.node [v35,v0,v88,v2,v3,v5] .nil .nil) .nil) (.node [v35,v0,v1,v11,v2,v3] (.node [v35,v0,v1,v11,v2,v8] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrr : everyKey (rowOK 4 tree_4) tree_5llrlrr = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := .node [v35,v56,v0,v1,v2,v8] tree_5llrlrl tree_5llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by
  change (_ && everyKey _ tree_5llrlrl && everyKey _ tree_5llrlrr) = true
  rw [ok_tree_5llrlrl, ok_tree_5llrlrr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v198,v199,v0,v1,v11,v3] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrll : BinaryTree (List W) := (.node [v35,v0,v1,v2,v8,v42] (.node [v35,v0,v1,v2,v104,v3] (.node [v35,v0,v1,v61,v3,v5] (.node [v35,v0,v1,v76,v2,v3] (.node [v35,v0,v1,v11,v3,v128] .nil .nil) (.node [v35,v0,v1,v99,v3,v5] .nil .nil)) (.node [v35,v0,v1,v2,v68,v3] (.node [v35,v0,v1,v2,v314,v3] .nil .nil) .nil)) (.node [v35,v0,v1,v2,v161,v3] (.node [v35,v0,v1,v2,v151,v3] (.node [v35,v0,v1,v2,v143,v3] .nil .nil) .nil) (.node [v35,v0,v1,v2,v8,v5] (.node [v35,v0,v1,v2,v102,v3] .nil .nil) .nil))) (.node [v35,v0,v1,v2,v315,v5] (.node [v35,v0,v1,v2,v95,v5] (.node [v35,v0,v1,v2,v316,v5] (.node [v35,v0,v1,v2,v317,v5] .nil .nil) (.node [v35,v0,v1,v2,v318,v5] .nil .nil)) (.node [v35,v0,v1,v2,v319,v5] (.node [v35,v0,v1,v2,v320,v5] .nil .nil) .nil)) (.node [v35,v0,v1,v2,v58,v5] (.node [v35,v0,v1,v2,v321,v5] (.node [v35,v0,v1,v2,v322,v323] .nil .nil) .nil) (.node [v35,v0,v1,v2,v3,v324] (.node [v35,v0,v1,v2,v3,v325] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrll : everyKey (rowOK 4 tree_4) tree_5llrrll = true := by decide +kernel
def tree_5llrrlr : BinaryTree (List W) := (.node [v35,v0,v1,v2,v3,v92] (.node [v35,v0,v1,v2,v3,v326] (.node [v35,v0,v1,v2,v3,v5] (.node [v35,v0,v1,v2,v3,v59] (.node [v35,v0,v1,v2,v3,v327] .nil .nil) (.node [v35,v0,v1,v2,v3,v77] .nil .nil)) (.node [v35,v0,v1,v2,v3,v328] (.node [v35,v0,v1,v2,v3,v329] .nil .nil) .nil)) (.node [v35,v0,v1,v2,v3,v101] (.node [v35,v0,v1,v2,v3,v145] (.node [v35,v0,v1,v2,v3,v153] .nil .nil) .nil) (.node [v35,v0,v1,v2,v3,v81] (.node [v35,v0,v1,v2,v3,v72] .nil .nil) .nil))) (.node [v35,v0,v1,v2,v5,v25] (.node [v35,v0,v1,v2,v330,v5] (.node [v35,v0,v1,v2,v3,v42] (.node [v35,v0,v1,v2,v3,v141] .nil .nil) (.node [v35,v0,v1,v2,v331,v5] .nil .nil)) (.node [v35,v0,v1,v2,v332,v5] (.node [v35,v0,v1,v2,v333,v5] .nil .nil) .nil)) (.node [v35,v82,v1,v2,v3,v5] (.node [v35,v0,v1,v3,v18,v5] (.node [v35,v0,v1,v8,v18,v5] .nil .nil) .nil) (.node [v334,v0,v1,v2,v3,v5] (.node [v335,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrlr : everyKey (rowOK 4 tree_4) tree_5llrrlr = true := by decide +kernel
def tree_5llrrl : BinaryTree (List W) := .node [v35,v0,v1,v2,v3,v71] tree_5llrrll tree_5llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by
  change (_ && everyKey _ tree_5llrrll && everyKey _ tree_5llrrlr) = true
  rw [ok_tree_5llrrll, ok_tree_5llrrlr]
  decide +kernel
def tree_5llrrrl : BinaryTree (List W) := (.node [v336,v0,v1,v2,v3,v5] (.node [v337,v0,v1,v2,v3,v5] (.node [v203,v0,v1,v2,v3,v5] (.node [v338,v0,v1,v2,v3,v5] (.node [v339,v0,v1,v2,v3,v5] .nil .nil) (.node [v340,v0,v1,v2,v3,v5] .nil .nil)) (.node [v341,v0,v1,v2,v3,v5] (.node [v342,v0,v1,v2,v8,v5] .nil .nil) .nil)) (.node [v343,v0,v1,v2,v3,v5] (.node [v344,v0,v1,v2,v3,v5] (.node [v345,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v346,v0,v1,v2,v3,v5] (.node [v347,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v348,v0,v1,v2,v3,v5] (.node [v45,v0,v1,v11,v2,v3] (.node [v349,v0,v1,v2,v3,v5] (.node [v350,v0,v1,v2,v3,v5] .nil .nil) (.node [v45,v9,v1,v2,v220,v5] .nil .nil)) (.node [v351,v0,v1,v2,v3,v5] (.node [v45,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v44,v0,v1,v11,v2,v3] (.node [v44,v0,v223,v2,v224,v5] (.node [v352,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v271,v47,v0,v1,v2,v3] (.node [v44,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrl : everyKey (rowOK 4 tree_4) tree_5llrrrl = true := by decide +kernel
def tree_5llrrrr : BinaryTree (List W) := (.node [v43,v50,v0,v1,v2,v5] (.node [v353,v0,v1,v11,v2,v25] (.node [v271,v0,v1,v2,v3,v42] (.node [v271,v0,v1,v2,v3,v51] (.node [v271,v0,v1,v2,v52,v3] .nil .nil) (.node [v271,v0,v1,v2,v3,v304] .nil .nil)) (.node [v353,v0,v1,v11,v2,v3] (.node [v271,v0,v1,v2,v4,v25] .nil .nil) .nil)) (.node [v46,v0,v1,v11,v2,v3] (.node [v353,v0,v1,v2,v5,v25] (.node [v353,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v46,v0,v1,v2,v3,v5] (.node [v46,v0,v1,v2,v322,v323] .nil .nil) .nil))) (.node [v43,v0,v1,v2,v3,v59] (.node [v43,v0,v1,v11,v2,v3] (.node [v43,v67,v0,v1,v3,v5] (.node [v43,v57,v2,v3,v5,v155] .nil .nil) .nil) (.node [v43,v0,v1,v2,v58,v5] (.node [v43,v0,v1,v61,v3,v5] .nil .nil) .nil)) (.node [v48,v73,v1,v2,v3,v5] (.node [v48,v74,v0,v2,v3,v5] (.node [v43,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v48,v0,v1,v89,v5,v229] (.node [v48,v0,v88,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrr : everyKey (rowOK 4 tree_4) tree_5llrrrr = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := .node [v271,v65,v0,v1,v2,v3] tree_5llrrrl tree_5llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by
  change (_ && everyKey _ tree_5llrrrl && everyKey _ tree_5llrrrr) = true
  rw [ok_tree_5llrrrl, ok_tree_5llrrrr]
  decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v354,v0,v1,v2,v3,v5] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v35,v0,v1,v11,v2,v25] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v34,v0,v1,v2,v3,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrllll : BinaryTree (List W) := (.node [v47,v0,v1,v2,v3,v355] (.node [v356,v0,v1,v2,v3,v5] (.node [v357,v0,v1,v2,v3,v5] (.node [v48,v0,v1,v2,v3,v5] (.node [v48,v0,v1,v2,v3,v77] .nil .nil) (.node [v48,v82,v1,v2,v3,v5] .nil .nil)) (.node [v358,v0,v1,v2,v3,v5] (.node [v359,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v360,v0,v1,v2,v3,v5] (.node [v361,v0,v1,v2,v3,v5] (.node [v362,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3] (.node [v363,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v40,v9,v1,v2,v8,v5] (.node [v364,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v3,v5] (.node [v47,v0,v1,v2,v3,v4] .nil .nil) (.node [v47,v0,v1,v2,v3,v365] .nil .nil)) (.node [v40,v56,v0,v1,v2,v8] (.node [v40,v53,v0,v1,v8,v5] .nil .nil) .nil)) (.node [v40,v0,v1,v2,v8,v42] (.node [v40,v0,v1,v2,v8,v5] (.node [v40,v0,v1,v11,v2,v8] .nil .nil) .nil) (.node [v40,v0,v1,v2,v137,v5] (.node [v40,v0,v1,v2,v87,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllll : everyKey (rowOK 4 tree_4) tree_5lrllll = true := by decide +kernel
def tree_5lrlllr : BinaryTree (List W) := (.node [v366,v0,v1,v2,v3,v5] (.node [v40,v204,v1,v2,v4,v5] (.node [v40,v204,v1,v11,v2,v4] (.node [v40,v367,v1,v2,v4,v5] (.node [v40,v0,v1,v8,v18,v5] .nil .nil) (.node [v40,v368,v1,v2,v4,v5] .nil .nil)) (.node [v40,v204,v1,v2,v138,v5] (.node [v40,v204,v1,v2,v8,v5] .nil .nil) .nil)) (.node [v369,v9,v1,v2,v8,v5] (.node [v40,v27,v1,v2,v4,v5] (.node [v40,v204,v1,v2,v140,v5] .nil .nil) .nil) (.node [v369,v186,v1,v2,v3,v5] (.node [v369,v370,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v205,v206,v0,v2,v93,v5] (.node [v205,v206,v0,v2,v87,v5] (.node [v205,v206,v0,v11,v2,v4] (.node [v205,v206,v0,v86,v2,v4] .nil .nil) (.node [v205,v206,v0,v2,v8,v5] .nil .nil)) (.node [v205,v206,v0,v2,v4,v92] (.node [v205,v206,v0,v2,v4,v5] .nil .nil) .nil)) (.node [v371,v372,v0,v2,v3,v5] (.node [v205,v0,v373,v2,v4,v5] (.node [v205,v15,v0,v2,v4,v5] .nil .nil) .nil) (.node [v371,v0,v1,v3,v18,v5] (.node [v371,v201,v0,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllr : everyKey (rowOK 4 tree_4) tree_5lrlllr = true := by decide +kernel
def tree_5lrlll : BinaryTree (List W) := .node [v40,v0,v1,v2,v90,v5] tree_5lrllll tree_5lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by
  change (_ && everyKey _ tree_5lrllll && everyKey _ tree_5lrlllr) = true
  rw [ok_tree_5lrllll, ok_tree_5lrlllr]
  decide +kernel
def tree_5lrllrl : BinaryTree (List W) := (.node [v268,v374,v0,v1,v2,v4] (.node [v49,v0,v1,v2,v4,v5] (.node [v49,v221,v1,v2,v222,v5] (.node [v202,v0,v1,v2,v140,v5] (.node [v202,v19,v0,v1,v2,v5] .nil .nil) (.node [v375,v0,v1,v2,v4,v5] .nil .nil)) (.node [v49,v0,v1,v2,v8,v5] (.node [v49,v0,v1,v11,v2,v4] .nil .nil) .nil)) (.node [v376,v0,v1,v2,v3,v24] (.node [v376,v66,v0,v1,v2,v4] (.node [v49,v0,v1,v2,v140,v5] .nil .nil) .nil) (.node [v268,v66,v0,v1,v2,v4] (.node [v268,v38,v0,v1,v2,v4] .nil .nil) .nil))) (.node [v207,v208,v0,v1,v8,v5] (.node [v268,v0,v1,v2,v3,v24] (.node [v268,v0,v1,v99,v3,v4] (.node [v268,v377,v0,v1,v2,v4] .nil .nil) (.node [v268,v0,v1,v2,v317,v4] .nil .nil)) (.node [v207,v208,v0,v1,v76,v4] (.node [v207,v208,v0,v1,v11,v4] .nil .nil) .nil)) (.node [v207,v208,v0,v1,v4,v81] (.node [v207,v208,v0,v1,v4,v5] (.node [v207,v208,v0,v1,v75,v5] .nil .nil) .nil) (.node [v207,v21,v0,v1,v4,v5] (.node [v207,v208,v0,v1,v80,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrl : everyKey (rowOK 4 tree_4) tree_5lrllrl = true := by decide +kernel
def tree_5lrllrr : BinaryTree (List W) := (.node [v50,v0,v1,v2,v378,v5] (.node [v50,v0,v1,v61,v4,v5] (.node [v50,v57,v2,v4,v5,v155] (.node [v379,v0,v1,v2,v8,v5] (.node [v380,v0,v1,v2,v8,v5] .nil .nil) (.node [v381,v0,v1,v2,v8,v5] .nil .nil)) (.node [v50,v0,v1,v11,v2,v4] (.node [v50,v67,v0,v1,v4,v5] .nil .nil) .nil)) (.node [v50,v0,v1,v2,v62,v5] (.node [v50,v0,v1,v2,v382,v5] (.node [v50,v0,v1,v2,v8,v5] .nil .nil) .nil) (.node [v50,v0,v1,v2,v4,v5] (.node [v50,v0,v1,v2,v4,v59] .nil .nil) .nil))) (.node [v38,v0,v1,v2,v322,v4] (.node [v383,v0,v1,v2,v4,v5] (.node [v384,v0,v1,v2,v4,v5] (.node [v385,v0,v1,v2,v4,v5] .nil .nil) (.node [v386,v0,v1,v2,v4,v5] .nil .nil)) (.node [v387,v0,v1,v11,v3,v4] (.node [v388,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v38,v0,v1,v2,v4,v5] (.node [v38,v0,v1,v2,v4] (.node [v38,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v389,v0,v1,v2,v95,v4] (.node [v38,v0,v1,v2,v4,v323] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrr : everyKey (rowOK 4 tree_4) tree_5lrllrr = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := .node [v207,v0,v1,v316,v4,v5] tree_5lrllrl tree_5lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by
  change (_ && everyKey _ tree_5lrllrl && everyKey _ tree_5lrllrr) = true
  rw [ok_tree_5lrllrl, ok_tree_5lrllrr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v390,v0,v1,v2,v3,v5] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrll : BinaryTree (List W) := (.node [v53,v0,v1,v11,v3,v4] (.node [v53,v56,v0,v1,v8,v3] (.node [v391,v0,v1,v2,v8,v3] (.node [v391,v53,v0,v1,v8,v3] (.node [v392,v0,v1,v2,v3,v4] .nil .nil) (.node [v391,v53,v0,v1,v3,v4] .nil .nil)) (.node [v393,v0,v1,v2,v3,v4] (.node [v391,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v53,v199,v0,v1,v3,v5] (.node [v53,v394,v0,v1,v3,v5] (.node [v53,v56,v0,v1,v3,v4] .nil .nil) .nil) (.node [v53,v0,v1,v11,v8,v3] (.node [v53,v9,v0,v1,v8,v5] .nil .nil) .nil))) (.node [v53,v0,v1,v3,v18,v5] (.node [v53,v0,v1,v75,v3,v5] (.node [v53,v0,v1,v8,v3,v42] (.node [v53,v0,v1,v8,v3,v5] .nil .nil) (.node [v53,v0,v1,v8,v126,v5] .nil .nil)) (.node [v53,v0,v1,v3,v4,v42] (.node [v53,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v395,v0,v1,v3,v4,v5] (.node [v395,v0,v1,v8,v3,v5] (.node [v53,v0,v1,v3,v228,v5] .nil .nil) .nil) (.node [v19,v0,v1,v2,v3,v5] (.node [v19,v0,v1,v2,v8,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrll : everyKey (rowOK 4 tree_4) tree_5lrlrll = true := by decide +kernel
def tree_5lrlrlr : BinaryTree (List W) := (.node [v56,v0,v1,v3,v4,v18] (.node [v56,v0,v1,v2,v8,v126] (.node [v396,v0,v1,v2,v3,v4] (.node [v19,v0,v1,v2,v5] (.node [v19,v0,v1,v2,v126,v5] .nil .nil) (.node [v396,v0,v1,v2,v75,v3] .nil .nil)) (.node [v56,v0,v1,v2,v8,v3] (.node [v56,v9,v0,v1,v2,v8] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v3,v42] (.node [v56,v0,v1,v2,v3,v4] (.node [v56,v0,v1,v2,v52,v3] .nil .nil) .nil) (.node [v56,v0,v1,v8,v3,v18] (.node [v56,v0,v1,v2,v3,v365] .nil .nil) .nil))) (.node [v57,v61,v3,v4,v5,v155] (.node [v397,v0,v1,v2,v3,v5] (.node [v398,v0,v1,v2,v3,v5] (.node [v399,v0,v1,v2,v3,v5] .nil .nil) (.node [v400,v0,v1,v2,v3,v5] .nil .nil)) (.node [v57,v11,v2,v3,v4,v155] (.node [v57,v67,v3,v4,v5,v155] .nil .nil) .nil)) (.node [v57,v2,v14,v3,v4,v5] (.node [v57,v2,v151,v3,v4,v155] (.node [v57,v2,v150,v3,v5,v155] .nil .nil) .nil) (.node [v57,v2,v58,v4,v5,v155] (.node [v57,v2,v8,v3,v5,v155] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlr : everyKey (rowOK 4 tree_4) tree_5lrlrlr = true := by decide +kernel
def tree_5lrlrl : BinaryTree (List W) := .node [v19,v0,v1,v2,v4,v5] tree_5lrlrll tree_5lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by
  change (_ && everyKey _ tree_5lrlrll && everyKey _ tree_5lrlrlr) = true
  rw [ok_tree_5lrlrll, ok_tree_5lrlrlr]
  decide +kernel
def tree_5lrlrrl : BinaryTree (List W) := (.node [v64,v6,v1,v11,v3,v4] (.node [v401,v0,v1,v2,v3,v4] (.node [v57,v2,v3,v156,v5,v155] (.node [v57,v2,v3,v4,v5,v155] (.node [v57,v2,v3,v4,v59,v155] .nil .nil) (.node [v57,v2,v3,v4,v153,v155] .nil .nil)) (.node [v402,v184,v0,v2,v3,v4] (.node [v403,v165,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v404,v0,v1,v2,v3,v5] (.node [v405,v201,v0,v2,v3,v5] (.node [v406,v186,v1,v2,v3,v5] .nil .nil) .nil) (.node [v64,v66,v0,v1,v11,v4] (.node [v64,v65,v0,v1,v11,v3] .nil .nil) .nil))) (.node [v64,v0,v1,v85,v3,v4] (.node [v64,v0,v1,v11,v4,v25] (.node [v64,v0,v1,v11,v3,v4] (.node [v64,v0,v1,v11,v8,v3] .nil .nil) (.node [v64,v0,v1,v11,v3,v24] .nil .nil)) (.node [v64,v0,v1,v161,v3,v4] (.node [v64,v0,v1,v104,v3,v4] .nil .nil) .nil)) (.node [v64,v209,v1,v11,v3,v4] (.node [v64,v407,v1,v3,v4,v5] (.node [v64,v408,v1,v3,v4,v5] .nil .nil) .nil) (.node [v64,v209,v1,v8,v3,v5] (.node [v64,v209,v1,v143,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrl : everyKey (rowOK 4 tree_4) tree_5lrlrrl = true := by decide +kernel
def tree_5lrlrrr : BinaryTree (List W) := (.node [v210,v211,v0,v3,v107,v5] (.node [v210,v211,v0,v103,v3,v5] (.node [v409,v410,v1,v2,v3,v4] (.node [v64,v26,v1,v3,v4,v5] (.node [v64,v209,v1,v3,v4,v145] .nil .nil) (.node [v409,v6,v1,v11,v3,v4] .nil .nil)) (.node [v411,v0,v1,v2,v3,v4] (.node [v409,v165,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v210,v211,v0,v8,v3,v5] (.node [v210,v211,v0,v104,v3,v4] (.node [v210,v211,v0,v11,v3,v4] .nil .nil) .nil) (.node [v210,v211,v0,v3,v4,v101] (.node [v210,v211,v0,v3,v4,v5] .nil .nil) .nil))) (.node [v412,v0,v1,v2,v3,v4] (.node [v413,v414,v0,v2,v3,v4] (.node [v210,v0,v415,v3,v4,v5] (.node [v210,v0,v23,v3,v4,v5] .nil .nil) .nil) (.node [v413,v0,v1,v2,v4,v25] (.node [v413,v184,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v199,v416,v0,v1,v3,v5] (.node [v199,v16,v0,v1,v3,v5] (.node [v394,v0,v1,v2,v3,v42] .nil .nil) .nil) (.node [v199,v0,v1,v230,v3,v5] (.node [v199,v417,v0,v1,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrr : everyKey (rowOK 4 tree_4) tree_5lrlrrr = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := .node [v64,v209,v1,v3,v4,v5] tree_5lrlrrl tree_5lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by
  change (_ && everyKey _ tree_5lrlrrl && everyKey _ tree_5lrlrrr) = true
  rw [ok_tree_5lrlrrl, ok_tree_5lrlrrr]
  decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v57,v2,v3,v62,v5,v155] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v389,v0,v1,v2,v3,v4] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrlll : BinaryTree (List W) := (.node [v65,v66,v0,v1,v2,v5] (.node [v418,v0,v1,v11,v2,v3] (.node [v419,v0,v1,v2,v3,v5] (.node [v420,v0,v1,v99,v3,v5] (.node [v199,v0,v1,v2,v3,v42] .nil .nil) (.node [v420,v0,v1,v2,v3,v5] .nil .nil)) (.node [v418,v66,v0,v1,v2,v5] (.node [v418,v66,v0,v1,v11,v2] .nil .nil) .nil)) (.node [v421,v0,v1,v76,v2,v3] (.node [v422,v0,v1,v2,v3,v5] (.node [v418,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v65,v66,v0,v1,v11,v2] (.node [v421,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v65,v0,v1,v2,v3,v5] (.node [v65,v0,v1,v11,v3,v128] (.node [v65,v0,v1,v11,v2,v3] (.node [v65,v6,v0,v1,v11,v3] .nil .nil) (.node [v65,v0,v1,v11,v2,v25] .nil .nil)) (.node [v65,v0,v1,v2,v3,v24] (.node [v65,v0,v1,v2,v68,v3] .nil .nil) .nil)) (.node [v423,v0,v1,v2,v3,v4] (.node [v65,v0,v1,v2,v5,v25] (.node [v65,v0,v1,v2,v3,v365] .nil .nil) .nil) (.node [v197,v0,v1,v3,v4,v145] (.node [v197,v36,v0,v1,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlll : everyKey (rowOK 4 tree_4) tree_5lrrlll = true := by decide +kernel
def tree_5lrrllr : BinaryTree (List W) := (.node [v67,v0,v1,v58,v4,v5] (.node [v208,v0,v1,v232,v4,v5] (.node [v63,v0,v1,v3,v4,v5] (.node [v63,v0,v1,v11,v3,v4] (.node [v63,v312,v1,v3,v4,v313] .nil .nil) (.node [v63,v0,v1,v8,v3,v5] .nil .nil)) (.node [v208,v21,v0,v1,v4,v5] (.node [v63,v0,v1,v3,v4,v145] .nil .nil) .nil)) (.node [v67,v0,v1,v11,v3,v4] (.node [v424,v0,v1,v11,v3,v4] (.node [v425,v0,v1,v11,v3,v4] .nil .nil) .nil) (.node [v67,v0,v1,v8,v3,v5] (.node [v67,v0,v1,v426,v3,v4] .nil .nil) .nil))) (.node [v427,v0,v1,v3,v4,v5] (.node [v67,v0,v1,v3,v4,v428] (.node [v67,v0,v1,v3,v4,v59] (.node [v67,v0,v1,v3,v62,v5] .nil .nil) (.node [v67,v0,v1,v3,v4,v5] .nil .nil)) (.node [v429,v0,v1,v3,v4,v5] (.node [v430,v0,v1,v11,v3,v4] .nil .nil) .nil)) (.node [v431,v0,v1,v3,v4,v5] (.node [v432,v0,v1,v3,v4,v5] (.node [v433,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v4] (.node [v36,v0,v1,v11,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllr : everyKey (rowOK 4 tree_4) tree_5lrrllr = true := by decide +kernel
def tree_5lrrll : BinaryTree (List W) := .node [v434,v0,v1,v3,v4,v5] tree_5lrrlll tree_5lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by
  change (_ && everyKey _ tree_5lrrlll && everyKey _ tree_5lrrllr) = true
  rw [ok_tree_5lrrlll, ok_tree_5lrrllr]
  decide +kernel
def tree_5lrrlrl : BinaryTree (List W) := (.node [v66,v0,v1,v2,v24,v5] (.node [v66,v0,v1,v11,v4,v128] (.node [v66,v0,v1,v11,v2,v8] (.node [v36,v0,v1,v3,v4,v128] (.node [v36,v0,v1,v3,v4,v5] .nil .nil) (.node [v66,v6,v0,v1,v11,v4] .nil .nil)) (.node [v66,v0,v1,v11,v2,v24] (.node [v66,v0,v1,v11,v2,v4] .nil .nil) .nil)) (.node [v66,v0,v1,v2,v4,v5] (.node [v66,v0,v1,v2,v8,v5] (.node [v66,v0,v1,v76,v2,v4] .nil .nil) .nil) (.node [v66,v0,v1,v2,v4,v323] (.node [v66,v0,v1,v2,v4,v25] .nil .nil) .nil))) (.node [v16,v0,v1,v3,v5] (.node [v16,v0,v1,v2,v3,v5] (.node [v435,v0,v1,v2,v3,v4] (.node [v436,v0,v1,v2,v3,v4] .nil .nil) (.node [v16,v0,v1,v227,v3,v5] .nil .nil)) (.node [v16,v0,v1,v3,v228,v5] (.node [v16,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v437,v0,v1,v2,v4,v5] (.node [v437,v0,v1,v11,v2,v4] (.node [v438,v0,v1,v2,v8,v5] .nil .nil) .nil) (.node [v439,v0,v1,v2,v3,v5] (.node [v439,v0,v1,v11,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrl : everyKey (rowOK 4 tree_4) tree_5lrrlrl = true := by decide +kernel
def tree_5lrrlrr : BinaryTree (List W) := (.node [v440,v0,v1,v11,v3,v4] (.node [v441,v0,v1,v2,v3,v4] (.node [v21,v0,v1,v4,v5,v229] (.node [v21,v0,v1,v3,v4,v5] (.node [v21,v0,v1,v2,v4,v5] .nil .nil) (.node [v21,v0,v1,v4,v5] .nil .nil)) (.node [v442,v0,v1,v2,v3,v4] (.node [v442,v0,v1,v2,v8,v3] .nil .nil) .nil)) (.node [v443,v0,v1,v2,v3,v5] (.node [v444,v0,v1,v2,v3,v5] (.node [v445,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v211,v0,v446,v3,v4,v5] (.node [v211,v0,v23,v3,v4,v5] .nil .nil) .nil))) (.node [v6,v0,v1,v11,v3,v4] (.node [v6,v9,v1,v2,v8,v5] (.node [v447,v1,v2,v84,v3,v4] (.node [v448,v0,v1,v2,v3,v5] .nil .nil) (.node [v6,v9,v1,v11,v3,v4] .nil .nil)) (.node [v6,v0,v1,v11,v8,v3] (.node [v6,v0,v1,v139,v11,v3] .nil .nil) .nil)) (.node [v6,v0,v1,v11,v4,v25] (.node [v6,v0,v1,v11,v3,v24] (.node [v6,v0,v1,v11,v3,v144] .nil .nil) .nil) (.node [v6,v0,v1,v161,v3,v4] (.node [v6,v0,v1,v104,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrr : everyKey (rowOK 4 tree_4) tree_5lrrlrr = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := .node [v21,v0,v1,v89,v4,v5] tree_5lrrlrl tree_5lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by
  change (_ && everyKey _ tree_5lrrlrl && everyKey _ tree_5lrrlrr) = true
  rw [ok_tree_5lrrlrl, ok_tree_5lrrlrr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v36,v0,v1,v3,v4] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrll : BinaryTree (List W) := (.node [v449,v0,v1,v11,v3,v4] (.node [v6,v1,v450,v3,v4,v5] (.node [v6,v1,v11,v217,v3,v4] (.node [v6,v1,v139,v217,v3,v5] (.node [v6,v26,v1,v3,v4,v5] .nil .nil) (.node [v6,v1,v11,v84,v3,v4] .nil .nil)) (.node [v6,v1,v84,v3,v4,v5] (.node [v6,v1,v161,v217,v3,v4] .nil .nil) .nil)) (.node [v6,v1,v217,v3,v4,v5] (.node [v6,v1,v217,v8,v3,v5] (.node [v6,v1,v451,v3,v4,v5] .nil .nil) .nil) (.node [v452,v0,v1,v11,v3,v4] (.node [v6,v1,v217,v3,v144,v5] .nil .nil) .nil))) (.node [v453,v0,v1,v3,v4,v5] (.node [v454,v0,v1,v11,v3,v4] (.node [v417,v0,v1,v11,v3,v4] (.node [v455,v186,v1,v2,v3,v5] .nil .nil) (.node [v456,v0,v1,v2,v3,v5] .nil .nil)) (.node [v453,v0,v1,v8,v3,v5] (.node [v457,v0,v1,v11,v3,v4] .nil .nil) .nil)) (.node [v206,v15,v0,v2,v4,v5] (.node [v458,v0,v1,v3,v4,v5] (.node [v458,v0,v1,v8,v3,v5] .nil .nil) .nil) (.node [v459,v0,v1,v2,v3,v4] (.node [v206,v0,v2,v460,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrll : everyKey (rowOK 4 tree_4) tree_5lrrrll = true := by decide +kernel
def tree_5lrrrlr : BinaryTree (List W) := (.node [v74,v0,v2,v3,v78,v5] (.node [v215,v216,v2,v3,v4,v5] (.node [v184,v0,v1,v99,v3,v4] (.node [v201,v0,v1,v2,v95,v5] (.node [v201,v20,v0,v2,v3,v5] .nil .nil) (.node [v184,v39,v0,v2,v3,v4] .nil .nil)) (.node [v215,v216,v2,v8,v3,v5] (.node [v215,v216,v11,v2,v3,v4] .nil .nil) .nil)) (.node [v74,v0,v89,v4,v5,v229] (.node [v74,v73,v2,v3,v4,v5] (.node [v215,v2,v14,v3,v4,v5] .nil .nil) .nil) (.node [v74,v0,v2,v8,v3,v5] (.node [v74,v0,v11,v2,v3,v4] .nil .nil) .nil))) (.node [v461,v0,v2,v3,v4,v5] (.node [v462,v0,v2,v3,v4,v5] (.node [v74,v0,v2,v3,v4,v5] (.node [v74,v0,v2,v3,v4,v77] .nil .nil) (.node [v74,v82,v2,v3,v4,v5] .nil .nil)) (.node [v463,v0,v2,v3,v4,v5] (.node [v464,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v39,v0,v2,v3,v4] (.node [v39,v0,v1,v2,v3,v4] (.node [v39,v0,v310,v2,v3,v4] .nil .nil) .nil) (.node [v39,v0,v2,v3,v4,v311] (.node [v39,v0,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrlr : everyKey (rowOK 4 tree_4) tree_5lrrrlr = true := by decide +kernel
def tree_5lrrrl : BinaryTree (List W) := .node [v465,v0,v1,v2,v8,v5] tree_5lrrrll tree_5lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by
  change (_ && everyKey _ tree_5lrrrll && everyKey _ tree_5lrrrlr) = true
  rw [ok_tree_5lrrrll, ok_tree_5lrrrlr]
  decide +kernel
def tree_5lrrrrl : BinaryTree (List W) := (.node [v15,v0,v2,v4,v5] (.node [v466,v1,v2,v8,v3,v5] (.node [v20,v0,v2,v3,v219,v5] (.node [v20,v0,v1,v2,v3,v5] (.node [v20,v0,v218,v2,v3,v5] .nil .nil) (.node [v20,v0,v2,v3,v4,v5] .nil .nil)) (.node [v467,v1,v2,v3,v4,v5] (.node [v20,v0,v2,v3,v5] .nil .nil) .nil)) (.node [v15,v0,v1,v2,v4,v5] (.node [v15,v0,v223,v2,v4,v5] (.node [v466,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v15,v0,v2,v224,v4,v5] (.node [v15,v0,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v9,v0,v1,v2,v8,v141] (.node [v9,v0,v135,v1,v2,v8] (.node [v468,v0,v1,v2,v3,v4] (.node [v468,v0,v1,v2,v8,v3] .nil .nil) (.node [v469,v1,v2,v3,v96,v5] .nil .nil)) (.node [v9,v0,v1,v2,v8,v5] (.node [v9,v0,v1,v11,v2,v8] .nil .nil) .nil)) (.node [v9,v0,v1,v2,v137,v5] (.node [v9,v0,v1,v2,v87,v5] (.node [v9,v0,v1,v2,v8,v42] .nil .nil) .nil) (.node [v9,v209,v1,v2,v8,v5] (.node [v9,v0,v1,v8,v18,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrrl = true := by decide +kernel
def tree_5lrrrrr : BinaryTree (List W) := (.node [v470,v0,v1,v2,v3,v4] (.node [v9,v1,v2,v471,v4,v5] (.node [v9,v1,v2,v8,v220,v5] (.node [v9,v1,v11,v2,v220,v4] (.node [v9,v135,v1,v2,v220,v4] .nil .nil) (.node [v9,v1,v2,v8,v96,v5] .nil .nil)) (.node [v9,v1,v2,v96,v4,v5] (.node [v9,v1,v2,v137,v220,v5] .nil .nil) .nil)) (.node [v9,v1,v2,v220,v4,v141] (.node [v9,v1,v2,v220,v4,v5] (.node [v9,v1,v2,v472,v4,v5] .nil .nil) .nil) (.node [v473,v165,v1,v2,v3,v4] (.node [v474,v0,v1,v2,v8,v5] .nil .nil) .nil))) (.node [v221,v0,v1,v2,v95,v5] (.node [v475,v1,v2,v3,v4,v5] (.node [v476,v0,v1,v2,v8,v5] (.node [v377,v0,v1,v2,v8,v5] .nil .nil) .nil) (.node [v477,v1,v2,v3,v4,v5] (.node [v477,v1,v11,v2,v3,v4] .nil .nil) .nil)) (.node [v221,v1,v2,v95,v222,v5] (.node [v221,v1,v11,v2,v3,v222] (.node [v221,v22,v1,v2,v3,v5] .nil .nil) .nil) (.node [v221,v1,v2,v3,v478,v5] (.node [v221,v1,v2,v3,v96,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrrr = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := .node [v9,v27,v1,v2,v4,v5] tree_5lrrrrl tree_5lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by
  change (_ && everyKey _ tree_5lrrrrl && everyKey _ tree_5lrrrrr) = true
  rw [ok_tree_5lrrrrl, ok_tree_5lrrrrr]
  decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v479,v1,v2,v3,v4,v5] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v6,v204,v1,v11,v3,v4] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v199,v0,v1,v2,v95,v5] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v48,v0,v1,v11,v2,v3] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rlllll : BinaryTree (List W) := (.node [v480,v1,v2,v3,v4,v313] (.node [v312,v41,v1,v2,v3,v4] (.node [v94,v1,v2,v3,v222,v5] (.node [v97,v1,v2,v3,v222,v5] (.node [v97,v0,v1,v2,v8,v5] .nil .nil) (.node [v481,v1,v2,v3,v222,v5] .nil .nil)) (.node [v312,v0,v1,v99,v3,v4] (.node [v482,v0,v1,v2,v8,v5] .nil .nil) .nil)) (.node [v312,v1,v2,v8,v3,v313] (.node [v312,v1,v2,v84,v3,v4] (.node [v312,v1,v99,v3,v4,v313] .nil .nil) .nil) (.node [v312,v1,v2,v3,v4,v313] (.node [v312,v1,v2,v3,v4,v483] .nil .nil) .nil))) (.node [v73,v1,v11,v2,v3,v4] (.node [v98,v1,v2,v3,v4,v313] (.node [v100,v1,v2,v3,v4,v313] (.node [v100,v0,v1,v11,v3,v4] .nil .nil) (.node [v484,v0,v1,v11,v3,v4] .nil .nil)) (.node [v73,v1,v89,v4,v5,v229] (.node [v73,v88,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v73,v1,v2,v3,v4,v77] (.node [v73,v1,v2,v3,v78,v5] (.node [v73,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v485,v1,v2,v3,v4,v5] (.node [v73,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllll : everyKey (rowOK 4 tree_4) tree_5rlllll = true := by decide +kernel
def tree_5rllllr : BinaryTree (List W) := (.node [v0,v23,v2,v3,v4,v5] (.node [v0,v486,v1,v2,v3,v4] (.node [v487,v1,v2,v3,v4,v5] (.node [v488,v1,v2,v3,v4,v5] (.node [v489,v1,v2,v3,v4,v5] .nil .nil) (.node [v490,v1,v2,v3,v4,v5] .nil .nil)) (.node [v491,v1,v2,v3,v4,v5] (.node [v492,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v493,v1,v2,v3,v4] (.node [v0,v493,v1,v2,v8,v3] (.node [v0,v494,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v23,v1,v3,v4,v5] (.node [v0,v23,v225,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v495,v1,v11,v2,v4] (.node [v0,v496,v1,v2,v8,v5] (.node [v0,v23,v3,v4,v5] (.node [v0,v23,v226,v3,v4,v5] .nil .nil) (.node [v0,v497,v1,v2,v8,v5] .nil .nil)) (.node [v0,v498,v1,v2,v4,v5] (.node [v0,v498,v1,v11,v2,v4] .nil .nil) .nil)) (.node [v0,v499,v1,v2,v3,v5] (.node [v0,v499,v1,v11,v2,v3] (.node [v0,v495,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v500,v1,v2,v3,v5] (.node [v0,v500,v1,v11,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllr : everyKey (rowOK 4 tree_4) tree_5rllllr = true := by decide +kernel
def tree_5rllll : BinaryTree (List W) := .node [v501,v1,v2,v3,v4,v5] tree_5rlllll tree_5rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by
  change (_ && everyKey _ tree_5rlllll && everyKey _ tree_5rllllr) = true
  rw [ok_tree_5rlllll, ok_tree_5rllllr]
  decide +kernel
def tree_5rlllrl : BinaryTree (List W) := (.node [v0,v502,v1,v2,v3,v4] (.node [v0,v225,v503,v3,v4,v5] (.node [v0,v225,v11,v226,v3,v4] (.node [v0,v504,v1,v2,v4,v25] (.node [v0,v505,v1,v11,v3,v4] .nil .nil) (.node [v0,v504,v2,v152,v3,v4] .nil .nil)) (.node [v0,v225,v506,v3,v4,v5] (.node [v0,v225,v102,v226,v3,v4] .nil .nil) .nil)) (.node [v0,v507,v1,v11,v3,v4] (.node [v0,v225,v226,v3,v4,v5] (.node [v0,v225,v226,v8,v3,v5] .nil .nil) .nil) (.node [v0,v508,v1,v2,v3,v4] (.node [v0,v509,v1,v11,v3,v4] .nil .nil) .nil))) (.node [v0,v370,v1,v3,v18,v5] (.node [v0,v510,v1,v3,v4,v5] (.node [v0,v511,v1,v2,v3,v4] (.node [v0,v512,v1,v2,v3,v4] .nil .nil) (.node [v0,v510,v1,v8,v3,v5] .nil .nil)) (.node [v0,v513,v1,v3,v4,v5] (.node [v0,v513,v1,v8,v3,v5] .nil .nil) .nil)) (.node [v0,v22,v1,v2,v3,v5] (.node [v0,v186,v1,v3,v18,v5] (.node [v0,v514,v1,v2,v8,v5] .nil .nil) .nil) (.node [v0,v41,v1,v2,v3,v4] (.node [v0,v165,v1,v2,v4,v25] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrl : everyKey (rowOK 4 tree_4) tree_5rlllrl = true := by decide +kernel
def tree_5rlllrr : BinaryTree (List W) := (.node [v0,v26,v1,v3,v4,v5] (.node [v0,v515,v1,v2,v3,v4] (.node [v0,v516,v2,v8,v3,v5] (.node [v0,v27,v1,v2,v4,v5] (.node [v0,v517,v1,v2,v3,v4] .nil .nil) (.node [v0,v518,v2,v3,v4,v5] .nil .nil)) (.node [v0,v519,v1,v2,v3,v4] (.node [v0,v516,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v520,v1,v2,v8,v3] (.node [v0,v135,v1,v2,v3,v4] (.node [v0,v135,v1,v2,v8,v3] .nil .nil) .nil) (.node [v0,v521,v1,v2,v3,v5] (.node [v0,v520,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v223,v2,v522,v4,v5] (.node [v0,v223,v2,v8,v224,v5] (.node [v0,v523,v2,v3,v157,v5] (.node [v0,v523,v1,v3,v18,v5] .nil .nil) (.node [v0,v223,v11,v2,v224,v4] .nil .nil)) (.node [v0,v223,v2,v524,v4,v5] (.node [v0,v223,v2,v163,v224,v5] .nil .nil) .nil)) (.node [v0,v525,v1,v2,v8,v5] (.node [v0,v526,v1,v2,v8,v5] (.node [v0,v223,v2,v224,v4,v5] .nil .nil) .nil) (.node [v0,v527,v11,v2,v3,v4] (.node [v0,v528,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrr : everyKey (rowOK 4 tree_4) tree_5rlllrr = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := .node [v0,v529,v2,v3,v4,v5] tree_5rlllrl tree_5rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by
  change (_ && everyKey _ tree_5rlllrl && everyKey _ tree_5rlllrr) = true
  rw [ok_tree_5rlllrl, ok_tree_5rlllrr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v0,v410,v1,v2,v4,v25] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrll : BinaryTree (List W) := (.node [v0,v310,v2,v8,v3,v311] (.node [v0,v286,v2,v3,v219,v5] (.node [v0,v218,v2,v3,v157,v5] (.node [v0,v218,v530,v2,v3,v5] (.node [v0,v218,v1,v3,v18,v5] .nil .nil) (.node [v0,v218,v11,v2,v3,v219] .nil .nil)) (.node [v0,v218,v2,v3,v219,v5] (.node [v0,v218,v2,v3,v531,v5] .nil .nil) .nil)) (.node [v0,v310,v1,v2,v4,v25] (.node [v0,v532,v1,v2,v3,v5] (.node [v0,v533,v2,v3,v219,v5] .nil .nil) .nil) (.node [v0,v310,v2,v152,v3,v4] (.node [v0,v310,v534,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v88,v89,v4,v5,v229] (.node [v0,v174,v2,v3,v4,v311] (.node [v0,v310,v2,v3,v4,v311] (.node [v0,v310,v2,v3,v4,v535] .nil .nil) (.node [v0,v536,v2,v3,v4,v311] .nil .nil)) (.node [v0,v537,v2,v3,v4,v5] (.node [v0,v538,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v88,v2,v3,v78,v5] (.node [v0,v88,v2,v8,v3,v5] (.node [v0,v88,v11,v2,v3,v4] .nil .nil) .nil) (.node [v0,v88,v2,v3,v4,v5] (.node [v0,v88,v2,v3,v4,v77] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrll : everyKey (rowOK 4 tree_4) tree_5rllrll = true := by decide +kernel
def tree_5rllrlr : BinaryTree (List W) := (.node [v0,v1,v539,v2,v3,v4] (.node [v0,v540,v2,v3,v4,v5] (.node [v0,v541,v2,v3,v4,v5] (.node [v0,v542,v2,v3,v4,v5] (.node [v0,v543,v2,v3,v4,v5] .nil .nil) (.node [v0,v544,v2,v3,v4,v5] .nil .nil)) (.node [v0,v545,v2,v3,v4,v5] (.node [v0,v546,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v547,v2,v3,v4] (.node [v0,v1,v548,v2,v3,v4] (.node [v0,v549,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v86,v2,v3,v4] (.node [v0,v1,v86,v2,v8,v3] .nil .nil) .nil))) (.node [v0,v1,v550,v11,v2,v4] (.node [v0,v1,v551,v2,v3,v5] (.node [v0,v1,v552,v2,v3,v4] (.node [v0,v1,v552,v2,v8,v3] .nil .nil) (.node [v0,v1,v553,v2,v3,v5] .nil .nil)) (.node [v0,v1,v554,v2,v3,v5] (.node [v0,v1,v555,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v556,v2,v4,v5] (.node [v0,v1,v556,v11,v2,v4] (.node [v0,v1,v550,v2,v4,v5] .nil .nil) .nil) (.node [v0,v1,v557,v2,v3,v5] (.node [v0,v1,v558,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlr : everyKey (rowOK 4 tree_4) tree_5rllrlr = true := by decide +kernel
def tree_5rllrl : BinaryTree (List W) := .node [v0,v559,v2,v3,v4,v5] tree_5rllrll tree_5rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by
  change (_ && everyKey _ tree_5rllrll && everyKey _ tree_5rllrlr) = true
  rw [ok_tree_5rllrll, ok_tree_5rllrlr]
  decide +kernel
def tree_5rllrrl : BinaryTree (List W) := (.node [v0,v1,v560,v2,v3,v4] (.node [v0,v1,v103,v2,v3,v5] (.node [v0,v1,v561,v2,v3,v5] (.node [v0,v1,v562,v11,v2,v3] (.node [v0,v1,v139,v2,v3,v5] .nil .nil) (.node [v0,v1,v562,v2,v3,v5] .nil .nil)) (.node [v0,v1,v103,v11,v2,v3] (.node [v0,v1,v563,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v564,v2,v3,v5] (.node [v0,v1,v564,v11,v2,v3] (.node [v0,v1,v565,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v566,v2,v3,v5] (.node [v0,v1,v567,v2,v3,v5] .nil .nil) .nil))) (.node [v0,v1,v89,v8,v5,v229] (.node [v0,v1,v568,v2,v3,v4] (.node [v0,v1,v569,v3,v18,v5] (.node [v0,v1,v570,v2,v3,v4] .nil .nil) (.node [v0,v1,v568,v2,v8,v3] .nil .nil)) (.node [v0,v1,v89,v11,v4,v229] (.node [v0,v1,v571,v2,v4,v25] .nil .nil) .nil)) (.node [v0,v1,v89,v4,v5,v229] (.node [v0,v1,v89,v4,v77,v229] (.node [v0,v1,v89,v78,v5,v229] .nil .nil) .nil) (.node [v0,v1,v572,v11,v2,v3] (.node [v0,v1,v573,v11,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrl : everyKey (rowOK 4 tree_4) tree_5rllrrl = true := by decide +kernel
def tree_5rllrrr : BinaryTree (List W) := (.node [v0,v1,v574,v11,v3,v4] (.node [v0,v1,v227,v3,v71,v228] (.node [v0,v1,v575,v11,v3,v4] (.node [v0,v1,v576,v2,v3,v4] (.node [v0,v1,v577,v2,v8,v5] .nil .nil) (.node [v0,v1,v578,v11,v3,v4] .nil .nil)) (.node [v0,v1,v227,v11,v3,v228] (.node [v0,v1,v579,v2,v3,v24] .nil .nil) .nil)) (.node [v0,v1,v580,v11,v3,v4] (.node [v0,v1,v227,v3,v228,v5] (.node [v0,v1,v227,v3,v18,v5] .nil .nil) .nil) (.node [v0,v1,v581,v3,v228,v5] (.node [v0,v1,v278,v3,v228,v5] .nil .nil) .nil))) (.node [v0,v1,v11,v2,v150,v3] (.node [v0,v1,v11,v99,v3,v4] (.node [v0,v1,v582,v61,v3,v4] (.node [v0,v1,v574,v3,v228,v5] .nil .nil) (.node [v0,v1,v582,v2,v3,v4] .nil .nil)) (.node [v0,v1,v11,v2,v69,v3] (.node [v0,v1,v11,v61,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v11,v2,v8,v25] (.node [v0,v1,v11,v2,v8,v126] (.node [v0,v1,v11,v2,v8,v3] .nil .nil) .nil) (.node [v0,v1,v11,v2,v52,v3] (.node [v0,v1,v11,v2,v75,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrr : everyKey (rowOK 4 tree_4) tree_5rllrrr = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := .node [v0,v1,v572,v2,v3,v5] tree_5rllrrl tree_5rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by
  change (_ && everyKey _ tree_5rllrrl && everyKey _ tree_5rllrrr) = true
  rw [ok_tree_5rllrrl, ok_tree_5rllrrr]
  decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v1,v139,v11,v2,v3] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v527,v2,v3,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrlll : BinaryTree (List W) := (.node [v0,v1,v11,v2,v3,v4] (.node [v0,v1,v11,v2,v3,v137] (.node [v0,v1,v11,v2,v58,v4] (.node [v0,v1,v11,v2,v95,v4] (.node [v0,v1,v11,v2,v583,v4] .nil .nil) (.node [v0,v1,v11,v2,v111,v3] .nil .nil)) (.node [v0,v1,v11,v2,v3,v138] (.node [v0,v1,v11,v2,v3,v87] .nil .nil) .nil)) (.node [v0,v1,v11,v2,v3,v51] (.node [v0,v1,v11,v2,v3,v584] (.node [v0,v1,v11,v2,v3,v163] .nil .nil) .nil) (.node [v0,v1,v11,v2,v3,v78] (.node [v0,v1,v11,v2,v3,v62] .nil .nil) .nil))) (.node [v0,v1,v11,v2,v3,v585] (.node [v0,v1,v11,v2,v3,v55] (.node [v0,v1,v11,v2,v3,v93] (.node [v0,v1,v11,v2,v3,v140] .nil .nil) (.node [v0,v1,v11,v2,v3,v586] .nil .nil)) (.node [v0,v1,v11,v2,v3,v156] (.node [v0,v1,v11,v2,v3,v80] .nil .nil) .nil)) (.node [v0,v1,v11,v2,v3,v144] (.node [v0,v1,v11,v2,v3,v587] (.node [v0,v1,v11,v2,v3,v107] .nil .nil) .nil) (.node [v0,v1,v11,v2,v3,v125] (.node [v0,v1,v11,v2,v3,v123] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlll : everyKey (rowOK 4 tree_4) tree_5rlrlll = true := by decide +kernel
def tree_5rlrllr : BinaryTree (List W) := (.node [v0,v1,v11,v588,v3,v4] (.node [v0,v1,v11,v2,v589,v4] (.node [v0,v1,v11,v2,v590,v4] (.node [v0,v1,v11,v2,v3,v24] (.node [v0,v1,v11,v2,v3,v10] .nil .nil) (.node [v0,v1,v11,v2,v591,v4] .nil .nil)) (.node [v0,v1,v11,v2,v592,v4] (.node [v0,v1,v11,v2,v593,v4] .nil .nil) .nil)) (.node [v0,v1,v11,v2,v4,v25] (.node [v0,v1,v11,v2,v4,v121] (.node [v0,v1,v11,v2,v584,v25] .nil .nil) .nil) (.node [v0,v1,v11,v594,v3,v4] (.node [v0,v1,v11,v2,v24,v25] .nil .nil) .nil))) (.node [v0,v1,v11,v85,v3,v4] (.node [v0,v1,v11,v595,v3,v4] (.node [v0,v1,v11,v596,v3,v4] (.node [v0,v1,v11,v597,v3,v4] .nil .nil) (.node [v0,v1,v11,v598,v3,v4] .nil .nil)) (.node [v0,v1,v11,v599,v3,v4] (.node [v0,v1,v11,v600,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v11,v503,v3,v4] (.node [v0,v1,v11,v601,v3,v4] (.node [v0,v1,v11,v602,v3,v4] .nil .nil) .nil) (.node [v0,v1,v11,v8,v3,v128] (.node [v0,v1,v11,v8,v3,v18] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllr : everyKey (rowOK 4 tree_4) tree_5rlrllr = true := by decide +kernel
def tree_5rlrll : BinaryTree (List W) := .node [v0,v1,v11,v2,v3,v122] tree_5rlrlll tree_5rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by
  change (_ && everyKey _ tree_5rlrlll && everyKey _ tree_5rlrllr) = true
  rw [ok_tree_5rlrlll, ok_tree_5rlrllr]
  decide +kernel
def tree_5rlrlrl : BinaryTree (List W) := (.node [v0,v1,v603,v2,v3,v4] (.node [v0,v1,v11,v4,v128,v25] (.node [v0,v1,v11,v3,v4,v604] (.node [v0,v1,v11,v3,v4,v145] (.node [v0,v1,v11,v3,v4,v18] .nil .nil) (.node [v0,v1,v11,v3,v4,v605] .nil .nil)) (.node [v0,v1,v11,v3,v24,v128] (.node [v0,v1,v11,v3,v4,v128] .nil .nil) .nil)) (.node [v0,v1,v606,v2,v3,v4] (.node [v0,v1,v607,v2,v3,v4] (.node [v0,v1,v608,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v426,v2,v3,v4] (.node [v0,v1,v609,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v76,v2,v3,v610] (.node [v0,v1,v611,v2,v3,v4] (.node [v0,v1,v612,v2,v3,v4] (.node [v0,v1,v613,v2,v3,v4] .nil .nil) (.node [v0,v1,v614,v2,v3,v4] .nil .nil)) (.node [v0,v1,v76,v2,v3,v4] (.node [v0,v1,v76,v2,v8,v3] .nil .nil) .nil)) (.node [v0,v1,v615,v8,v3,v5] (.node [v0,v1,v616,v2,v3,v4] (.node [v0,v1,v76,v2,v4,v323] .nil .nil) .nil) (.node [v0,v1,v617,v2,v3,v4] (.node [v0,v1,v615,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrl : everyKey (rowOK 4 tree_4) tree_5rlrlrl = true := by decide +kernel
def tree_5rlrlrr : BinaryTree (List W) := (.node [v0,v1,v113,v2,v3,v4] (.node [v0,v1,v99,v3,v618,v5] (.node [v0,v1,v99,v3,v4,v5] (.node [v0,v1,v619,v3,v4,v5] (.node [v0,v1,v620,v3,v4,v5] .nil .nil) (.node [v0,v1,v99,v8,v3,v5] .nil .nil)) (.node [v0,v1,v99,v3,v4,v323] (.node [v0,v1,v99,v3,v4,v311] .nil .nil) .nil)) (.node [v0,v1,v621,v3,v4,v5] (.node [v0,v1,v622,v3,v4,v5] (.node [v0,v1,v623,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v113,v2,v8,v3] (.node [v0,v1,v624,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v61,v3,v4,v59] (.node [v0,v1,v61,v8,v3,v5] (.node [v0,v1,v236,v3,v228,v5] (.node [v0,v1,v233,v4,v5,v229] .nil .nil) (.node [v0,v1,v625,v3,v4,v5] .nil .nil)) (.node [v0,v1,v61,v3,v62,v5] (.node [v0,v1,v61,v58,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v626,v3,v4,v5] (.node [v0,v1,v627,v3,v4,v5] (.node [v0,v1,v61,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v628,v3,v4,v5] (.node [v0,v1,v629,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrr : everyKey (rowOK 4 tree_4) tree_5rlrlrr = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := .node [v0,v1,v630,v2,v3,v4] tree_5rlrlrl tree_5rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by
  change (_ && everyKey _ tree_5rlrlrl && everyKey _ tree_5rlrlrr) = true
  rw [ok_tree_5rlrlrl, ok_tree_5rlrlrr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v1,v11,v3,v4,v631] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrll : BinaryTree (List W) := (.node [v0,v1,v2,v69,v3,v5] (.node [v0,v1,v2,v314,v3,v4] (.node [v0,v1,v632,v3,v4,v5] (.node [v0,v1,v633,v3,v4,v5] (.node [v0,v1,v634,v3,v4,v5] .nil .nil) (.node [v0,v1,v635,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v636,v3,v4] (.node [v0,v1,v2,v637,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v68,v3,v365] (.node [v0,v1,v2,v68,v3,v4] (.node [v0,v1,v2,v68,v8,v3] .nil .nil) .nil) (.node [v0,v1,v2,v638,v3,v4] (.node [v0,v1,v2,v638,v8,v3] .nil .nil) .nil))) (.node [v0,v1,v2,v639,v3,v4] (.node [v0,v1,v2,v640,v3,v4] (.node [v0,v1,v2,v641,v3,v4] (.node [v0,v1,v2,v642,v3,v4] .nil .nil) (.node [v0,v1,v2,v643,v3,v4] .nil .nil)) (.node [v0,v1,v2,v104,v3,v4] (.node [v0,v1,v2,v104,v8,v3] .nil .nil) .nil)) (.node [v0,v1,v2,v644,v3,v4] (.node [v0,v1,v2,v645,v3,v4] (.node [v0,v1,v2,v646,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v647,v3,v4] (.node [v0,v1,v2,v648,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrll : everyKey (rowOK 4 tree_4) tree_5rlrrll = true := by decide +kernel
def tree_5rlrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v151,v3,v4] (.node [v0,v1,v2,v649,v3,v5] (.node [v0,v1,v2,v650,v3,v4] (.node [v0,v1,v2,v143,v3,v4] (.node [v0,v1,v2,v143,v8,v3] .nil .nil) (.node [v0,v1,v2,v651,v3,v4] .nil .nil)) (.node [v0,v1,v2,v652,v3,v5] (.node [v0,v1,v2,v653,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v150,v3,v153] (.node [v0,v1,v2,v150,v3,v5] (.node [v0,v1,v2,v150,v151,v3] .nil .nil) .nil) (.node [v0,v1,v2,v151,v8,v3] (.node [v0,v1,v2,v654,v3,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v655,v3,v4] (.node [v0,v1,v2,v656,v3,v5] (.node [v0,v1,v2,v657,v3,v4] (.node [v0,v1,v2,v151,v3,v156] .nil .nil) (.node [v0,v1,v2,v658,v3,v5] .nil .nil)) (.node [v0,v1,v2,v659,v3,v4] (.node [v0,v1,v2,v660,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v661,v3,v4] (.node [v0,v1,v2,v662,v8,v5] (.node [v0,v1,v2,v154,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v663,v3,v4] (.node [v0,v1,v2,v664,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrlr : everyKey (rowOK 4 tree_4) tree_5rlrrlr = true := by decide +kernel
def tree_5rlrrl : BinaryTree (List W) := .node [v0,v1,v2,v665,v3,v4] tree_5rlrrll tree_5rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by
  change (_ && everyKey _ tree_5rlrrll && everyKey _ tree_5rlrrlr) = true
  rw [ok_tree_5rlrrll, ok_tree_5rlrrlr]
  decide +kernel
def tree_5rlrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v102,v3,v4] (.node [v0,v1,v2,v84,v4,v25] (.node [v0,v1,v2,v666,v3,v4] (.node [v0,v1,v2,v667,v3,v4] (.node [v0,v1,v2,v161,v3,v4] .nil .nil) (.node [v0,v1,v2,v668,v3,v4] .nil .nil)) (.node [v0,v1,v2,v7,v3,v4] (.node [v0,v1,v2,v85,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v669,v3,v4] (.node [v0,v1,v2,v670,v3,v4] (.node [v0,v1,v2,v671,v8,v5] .nil .nil) .nil) (.node [v0,v1,v2,v102,v8,v3] (.node [v0,v1,v2,v672,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v673,v3,v5] (.node [v0,v1,v2,v674,v3,v4] (.node [v0,v1,v2,v675,v3,v4] (.node [v0,v1,v2,v676,v3,v4] .nil .nil) (.node [v0,v1,v2,v677,v3,v4] .nil .nil)) (.node [v0,v1,v2,v673,v58,v5] (.node [v0,v1,v2,v678,v3,v42] .nil .nil) .nil)) (.node [v0,v1,v2,v8,v322,v323] (.node [v0,v1,v2,v8,v95,v5] (.node [v0,v1,v2,v8,v54,v3] .nil .nil) .nil) (.node [v0,v1,v2,v8,v679,v5] (.node [v0,v1,v2,v8,v680,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrl : everyKey (rowOK 4 tree_4) tree_5rlrrrl = true := by decide +kernel
def tree_5rlrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v8,v3,v681] (.node [v0,v1,v2,v8,v3,v153] (.node [v0,v1,v2,v8,v3,v59] (.node [v0,v1,v2,v8,v3,v71] (.node [v0,v1,v2,v8,v3,v682] .nil .nil) (.node [v0,v1,v2,v8,v3,v10] .nil .nil)) (.node [v0,v1,v2,v8,v3,v5] (.node [v0,v1,v2,v8,v3,v77] .nil .nil) .nil)) (.node [v0,v1,v2,v8,v3,v683] (.node [v0,v1,v2,v8,v3,v101] (.node [v0,v1,v2,v8,v3,v145] .nil .nil) .nil) (.node [v0,v1,v2,v8,v3,v81] (.node [v0,v1,v2,v8,v3,v72] .nil .nil) .nil))) (.node [v0,v1,v2,v8,v3,v133] (.node [v0,v1,v2,v8,v3,v141] (.node [v0,v1,v2,v8,v3,v684] (.node [v0,v1,v2,v8,v3,v92] .nil .nil) .nil) (.node [v0,v1,v2,v8,v3,v131] (.node [v0,v1,v2,v8,v3,v132] .nil .nil) .nil)) (.node [v0,v1,v2,v8,v685,v5] (.node [v0,v1,v2,v8,v686,v5] (.node [v0,v1,v2,v8,v3,v42] .nil .nil) .nil) (.node [v0,v1,v2,v8,v687,v5] (.node [v0,v1,v2,v8,v688,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrr : everyKey (rowOK 4 tree_4) tree_5rlrrrr = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := .node [v0,v1,v2,v8,v58,v5] tree_5rlrrrl tree_5rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by
  change (_ && everyKey _ tree_5rlrrrl && everyKey _ tree_5rlrrrr) = true
  rw [ok_tree_5rlrrrl, ok_tree_5rlrrrr]
  decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v2,v161,v8,v3] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v689,v3,v4,v5] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v1,v11,v2,v690,v3] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrllll : BinaryTree (List W) := (.node [v0,v1,v2,v8,v126,v42] (.node [v0,v1,v2,v8,v522,v5] (.node [v0,v1,v2,v8,v90,v5] (.node [v0,v1,v2,v8,v691,v5] (.node [v0,v1,v2,v8,v692,v5] .nil .nil) (.node [v0,v1,v2,v8,v693,v5] .nil .nil)) (.node [v0,v1,v2,v8,v694,v5] (.node [v0,v1,v2,v8,v695,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v8,v696,v5] (.node [v0,v1,v2,v8,v697,v5] (.node [v0,v1,v2,v8,v140,v5] .nil .nil) .nil) (.node [v0,v1,v2,v8,v126,v5] (.node [v0,v1,v2,v8,v698,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v699,v3,v5] (.node [v0,v1,v2,v700,v3,v5] (.node [v0,v1,v2,v701,v3,v5] (.node [v0,v1,v2,v8,v5,v25] .nil .nil) (.node [v0,v1,v2,v702,v3,v5] .nil .nil)) (.node [v0,v1,v2,v703,v3,v5] (.node [v0,v1,v2,v382,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v704,v3,v5] (.node [v0,v1,v2,v705,v3,v5] (.node [v0,v1,v2,v706,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v75,v3,v5] (.node [v0,v1,v2,v707,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllll : everyKey (rowOK 4 tree_4) tree_5rrllll = true := by decide +kernel
def tree_5rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v708,v4,v5] (.node [v0,v1,v2,v54,v3,v4] (.node [v0,v1,v2,v52,v3,v5] (.node [v0,v1,v2,v709,v3,v5] (.node [v0,v1,v2,v710,v3,v5] .nil .nil) (.node [v0,v1,v2,v238,v3,v5] .nil .nil)) (.node [v0,v1,v2,v690,v3,v5] (.node [v0,v1,v2,v52,v3,v365] .nil .nil) .nil)) (.node [v0,v1,v2,v711,v3,v5] (.node [v0,v1,v2,v583,v4,v5] (.node [v0,v1,v2,v712,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v713,v4,v5] (.node [v0,v1,v2,v714,v3,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v715,v4,v5] (.node [v0,v1,v2,v95,v228,v5] (.node [v0,v1,v2,v95,v4,v716] (.node [v0,v1,v2,v95,v4,v5] .nil .nil) (.node [v0,v1,v2,v95,v219,v5] .nil .nil)) (.node [v0,v1,v2,v717,v4,v5] (.node [v0,v1,v2,v718,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v322,v51,v323] (.node [v0,v1,v2,v111,v3,v5] (.node [v0,v1,v2,v719,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v322,v4,v323] (.node [v0,v1,v2,v322,v4,v25] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllr : everyKey (rowOK 4 tree_4) tree_5rrlllr = true := by decide +kernel
def tree_5rrlll : BinaryTree (List W) := .node [v0,v1,v2,v75,v3,v720] tree_5rrllll tree_5rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by
  change (_ && everyKey _ tree_5rrllll && everyKey _ tree_5rrlllr) = true
  rw [ok_tree_5rrllll, ok_tree_5rrlllr]
  decide +kernel
def tree_5rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v721,v4,v5] (.node [v0,v1,v2,v58,v4,v5] (.node [v0,v1,v2,v722,v4,v5] (.node [v0,v1,v2,v679,v4,v323] (.node [v0,v1,v2,v723,v4,v323] .nil .nil) (.node [v0,v1,v2,v321,v4,v323] .nil .nil)) (.node [v0,v1,v2,v58,v4,v59] (.node [v0,v1,v2,v58,v62,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v724,v4,v5] (.node [v0,v1,v2,v725,v4,v5] (.node [v0,v1,v2,v726,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v727,v4,v5] (.node [v0,v1,v2,v728,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v87,v5] (.node [v0,v1,v2,v3,v729,v5] (.node [v0,v1,v2,v730,v4,v5] (.node [v0,v1,v2,v731,v4,v5] .nil .nil) (.node [v0,v1,v2,v732,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v733,v5] (.node [v0,v1,v2,v3,v734,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v735,v5] (.node [v0,v1,v2,v3,v736,v5] (.node [v0,v1,v2,v3,v737,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v738,v5] (.node [v0,v1,v2,v3,v739,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrl : everyKey (rowOK 4 tree_4) tree_5rrllrl = true := by decide +kernel
def tree_5rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v137,v5] (.node [v0,v1,v2,v3,v740,v4] (.node [v0,v1,v2,v3,v741,v5] (.node [v0,v1,v2,v3,v742,v5] (.node [v0,v1,v2,v3,v138,v5] .nil .nil) (.node [v0,v1,v2,v3,v743,v5] .nil .nil)) (.node [v0,v1,v2,v3,v744,v4] (.node [v0,v1,v2,v3,v745,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v746,v5] (.node [v0,v1,v2,v3,v158,v5] (.node [v0,v1,v2,v3,v747,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v748,v5] (.node [v0,v1,v2,v3,v749,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v750,v5] (.node [v0,v1,v2,v3,v90,v5] (.node [v0,v1,v2,v3,v751,v5] (.node [v0,v1,v2,v3,v752,v5] .nil .nil) (.node [v0,v1,v2,v3,v753,v5] .nil .nil)) (.node [v0,v1,v2,v3,v754,v5] (.node [v0,v1,v2,v3,v12,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v755,v5] (.node [v0,v1,v2,v3,v163,v5] (.node [v0,v1,v2,v3,v756,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v757,v5] (.node [v0,v1,v2,v3,v758,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrr : everyKey (rowOK 4 tree_4) tree_5rrllrr = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := .node [v0,v1,v2,v3,v759,v5] tree_5rrllrl tree_5rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by
  change (_ && everyKey _ tree_5rrllrl && everyKey _ tree_5rrllrr) = true
  rw [ok_tree_5rrllrl, ok_tree_5rrllrr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v171,v4,v323] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v760,v5] (.node [v0,v1,v2,v3,v761,v5] (.node [v0,v1,v2,v3,v169,v365] (.node [v0,v1,v2,v3,v355,v42] (.node [v0,v1,v2,v3,v355,v24] .nil .nil) (.node [v0,v1,v2,v3,v355,v365] .nil .nil)) (.node [v0,v1,v2,v3,v237,v5] (.node [v0,v1,v2,v3,v239,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v51,v42] (.node [v0,v1,v2,v3,v51,v5] (.node [v0,v1,v2,v3,v584,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v241,v5] (.node [v0,v1,v2,v3,v51,v365] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v78,v77] (.node [v0,v1,v2,v3,v762,v5] (.node [v0,v1,v2,v3,v62,v59] (.node [v0,v1,v2,v3,v763,v5] .nil .nil) (.node [v0,v1,v2,v3,v62,v5] .nil .nil)) (.node [v0,v1,v2,v3,v764,v5] (.node [v0,v1,v2,v3,v765,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v766,v5] (.node [v0,v1,v2,v3,v767,v5] (.node [v0,v1,v2,v3,v78,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v768,v5] (.node [v0,v1,v2,v3,v769,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrll : everyKey (rowOK 4 tree_4) tree_5rrlrll = true := by decide +kernel
def tree_5rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v770] (.node [v0,v1,v2,v3,v4,v325] (.node [v0,v1,v2,v3,v771,v5] (.node [v0,v1,v2,v3,v772,v5] (.node [v0,v1,v2,v3,v773,v5] .nil .nil) (.node [v0,v1,v2,v3,v774,v5] .nil .nil)) (.node [v0,v1,v2,v3,v775,v5] (.node [v0,v1,v2,v3,v776,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v682] (.node [v0,v1,v2,v3,v4,v777] (.node [v0,v1,v2,v3,v4,v324] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v327] (.node [v0,v1,v2,v3,v4,v71] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v778] (.node [v0,v1,v2,v3,v4,v59] (.node [v0,v1,v2,v3,v4,v779] (.node [v0,v1,v2,v3,v4,v780] .nil .nil) (.node [v0,v1,v2,v3,v4,v10] .nil .nil)) (.node [v0,v1,v2,v3,v4,v781] (.node [v0,v1,v2,v3,v4,v782] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v783] (.node [v0,v1,v2,v3,v4,v784] (.node [v0,v1,v2,v3,v4,v77] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v785] (.node [v0,v1,v2,v3,v4,v786] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlr : everyKey (rowOK 4 tree_4) tree_5rrlrlr = true := by decide +kernel
def tree_5rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v787,v5] tree_5rrlrll tree_5rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by
  change (_ && everyKey _ tree_5rrlrll && everyKey _ tree_5rrlrlr) = true
  rw [ok_tree_5rrlrll, ok_tree_5rrlrlr]
  decide +kernel
def tree_5rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v788] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v789] (.node [v0,v1,v2,v3,v4,v790] (.node [v0,v1,v2,v3,v4,v791] .nil .nil) (.node [v0,v1,v2,v3,v4,v792] .nil .nil)) (.node [v0,v1,v2,v3,v4,v793] (.node [v0,v1,v2,v3,v4,v794] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v795] (.node [v0,v1,v2,v3,v4,v796] (.node [v0,v1,v2,v3,v4,v797] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v798] (.node [v0,v1,v2,v3,v4,v799] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v800] (.node [v0,v1,v2,v3,v4,v328] (.node [v0,v1,v2,v3,v4,v801] (.node [v0,v1,v2,v3,v4,v802] .nil .nil) (.node [v0,v1,v2,v3,v4,v329] .nil .nil)) (.node [v0,v1,v2,v3,v4,v326] (.node [v0,v1,v2,v3,v4,v803] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v804] (.node [v0,v1,v2,v3,v4,v805] (.node [v0,v1,v2,v3,v4,v806] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v807] (.node [v0,v1,v2,v3,v4,v808] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrl : everyKey (rowOK 4 tree_4) tree_5rrlrrl = true := by decide +kernel
def tree_5rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v809] (.node [v0,v1,v2,v3,v4,v810] (.node [v0,v1,v2,v3,v4,v811] (.node [v0,v1,v2,v3,v4,v812] (.node [v0,v1,v2,v3,v4,v813] .nil .nil) (.node [v0,v1,v2,v3,v4,v814] .nil .nil)) (.node [v0,v1,v2,v3,v4,v815] (.node [v0,v1,v2,v3,v4,v153] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v816] (.node [v0,v1,v2,v3,v4,v817] (.node [v0,v1,v2,v3,v4,v145] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v101] (.node [v0,v1,v2,v3,v4,v818] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v819] (.node [v0,v1,v2,v3,v4,v820] (.node [v0,v1,v2,v3,v4,v72] (.node [v0,v1,v2,v3,v4,v683] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v81] (.node [v0,v1,v2,v3,v4,v821] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v822] (.node [v0,v1,v2,v3,v4,v428] (.node [v0,v1,v2,v3,v4,v823] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v824] (.node [v0,v1,v2,v3,v4,v825] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrr : everyKey (rowOK 4 tree_4) tree_5rrlrrr = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v826] tree_5rrlrrl tree_5rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by
  change (_ && everyKey _ tree_5rrlrrl && everyKey _ tree_5rrlrrr) = true
  rw [ok_tree_5rrlrrl, ok_tree_5rrlrrr]
  decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v827] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v828,v5] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v131] (.node [v0,v1,v2,v3,v4,v829] (.node [v0,v1,v2,v3,v4,v92] (.node [v0,v1,v2,v3,v4,v681] (.node [v0,v1,v2,v3,v4,v830] .nil .nil) (.node [v0,v1,v2,v3,v4,v831] .nil .nil)) (.node [v0,v1,v2,v3,v4,v141] (.node [v0,v1,v2,v3,v4,v684] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v832] (.node [v0,v1,v2,v3,v4,v833] (.node [v0,v1,v2,v3,v4,v834] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v132] (.node [v0,v1,v2,v3,v4,v835] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v836,v5] (.node [v0,v1,v2,v3,v4,v837] (.node [v0,v1,v2,v3,v4,v42] (.node [v0,v1,v2,v3,v4,v133] .nil .nil) (.node [v0,v1,v2,v3,v4,v720] .nil .nil)) (.node [v0,v1,v2,v3,v4,v716] (.node [v0,v1,v2,v3,v4,v838] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v839,v5] (.node [v0,v1,v2,v3,v840,v5] (.node [v0,v1,v2,v3,v841,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v842,v5] (.node [v0,v1,v2,v3,v843,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlll : everyKey (rowOK 4 tree_4) tree_5rrrlll = true := by decide +kernel
def tree_5rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v844,v5] (.node [v0,v1,v2,v3,v845,v5] (.node [v0,v1,v2,v3,v846,v5] (.node [v0,v1,v2,v3,v242,v5] (.node [v0,v1,v2,v3,v847,v5] .nil .nil) (.node [v0,v1,v2,v3,v240,v5] .nil .nil)) (.node [v0,v1,v2,v3,v848,v5] (.node [v0,v1,v2,v3,v243,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v849,v5] (.node [v0,v1,v2,v3,v850,v5] (.node [v0,v1,v2,v3,v851,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v852,v5] (.node [v0,v1,v2,v3,v853,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v167,v365] (.node [v0,v1,v2,v3,v854,v5] (.node [v0,v1,v2,v3,v855,v5] (.node [v0,v1,v2,v3,v856,v5] .nil .nil) (.node [v0,v1,v2,v3,v140,v5] .nil .nil)) (.node [v0,v1,v2,v3,v93,v5] (.node [v0,v1,v2,v3,v857,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v55,v5] (.node [v0,v1,v2,v3,v586,v5] (.node [v0,v1,v2,v3,v858,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v859,v5] (.node [v0,v1,v2,v3,v860,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllr : everyKey (rowOK 4 tree_4) tree_5rrrllr = true := by decide +kernel
def tree_5rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v861,v5] tree_5rrrlll tree_5rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by
  change (_ && everyKey _ tree_5rrrlll && everyKey _ tree_5rrrllr) = true
  rw [ok_tree_5rrrlll, ok_tree_5rrrllr]
  decide +kernel
def tree_5rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v862,v5] (.node [v0,v1,v2,v3,v863,v5] (.node [v0,v1,v2,v3,v864,v5] (.node [v0,v1,v2,v3,v865,v5] (.node [v0,v1,v2,v3,v866,v5] .nil .nil) (.node [v0,v1,v2,v3,v378,v5] .nil .nil)) (.node [v0,v1,v2,v3,v867,v5] (.node [v0,v1,v2,v3,v868,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v156,v5] (.node [v0,v1,v2,v3,v869,v5] (.node [v0,v1,v2,v3,v870,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v871,v5] (.node [v0,v1,v2,v3,v156,v153] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v144,v5] (.node [v0,v1,v2,v3,v872,v5] (.node [v0,v1,v2,v3,v873,v5] (.node [v0,v1,v2,v3,v874,v5] .nil .nil) (.node [v0,v1,v2,v3,v585,v5] .nil .nil)) (.node [v0,v1,v2,v3,v587,v5] (.node [v0,v1,v2,v3,v107,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v875,v5] (.node [v0,v1,v2,v3,v876,v5] (.node [v0,v1,v2,v3,v877,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v878,v5] (.node [v0,v1,v2,v3,v879,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrl : everyKey (rowOK 4 tree_4) tree_5rrrlrl = true := by decide +kernel
def tree_5rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v18,v42] (.node [v0,v1,v2,v3,v24,v5] (.node [v0,v1,v2,v3,v71,v365] (.node [v0,v1,v2,v3,v122,v5] (.node [v0,v1,v2,v3,v125,v5] .nil .nil) (.node [v0,v1,v2,v3,v71,v24] .nil .nil)) (.node [v0,v1,v2,v3,v10,v5] (.node [v0,v1,v2,v3,v10] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v610,v5] (.node [v0,v1,v2,v3,v24,v323] (.node [v0,v1,v2,v3,v24,v25] .nil .nil) .nil) (.node [v0,v1,v2,v3,v880,v5] (.node [v0,v1,v2,v3,v881,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v882,v4,v5] (.node [v0,v1,v2,v883,v4,v5] (.node [v0,v1,v2,v3,v228,v42] (.node [v0,v1,v2,v3,v618,v5] .nil .nil) (.node [v0,v1,v2,v884,v4,v5] .nil .nil)) (.node [v0,v1,v2,v885,v4,v5] (.node [v0,v1,v2,v886,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v591,v4,v5] (.node [v0,v1,v2,v887,v4,v5] (.node [v0,v1,v2,v888,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v593,v4,v5] (.node [v0,v1,v2,v590,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrr : everyKey (rowOK 4 tree_4) tree_5rrrlrr = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v123,v5] tree_5rrrlrl tree_5rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by
  change (_ && everyKey _ tree_5rrrlrl && everyKey _ tree_5rrrlrr) = true
  rw [ok_tree_5rrrlrl, ok_tree_5rrrlrr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v80,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrll : BinaryTree (List W) := (.node [v0,v1,v889,v3,v4,v5] (.node [v0,v1,v2,v4,v77,v323] (.node [v0,v1,v2,v4,v24,v25] (.node [v0,v1,v2,v589,v4,v5] (.node [v0,v1,v2,v592,v4,v5] .nil .nil) (.node [v0,v1,v2,v584,v5,v25] .nil .nil)) (.node [v0,v1,v2,v4,v77,v25] (.node [v0,v1,v2,v4,v121,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v4,v25,v365] (.node [v0,v1,v2,v4,v313,v25] (.node [v0,v1,v2,v4,v5,v25] .nil .nil) .nil) (.node [v0,v1,v2,v24,v25] (.node [v0,v1,v2,v24,v5,v25] .nil .nil) .nil))) (.node [v0,v1,v890,v8,v3,v5] (.node [v0,v1,v891,v3,v4,v5] (.node [v0,v1,v892,v3,v4,v5] (.node [v0,v1,v893,v3,v4,v5] .nil .nil) (.node [v0,v1,v894,v3,v4,v5] .nil .nil)) (.node [v0,v1,v895,v3,v4,v5] (.node [v0,v1,v896,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v897,v3,v4,v5] (.node [v0,v1,v897,v8,v3,v5] (.node [v0,v1,v890,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v898,v3,v4,v5] (.node [v0,v1,v898,v8,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrll : everyKey (rowOK 4 tree_4) tree_5rrrrll = true := by decide +kernel
def tree_5rrrrlr : BinaryTree (List W) := (.node [v0,v1,v3,v78,v18,v5] (.node [v0,v1,v8,v3,v18,v5] (.node [v0,v1,v899,v3,v4,v5] (.node [v0,v1,v900,v3,v4,v5] (.node [v0,v1,v900,v8,v3,v5] .nil .nil) (.node [v0,v1,v899,v8,v3,v5] .nil .nil)) (.node [v0,v1,v8,v3,v127,v5] (.node [v0,v1,v8,v3,v682,v18] .nil .nil) .nil)) (.node [v0,v1,v75,v3,v228,v5] (.node [v0,v1,v8,v18,v126,v5] (.node [v0,v1,v8,v3,v18,v42] .nil .nil) .nil) (.node [v0,v1,v3,v96,v18,v5] (.node [v0,v1,v315,v4,v5,v229] .nil .nil) .nil))) (.node [v0,v1,v3,v18,v5,v42] (.node [v0,v1,v3,v4,v18,v5] (.node [v0,v1,v3,v4,v682,v18] (.node [v0,v1,v3,v78,v228,v5] .nil .nil) (.node [v0,v1,v3,v4,v127,v5] .nil .nil)) (.node [v0,v1,v3,v222,v18,v5] (.node [v0,v1,v3,v4,v18,v42] .nil .nil) .nil)) (.node [v0,v901,v2,v3,v4,v5] (.node [v0,v1,v3,v18,v42] (.node [v0,v1,v3,v18,v5,v365] .nil .nil) .nil) (.node [v0,v902,v2,v3,v4,v5] (.node [v0,v903,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrlr : everyKey (rowOK 4 tree_4) tree_5rrrrlr = true := by decide +kernel
def tree_5rrrrl : BinaryTree (List W) := .node [v0,v1,v904,v3,v4,v5] tree_5rrrrll tree_5rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by
  change (_ && everyKey _ tree_5rrrrll && everyKey _ tree_5rrrrlr) = true
  rw [ok_tree_5rrrrll, ok_tree_5rrrrlr]
  decide +kernel
def tree_5rrrrrl : BinaryTree (List W) := (.node [v905,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v160,v4,v5] (.node [v0,v2,v906,v3,v4,v5] (.node [v0,v11,v2,v159,v3,v4] (.node [v0,v907,v2,v3,v4,v5] .nil .nil) (.node [v0,v2,v14,v3,v4,v5] .nil .nil)) (.node [v0,v2,v8,v3,v160,v5] (.node [v0,v2,v159,v3,v4,v5] .nil .nil) .nil)) (.node [v908,v1,v2,v3,v4,v5] (.node [v909,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v4,v910,v5] .nil .nil) .nil) (.node [v911,v1,v2,v3,v4,v5] (.node [v912,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v22,v1,v2,v3,v222,v5] (.node [v204,v1,v2,v692,v4,v5] (.node [v209,v1,v600,v3,v4,v5] (.node [v209,v26,v1,v3,v4,v5] .nil .nil) (.node [v204,v27,v1,v2,v4,v5] .nil .nil)) (.node [v22,v1,v2,v3,v4,v5] (.node [v186,v22,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v41,v1,v2,v3,v4] (.node [v165,v41,v1,v2,v3,v4] (.node [v22,v1,v2,v3,v5] .nil .nil) .nil) (.node [v41,v1,v2,v3,v4,v313] (.node [v41,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrrl = true := by decide +kernel
def tree_5rrrrrr : BinaryTree (List W) := (.node [v27,v1,v2,v4,v5] (.node [v82,v1,v2,v3,v4,v5] (.node [v82,v1,v2,v8,v3,v5] (.node [v82,v1,v89,v4,v5,v229] (.node [v82,v88,v2,v3,v4,v5] .nil .nil) (.node [v82,v1,v11,v2,v3,v4] .nil .nil)) (.node [v82,v1,v2,v3,v4,v77] (.node [v82,v1,v2,v3,v78,v5] .nil .nil) .nil)) (.node [v913,v1,v2,v3,v4,v5] (.node [v914,v1,v2,v3,v4,v5] (.node [v915,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v27,v1,v2,v220,v4,v5] (.node [v27,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1,v2,v147,v3,v4,v5] (.node [v26,v1,v3,v4,v5] (.node [v26,v1,v217,v3,v4,v5] (.node [v26,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1,v2,v14,v3,v4,v5] (.node [v1,v11,v2,v147,v3,v4] .nil .nil) .nil)) (.node [v1,v2,v3,v4,v916,v5] (.node [v1,v2,v3,v146,v4,v5] (.node [v1,v2,v8,v3,v146,v5] .nil .nil) .nil) (.node [v2,v14,v3,v4,v5,v155] (.node [v2,v14,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrrr = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := .node [v216,v2,v14,v3,v4,v5] tree_5rrrrrl tree_5rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by
  change (_ && everyKey _ tree_5rrrrrl && everyKey _ tree_5rrrrrr) = true
  rw [ok_tree_5rrrrrl, ok_tree_5rrrrrr]
  decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v0,v917,v2,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v918,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v919] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v8,v920,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v221,v1,v2,v3,v222,v5] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v921,v0,v1,v2,v3,v4,v5] (.node [v922,v0,v1,v2,v3,v4,v5] (.node [v923,v0,v1,v2,v3,v4,v5] (.node [v924,v0,v1,v11,v2,v3,v4] (.node [v924,v35,v0,v1,v2,v3,v5] (.node [v924,v13,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v924,v0,v1,v2,v3,v4,v5] (.node [v924,v0,v1,v2,v8,v3,v5] .nil .nil) .nil)) (.node [v925,v0,v1,v2,v3,v4,v5] (.node [v926,v0,v1,v2,v3,v4,v5] (.node [v927,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v928,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v166,v35,v0,v1,v2,v3,v5] (.node [v929,v0,v1,v2,v3,v4,v5] (.node [v930,v0,v1,v2,v3,v4,v5] (.node [v931,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v168,v0,v1,v2,v3,v4,v5] (.node [v168,v13,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v932,v0,v1,v2,v3,v4,v5] (.node [v933,v0,v1,v2,v3,v4,v5] (.node [v166,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v934,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v172,v0,v1,v2,v3,v4,v5] (.node [v935,v0,v1,v2,v3,v4,v5] (.node [v936,v0,v1,v2,v3,v4,v5] (.node [v170,v0,v1,v2,v3,v4,v5] (.node [v170,v13,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v937,v0,v1,v2,v3,v4,v5] (.node [v175,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v173,v0,v1,v2,v3,v4,v5] (.node [v173,v13,v0,v1,v2,v3,v4] (.node [v938,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v172,v13,v0,v1,v2,v3,v4] .nil .nil))) (.node [v164,v183,v0,v1,v2,v3,v4] (.node [v939,v0,v1,v2,v3,v4,v5] (.node [v940,v0,v1,v2,v3,v4,v5] (.node [v941,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v942,v0,v1,v2,v3,v4,v5] (.node [v943,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v164,v312,v1,v2,v3,v4,v5] (.node [v164,v35,v0,v1,v2,v3,v5] (.node [v164,v13,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v164,v0,v165,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v183,v312,v0,v1,v2,v3,v4] (.node [v944,v0,v1,v2,v3,v4,v5] (.node [v164,v165,v1,v2,v3,v4,v5] (.node [v164,v0,v1,v2,v3,v4,v5] (.node [v164,v0,v1,v2,v8,v3,v5] (.node [v164,v0,v1,v11,v2,v3,v4] .nil .nil) .nil) (.node [v164,v165,v1,v2,v3,v4] (.node [v164,v0,v1,v2,v3,v4,v313] .nil .nil) .nil)) (.node [v180,v13,v0,v1,v2,v3,v4] (.node [v177,v0,v1,v2,v3,v4,v5] (.node [v177,v13,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v180,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v183,v35,v0,v1,v2,v3,v5] (.node [v945,v0,v1,v2,v3,v4,v5] (.node [v946,v0,v1,v2,v3,v4,v5] (.node [v947,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v183,v13,v0,v1,v2,v3,v4] (.node [v948,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v183,v184,v0,v2,v3,v4] (.node [v183,v184,v0,v1,v2,v3,v4] (.node [v183,v268,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v183,v184,v0,v2,v3,v4,v5] .nil .nil)))) (.node [v13,v13,v0,v1,v2,v3,v4] (.node [v183,v0,v1,v2,v3,v4,v323] (.node [v183,v0,v1,v2,v8,v3,v5] (.node [v183,v0,v1,v11,v2,v3,v4] (.node [v183,v0,v310,v2,v3,v4,v5] .nil .nil) .nil) (.node [v183,v0,v1,v2,v3,v4,v311] (.node [v183,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v191,v13,v0,v1,v2,v3,v4] (.node [v193,v0,v1,v2,v3,v4,v5] (.node [v193,v13,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v191,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v13,v198,v0,v1,v2,v3,v4] (.node [v13,v185,v0,v1,v2,v3,v4] (.node [v13,v270,v0,v1,v2,v3,v4] (.node [v13,v267,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v13,v200,v0,v1,v2,v3,v4] .nil .nil)) (.node [v13,v35,v0,v1,v2,v3,v5] (.node [v13,v35,v0,v1,v2,v3,v4] (.node [v13,v35,v0,v1,v2,v3] .nil .nil) .nil) (.node [v13,v271,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v164,v0,v310,v1,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v13,v100,v0,v1,v2,v3,v4] (.node [v13,v197,v0,v1,v3,v4,v5] (.node [v13,v64,v0,v1,v2,v3,v4] (.node [v13,v268,v0,v1,v2,v3,v4] (.node [v13,v202,v0,v1,v2,v3,v4] (.node [v13,v205,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v13,v57,v0,v1,v2,v3,v4] (.node [v13,v207,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v13,v197,v0,v1,v2,v3,v4] (.node [v13,v199,v0,v1,v2,v3,v4] (.node [v13,v210,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v13,v197,v0,v1,v3,v4] .nil .nil))) (.node [v13,v184,v0,v1,v2,v3,v4] (.node [v13,v6,v0,v1,v2,v3,v4] (.node [v13,v211,v0,v1,v2,v3,v4] (.node [v13,v208,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v13,v201,v0,v1,v2,v3,v4] (.node [v13,v206,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v13,v221,v0,v1,v2,v3,v4] (.node [v13,v9,v0,v1,v2,v3,v4] (.node [v13,v215,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v13,v312,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v13,v0,v174,v1,v2,v3,v4] (.node [v13,v0,v165,v1,v2,v3,v4] (.node [v13,v0,v225,v1,v2,v3,v4] (.node [v13,v0,v209,v1,v2,v3,v4] (.node [v13,v0,v176,v1,v2,v3,v4] .nil .nil) .nil) (.node [v13,v0,v186,v1,v2,v3,v4] (.node [v13,v0,v204,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v13,v0,v218,v1,v2,v3,v4] (.node [v13,v0,v223,v1,v2,v3,v4] (.node [v13,v0,v216,v1,v2,v3,v4] .nil .nil) .nil) (.node [v13,v0,v310,v1,v2,v3,v4] .nil .nil))) (.node [v13,v0,v1,v11,v3,v4,v5] (.node [v13,v0,v1,v227,v2,v3,v4] (.node [v13,v0,v1,v89,v2,v3,v4] (.node [v13,v0,v1,v181,v2,v3,v4] .nil .nil) .nil) (.node [v13,v0,v1,v11,v3,v4] (.node [v13,v0,v1,v11,v2,v3,v4] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v226,v3,v4] (.node [v13,v0,v1,v2,v217,v3,v4] (.node [v13,v0,v1,v2,v2,v3,v4] .nil .nil) .nil) (.node [v13,v0,v1,v2,v8,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v13,v0,v1,v2,v3,v4,v229] (.node [v13,v0,v1,v2,v3,v4,v222] (.node [v13,v0,v1,v2,v3,v224,v4] (.node [v13,v0,v1,v2,v171,v3,v4] (.node [v13,v0,v1,v2,v322,v3,v4] (.node [v13,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v220,v4] (.node [v13,v0,v1,v2,v3,v194,v4] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v3,v4] (.node [v13,v0,v1,v2,v3,v169,v4] (.node [v13,v0,v1,v2,v3,v355,v4] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v4,v192] .nil .nil))) (.node [v13,v0,v1,v2,v3,v4,v311] (.node [v13,v0,v1,v2,v3,v4,v126] (.node [v13,v0,v1,v2,v3,v4,v228] (.node [v13,v0,v1,v2,v3,v4,v219] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v4,v313] (.node [v13,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v3,v4,v365] (.node [v13,v0,v1,v2,v3,v4,v323] (.node [v13,v0,v1,v2,v3,v4,v128] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v4,v155] .nil .nil)))) (.node [v267,v268,v0,v1,v2,v4] (.node [v32,v0,v1,v2,v3,v4,v5] (.node [v30,v0,v1,v2,v3,v4,v5] (.node [v30,v0,v1,v2,v3,v4] (.node [v30,v0,v1,v2,v217,v3,v4] .nil .nil) .nil) (.node [v32,v0,v1,v2,v3,v4] (.node [v32,v0,v1,v2,v226,v3,v4] .nil .nil) .nil)) (.node [v267,v35,v0,v1,v2,v3,v5] (.node [v269,v0,v1,v2,v3,v4,v5] (.node [v269,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v267,v268,v0,v1,v2,v3,v4] .nil .nil))) (.node [v267,v0,v1,v2,v322,v4,v5] (.node [v267,v0,v1,v11,v2,v3,v4] (.node [v267,v208,v0,v1,v2,v4,v5] (.node [v267,v268,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v267,v0,v1,v2,v8,v3,v5] .nil .nil)) (.node [v267,v0,v1,v2,v4,v5,v229] (.node [v267,v0,v1,v2,v3,v4,v323] (.node [v267,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v270,v35,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v13,v0,v1,v2,v8,v3,v4] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v13,v40,v0,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v33,v0,v1,v2,v3,v4,v5] (.node [v29,v0,v1,v2,v3,v4] (.node [v270,v0,v1,v2,v3,v355,v5] (.node [v270,v199,v0,v1,v2,v3,v5] (.node [v270,v271,v0,v1,v2,v3,v5] (.node [v270,v271,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v270,v0,v1,v2,v8,v3,v5] (.node [v270,v0,v1,v11,v2,v3,v4] .nil .nil) .nil)) (.node [v270,v0,v1,v2,v3,v228,v5] (.node [v270,v0,v1,v2,v3,v4,v365] (.node [v270,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v949,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v950,v0,v1,v2,v3,v4,v5] (.node [v951,v0,v1,v2,v3,v4,v5] (.node [v29,v0,v1,v2,v3,v4,v5] (.node [v29,v0,v1,v2,v3,v4,v228] .nil .nil) .nil) (.node [v952,v0,v1,v2,v3,v4,v5] (.node [v953,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v34,v0,v1,v2,v3,v4,v155] (.node [v34,v0,v1,v2,v3,v4,v5] (.node [v34,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v33,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v954,v0,v1,v2,v3,v4,v5] (.node [v955,v0,v1,v2,v3,v4,v5] (.node [v956,v0,v1,v2,v3,v4,v5] (.node [v283,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v3,v4,v229] .nil .nil) .nil) (.node [v957,v0,v1,v2,v3,v4,v5] (.node [v958,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v277,v35,v0,v1,v2,v3,v5] (.node [v959,v0,v1,v2,v3,v4,v5] (.node [v960,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v277,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v961,v0,v1,v2,v3,v4,v5] (.node [v962,v0,v1,v2,v3,v4,v5] (.node [v285,v0,v1,v2,v3,v4,v5] (.node [v285,v35,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v963,v0,v1,v2,v3,v4,v5] (.node [v964,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v965,v0,v1,v2,v3,v4,v5] (.node [v288,v0,v1,v2,v3,v4,v5] (.node [v288,v35,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v185,v200,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v200,v201,v0,v1,v2,v3,v5] (.node [v291,v35,v0,v1,v2,v3,v5] (.node [v185,v0,v1,v2,v3,v4,v5] (.node [v185,v0,v218,v1,v2,v3,v5] (.node [v185,v0,v186,v1,v2,v3,v5] (.node [v185,v221,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v185,v0,v1,v2,v8,v3,v5] (.node [v185,v0,v1,v11,v2,v3,v4] .nil .nil) .nil)) (.node [v185,v186,v1,v2,v3,v5] (.node [v185,v186,v1,v2,v3,v4,v5] (.node [v185,v0,v1,v2,v3,v222,v5] .nil .nil) .nil) (.node [v966,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v293,v35,v0,v1,v2,v3,v5] (.node [v967,v0,v1,v2,v3,v4,v5] (.node [v968,v0,v1,v2,v3,v4,v5] (.node [v291,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v969,v0,v1,v2,v3,v4,v5] (.node [v970,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v200,v35,v0,v1,v2,v3,v5] (.node [v971,v0,v1,v2,v3,v4,v5] (.node [v293,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v200,v199,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v298,v35,v0,v1,v2,v3,v5] (.node [v200,v0,v1,v2,v8,v3,v5] (.node [v200,v221,v0,v1,v2,v3,v5] (.node [v200,v201,v0,v2,v3,v5] (.node [v200,v201,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v200,v0,v1,v11,v2,v3,v4] (.node [v200,v0,v218,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v200,v0,v1,v2,v3,v228,v5] (.node [v200,v0,v1,v2,v3,v219,v5] (.node [v200,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v972,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v198,v207,v0,v1,v3,v4,v5] (.node [v302,v0,v1,v2,v3,v4,v5] (.node [v302,v0,v1,v11,v2,v3,v4] (.node [v298,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v198,v35,v0,v1,v2,v3,v5] .nil .nil)) (.node [v198,v199,v0,v1,v3,v5] (.node [v198,v199,v0,v1,v3,v4,v5] (.node [v198,v199,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v198,v0,v1,v227,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v185,v35,v0,v1,v2,v3,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v35,v208,v0,v1,v2,v3,v5] (.node [v35,v205,v0,v1,v2,v3,v5] (.node [v303,v35,v0,v1,v2,v3,v5] (.node [v198,v0,v1,v2,v3,v228,v5] (.node [v198,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v305,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v3,v4,v5,v229] .nil .nil) .nil)) (.node [v35,v271,v0,v1,v2,v3,v5] (.node [v35,v35,v0,v1,v2,v3,v5] (.node [v303,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v35,v40,v0,v1,v2,v3,v5] .nil .nil))) (.node [v35,v57,v0,v1,v2,v3,v5] (.node [v35,v202,v0,v1,v2,v5] (.node [v35,v202,v0,v1,v2,v4,v5] (.node [v35,v202,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v35,v207,v0,v1,v2,v3,v5] (.node [v35,v268,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v35,v199,v0,v1,v2,v3,v5] (.node [v35,v210,v0,v1,v2,v3,v5] (.node [v35,v64,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v35,v197,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v35,v0,v287,v1,v2,v3,v5] (.node [v35,v215,v0,v1,v2,v3,v5] (.node [v35,v206,v0,v1,v2,v3,v5] (.node [v35,v6,v0,v1,v2,v3,v5] (.node [v35,v211,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v35,v184,v0,v1,v2,v3,v5] (.node [v35,v201,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v35,v97,v0,v1,v2,v3,v5] (.node [v35,v221,v0,v1,v2,v3,v5] (.node [v35,v9,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v35,v312,v0,v1,v2,v3,v5] .nil .nil))) (.node [v35,v0,v216,v1,v2,v3,v5] (.node [v35,v0,v204,v1,v2,v3,v5] (.node [v35,v0,v225,v1,v2,v3,v5] (.node [v35,v0,v209,v1,v2,v3,v5] .nil .nil) .nil) (.node [v35,v0,v165,v1,v2,v3,v5] (.node [v35,v0,v186,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v35,v0,v286,v1,v2,v3,v5] (.node [v35,v0,v218,v1,v2,v3,v5] (.node [v35,v0,v223,v1,v2,v3,v5] .nil .nil) .nil) (.node [v35,v0,v310,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v35,v0,v1,v2,v3,v228,v5] (.node [v35,v0,v1,v2,v8,v4,v5] (.node [v35,v0,v1,v11,v2,v3,v5] (.node [v35,v0,v1,v278,v2,v3,v5] (.node [v35,v0,v1,v227,v2,v3,v5] (.node [v35,v0,v1,v89,v2,v3,v5] .nil .nil) .nil) (.node [v35,v0,v1,v11,v2,v3,v4] (.node [v35,v0,v1,v11,v2,v3] .nil .nil) .nil)) (.node [v35,v0,v1,v2,v226,v3,v5] (.node [v35,v0,v1,v2,v217,v3,v5] (.node [v35,v0,v1,v2,v299,v3,v5] .nil .nil) .nil) (.node [v35,v0,v1,v2,v8,v3,v5] .nil .nil))) (.node [v35,v0,v1,v2,v3,v355,v5] (.node [v35,v0,v1,v2,v3,v3,v5] (.node [v35,v0,v1,v2,v322,v3,v5] (.node [v35,v0,v1,v2,v8,v5] .nil .nil) .nil) (.node [v35,v0,v1,v2,v3,v224,v5] (.node [v35,v0,v1,v2,v3,v220,v5] .nil .nil) .nil)) (.node [v35,v0,v1,v2,v3,v222,v5] (.node [v35,v0,v1,v2,v3,v167,v5] (.node [v35,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v35,v0,v1,v2,v3,v219,v5] .nil .nil)))) (.node [v342,v0,v1,v2,v3,v4,v5] (.node [v35,v0,v1,v2,v3,v5,v128] (.node [v35,v0,v1,v2,v3,v5,v304] (.node [v35,v0,v1,v2,v3,v5] (.node [v35,v0,v1,v2,v3,v126,v5] .nil .nil) .nil) (.node [v35,v0,v1,v2,v3,v5,v311] (.node [v35,v0,v1,v2,v3,v5,v313] .nil .nil) .nil)) (.node [v35,v0,v1,v2,v3,v5,v155] (.node [v35,v0,v1,v2,v3,v5,v365] (.node [v35,v0,v1,v2,v3,v5,v323] .nil .nil) .nil) (.node [v35,v0,v1,v2,v3,v5,v229] .nil .nil))) (.node [v44,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v3,v5] (.node [v45,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v3,v220,v5] .nil .nil) .nil) (.node [v44,v0,v1,v2,v3,v224,v5] .nil .nil)) (.node [v271,v0,v1,v11,v2,v3,v4] (.node [v271,v268,v0,v1,v2,v3,v4] (.node [v44,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v271,v0,v1,v2,v8,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v35,v0,v1,v294,v2,v3,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v198,v0,v1,v11,v2,v3,v4] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v270,v271,v0,v1,v2,v3] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v973,v0,v1,v2,v3,v4,v5] (.node [v974,v0,v1,v2,v3,v4,v5] (.node [v46,v0,v1,v2,v3,v4,v5] (.node [v271,v0,v1,v2,v3,v5,v365] (.node [v271,v0,v1,v2,v3,v4,v323] (.node [v271,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v975,v0,v1,v2,v3,v4,v5] (.node [v976,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v977,v0,v1,v2,v3,v4,v5] (.node [v46,v0,v1,v2,v3,v5,v323] (.node [v46,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v978,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v48,v0,v1,v2,v3,v5,v229] (.node [v43,v0,v1,v2,v3,v5,v155] (.node [v43,v0,v1,v2,v3,v5] (.node [v43,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v48,v0,v1,v2,v3,v5] (.node [v48,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v979,v0,v1,v2,v3,v4,v5] (.node [v980,v0,v1,v2,v3,v4,v5] (.node [v981,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v982,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v40,v9,v1,v2,v3,v4,v5] (.node [v983,v0,v1,v2,v3,v4,v5] (.node [v984,v0,v1,v2,v3,v4,v5] (.node [v985,v0,v1,v2,v3,v4,v5] (.node [v986,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v987,v0,v1,v2,v3,v4,v5] (.node [v988,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v40,v205,v0,v1,v2,v4,v5] (.node [v989,v0,v1,v2,v3,v4,v5] (.node [v990,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v40,v202,v0,v1,v2,v4,v5] .nil .nil))) (.node [v40,v0,v1,v2,v8,v5] (.node [v40,v0,v1,v11,v2,v3,v4] (.node [v40,v0,v223,v1,v2,v4,v5] (.node [v40,v0,v204,v1,v2,v4,v5] .nil .nil) .nil) (.node [v40,v0,v1,v2,v8,v4,v5] (.node [v40,v0,v1,v2,v8,v3,v5] .nil .nil) .nil)) (.node [v40,v0,v1,v2,v3,v140,v5] (.node [v40,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v3,v138,v5] .nil .nil) .nil) (.node [v40,v0,v1,v2,v220,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v991,v0,v1,v2,v3,v4,v5] (.node [v205,v9,v0,v1,v2,v4,v5] (.node [v992,v0,v1,v2,v3,v4,v5] (.node [v369,v0,v1,v2,v8,v3,v5] (.node [v993,v0,v1,v2,v3,v4,v5] (.node [v40,v204,v1,v2,v4,v5] .nil .nil) .nil) (.node [v994,v0,v1,v2,v3,v4,v5] (.node [v369,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v205,v206,v0,v2,v3,v4,v5] (.node [v205,v206,v0,v1,v2,v4,v5] (.node [v995,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v205,v206,v0,v2,v4,v5] .nil .nil))) (.node [v205,v0,v1,v2,v3,v93,v5] (.node [v205,v0,v1,v2,v8,v3,v5] (.node [v205,v0,v1,v11,v2,v3,v4] (.node [v205,v0,v223,v2,v3,v4,v5] .nil .nil) .nil) (.node [v205,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v1,v2,v3,v87,v5] .nil .nil) .nil)) (.node [v371,v0,v1,v2,v8,v3,v5] (.node [v996,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v1,v2,v224,v4,v5] .nil .nil) .nil) (.node [v371,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v308,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v1,v2,v4,v126,v5] (.node [v202,v0,v1,v11,v2,v3,v4] (.node [v202,v9,v0,v1,v2,v4,v5] (.node [v997,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v202,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v1,v2,v8,v3,v5] .nil .nil) .nil)) (.node [v49,v0,v1,v2,v4,v222,v5] (.node [v49,v0,v1,v2,v3,v4,v5] (.node [v998,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v49,v0,v1,v2,v4,v5] .nil .nil))) (.node [v268,v0,v1,v11,v2,v3,v4] (.node [v268,v0,v165,v1,v2,v3,v4] (.node [v376,v0,v1,v2,v3,v4,v5] (.node [v376,v0,v1,v11,v2,v3,v4] .nil .nil) .nil) (.node [v268,v0,v310,v1,v2,v3,v4] .nil .nil)) (.node [v268,v0,v1,v2,v322,v3,v4] (.node [v268,v0,v1,v2,v52,v3,v5] (.node [v268,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v268,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v40,v204,v1,v2,v3,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v999,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v2,v75,v3,v5] (.node [v207,v208,v0,v1,v3,v4,v5] (.node [v268,v0,v1,v2,v4,v5,v323] (.node [v268,v0,v1,v2,v3,v55,v5] (.node [v268,v0,v1,v2,v3,v4,v365] .nil .nil) .nil) (.node [v207,v208,v0,v1,v2,v4,v5] (.node [v307,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v207,v0,v1,v11,v2,v3,v4] (.node [v207,v0,v1,v89,v3,v4,v5] (.node [v207,v208,v0,v1,v4,v5] .nil .nil) .nil) (.node [v207,v0,v1,v2,v8,v3,v5] .nil .nil))) (.node [v379,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v2,v4,v5,v229] (.node [v207,v0,v1,v2,v3,v80,v5] (.node [v207,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v380,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v3,v4,v228,v5] .nil .nil) .nil)) (.node [v50,v0,v1,v2,v4,v5] (.node [v50,v0,v1,v2,v3,v4,v5] (.node [v381,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v50,v0,v1,v2,v4,v5,v155] .nil .nil)))) (.node [v56,v0,v1,v2,v8,v3,v5] (.node [v53,v0,v1,v8,v3,v4,v5] (.node [v387,v0,v1,v2,v3,v4,v5] (.node [v1000,v0,v1,v2,v3,v4,v5] (.node [v309,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v53,v0,v1,v2,v3,v4,v5] (.node [v53,v0,v1,v2,v8,v3,v5] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v8,v3] (.node [v53,v0,v1,v3,v4,v5] (.node [v53,v0,v1,v8,v3,v5] .nil .nil) .nil) (.node [v56,v0,v1,v2,v8,v3,v4] .nil .nil))) (.node [v1001,v0,v1,v2,v3,v4,v5] (.node [v1002,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1003,v0,v1,v2,v3,v4,v5] (.node [v1004,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1005,v0,v1,v2,v3,v4,v5] (.node [v1006,v0,v1,v2,v3,v4,v5] (.node [v1007,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1008,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v1009,v0,v1,v2,v3,v4,v5] (.node [v57,v0,v1,v2,v3,v4,v153] (.node [v57,v0,v1,v11,v2,v3,v4] (.node [v1010,v0,v1,v2,v3,v4,v5] (.node [v1011,v0,v1,v2,v3,v4,v5] (.node [v1012,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v57,v0,v216,v2,v3,v4,v5] (.node [v57,v215,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v57,v0,v1,v2,v8,v3,v5] (.node [v57,v0,v1,v2,v151,v3,v4] (.node [v57,v0,v1,v2,v150,v3,v5] .nil .nil) .nil) (.node [v57,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v402,v0,v1,v2,v3,v4,v5] (.node [v57,v1,v2,v3,v4,v5,v155] (.node [v57,v0,v2,v3,v4,v5,v155] (.node [v57,v0,v1,v2,v3,v156,v5] .nil .nil) .nil) (.node [v403,v0,v1,v2,v3,v4,v5] (.node [v57,v2,v3,v4,v5,v155] .nil .nil) .nil)) (.node [v1013,v0,v1,v2,v3,v4,v5] (.node [v405,v0,v1,v2,v3,v4,v5] (.node [v406,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1014,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v64,v0,v1,v2,v143,v3,v4] (.node [v64,v0,v209,v1,v3,v4,v5] (.node [v64,v210,v0,v1,v3,v4,v5] (.node [v1015,v0,v1,v2,v3,v4,v5] (.node [v1016,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v64,v6,v1,v2,v3,v4,v5] (.node [v64,v197,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v64,v0,v1,v11,v3,v4] (.node [v64,v0,v1,v11,v2,v3,v4] (.node [v64,v0,v225,v1,v3,v4,v5] .nil .nil) .nil) (.node [v64,v0,v1,v11,v3,v4,v5] .nil .nil))) (.node [v64,v209,v1,v2,v3,v4,v5] (.node [v64,v0,v1,v2,v3,v4,v145] (.node [v64,v0,v1,v2,v3,v4,v5] (.node [v64,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v64,v0,v1,v217,v3,v4,v5] .nil .nil)) (.node [v409,v0,v1,v2,v3,v4,v5] (.node [v409,v0,v1,v11,v2,v3,v4] (.node [v64,v209,v1,v3,v4,v5] .nil .nil) .nil) (.node [v1017,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v1018,v0,v1,v2,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v268,v0,v1,v2,v3,v4,v313] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v394,v0,v1,v2,v8,v3,v5] (.node [v210,v0,v1,v2,v104,v3,v4] (.node [v210,v211,v0,v2,v3,v4,v5] (.node [v1019,v0,v1,v2,v3,v4,v5] (.node [v1020,v0,v1,v2,v3,v4,v5] (.node [v1021,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v210,v211,v0,v1,v3,v4,v5] (.node [v1022,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v210,v0,v225,v2,v3,v4,v5] (.node [v210,v6,v0,v1,v3,v4,v5] (.node [v210,v211,v0,v3,v4,v5] .nil .nil) .nil) (.node [v210,v0,v1,v11,v2,v3,v4] .nil .nil))) (.node [v413,v0,v1,v2,v3,v4,v5] (.node [v210,v0,v1,v2,v3,v4,v101] (.node [v210,v0,v1,v2,v3,v4,v5] (.node [v210,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v413,v0,v1,v11,v2,v3,v4] (.node [v210,v0,v1,v226,v3,v4,v5] .nil .nil) .nil)) (.node [v1023,v0,v1,v2,v3,v4,v5] (.node [v1024,v0,v1,v2,v3,v4,v5] (.node [v1025,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1026,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v199,v0,v1,v2,v3,v5,v365] (.node [v199,v0,v1,v2,v68,v3,v4] (.node [v199,v0,v218,v1,v2,v3,v5] (.node [v199,v0,v186,v1,v2,v3,v5] (.node [v394,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v199,v0,v1,v11,v2,v3,v4] (.node [v199,v0,v1,v227,v2,v3,v5] .nil .nil) .nil)) (.node [v199,v0,v1,v2,v3,v4,v72] (.node [v199,v0,v1,v2,v3,v4,v5] (.node [v199,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v199,v0,v1,v2,v3,v222,v5] .nil .nil))) (.node [v65,v0,v1,v2,v3,v5] (.node [v65,v0,v1,v11,v2,v3,v4] (.node [v65,v0,v1,v11,v2,v3] (.node [v199,v0,v1,v3,v4,v228,v5] .nil .nil) .nil) (.node [v65,v0,v1,v2,v3,v4,v5] (.node [v65,v0,v1,v11,v2,v3,v5] .nil .nil) .nil)) (.node [v197,v0,v1,v11,v2,v3,v4] (.node [v197,v6,v0,v1,v3,v4,v5] (.node [v1027,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v197,v0,v1,v2,v8,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v1028,v0,v1,v2,v3,v4,v5] (.node [v208,v0,v1,v2,v3,v4,v5] (.node [v214,v0,v1,v2,v3,v4,v5] (.node [v63,v0,v1,v3,v4,v5] (.node [v63,v0,v1,v2,v3,v4,v5] (.node [v197,v0,v1,v3,v4,v5,v128] .nil .nil) .nil) (.node [v213,v0,v1,v2,v3,v4,v5] (.node [v63,v0,v1,v3,v4,v5,v313] .nil .nil) .nil)) (.node [v208,v0,v1,v76,v2,v3,v4] (.node [v208,v0,v1,v11,v2,v3,v4] (.node [v208,v0,v1,v89,v2,v4,v5] .nil .nil) .nil) (.node [v208,v0,v1,v2,v8,v3,v5] .nil .nil))) (.node [v67,v0,v1,v2,v3,v4,v5] (.node [v208,v0,v1,v3,v4,v5,v229] (.node [v208,v0,v1,v2,v4,v5,v323] (.node [v208,v0,v1,v2,v3,v4,v81] .nil .nil) .nil) (.node [v424,v0,v1,v2,v3,v4,v5] (.node [v425,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1029,v0,v1,v2,v3,v4,v5] (.node [v67,v0,v1,v3,v4,v5,v155] (.node [v67,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v430,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1030,v0,v1,v2,v3,v4,v5] (.node [v66,v0,v1,v2,v4,v5] (.node [v66,v0,v1,v11,v2,v4] (.node [v66,v0,v1,v11,v2,v3,v4] (.node [v212,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v66,v0,v1,v2,v3,v4,v5] (.node [v66,v0,v1,v11,v2,v4,v5] .nil .nil) .nil)) (.node [v1031,v0,v1,v2,v3,v4,v5] (.node [v1032,v0,v1,v2,v3,v4,v5] (.node [v438,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1033,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1034,v0,v1,v2,v3,v4,v5] (.node [v414,v0,v1,v11,v2,v3,v4] (.node [v1035,v0,v1,v2,v3,v4,v5] (.node [v1036,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v414,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v211,v0,v223,v2,v3,v4,v5] (.node [v211,v0,v225,v1,v3,v4,v5] (.node [v211,v206,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v211,v0,v1,v103,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v197,v0,v1,v2,v3,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v6,v1,v2,v217,v3,v4,v5] (.node [v6,v0,v209,v1,v3,v4,v5] (.node [v416,v0,v1,v2,v3,v4,v5] (.node [v211,v0,v1,v2,v3,v107,v5] (.node [v211,v0,v1,v2,v3,v4,v5] (.node [v211,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v440,v0,v1,v2,v3,v4,v5] (.node [v211,v0,v2,v226,v3,v4,v5] .nil .nil) .nil)) (.node [v447,v0,v1,v2,v3,v4,v5] (.node [v447,v0,v1,v11,v2,v3,v4] (.node [v1037,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v6,v9,v1,v2,v3,v4,v5] .nil .nil))) (.node [v6,v0,v1,v2,v8,v3,v5] (.node [v6,v0,v1,v11,v2,v3,v4] (.node [v6,v0,v1,v139,v2,v3,v5] (.node [v6,v0,v225,v1,v3,v4,v5] .nil .nil) .nil) (.node [v6,v0,v1,v11,v3,v4,v5] (.node [v6,v0,v1,v11,v3,v4] .nil .nil) .nil)) (.node [v6,v0,v1,v217,v3,v4,v5] (.node [v6,v0,v1,v2,v3,v144,v5] (.node [v6,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v6,v204,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v372,v0,v1,v2,v3,v4,v5] (.node [v455,v0,v1,v2,v3,v4,v5] (.node [v452,v0,v1,v2,v3,v4,v5] (.node [v1038,v0,v1,v2,v3,v4,v5] (.node [v6,v1,v217,v3,v4,v5] .nil .nil) .nil) (.node [v449,v0,v1,v2,v3,v4,v5] (.node [v1039,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v457,v0,v1,v2,v3,v4,v5] (.node [v454,v0,v1,v2,v3,v4,v5] (.node [v417,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v372,v0,v1,v2,v8,v3,v5] .nil .nil))) (.node [v206,v0,v1,v11,v2,v3,v4] (.node [v206,v0,v225,v2,v3,v4,v5] (.node [v1040,v0,v1,v2,v3,v4,v5] (.node [v1041,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v206,v0,v1,v86,v2,v3,v4] (.node [v206,v0,v223,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v206,v0,v1,v2,v3,v4,v92] (.node [v206,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v206,v0,v2,v3,v224,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v1042,v0,v1,v2,v3,v4,v5] (.node [v1043,v0,v1,v2,v3,v4,v5] (.node [v201,v0,v1,v11,v2,v3,v4] (.node [v1044,v0,v1,v2,v3,v4,v5] (.node [v1045,v0,v1,v2,v3,v4,v5] (.node [v465,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v201,v0,v218,v1,v2,v3,v5] (.node [v201,v0,v186,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v201,v0,v1,v2,v3,v222,v5] (.node [v201,v0,v1,v2,v3,v4,v5] (.node [v201,v0,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v201,v0,v2,v3,v4,v219,v5] .nil .nil))) (.node [v184,v0,v1,v2,v8,v3,v5] (.node [v184,v0,v165,v1,v2,v3,v4] (.node [v1046,v0,v1,v2,v3,v4,v5] (.node [v1047,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v184,v0,v1,v11,v2,v3,v4] (.node [v184,v0,v310,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v184,v0,v2,v3,v4,v5,v311] (.node [v184,v0,v1,v2,v3,v4,v313] (.node [v184,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1048,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v74,v0,v2,v3,v4,v5] (.node [v215,v216,v1,v2,v3,v4,v5] (.node [v215,v0,v1,v2,v8,v3,v5] (.node [v215,v0,v1,v11,v2,v3,v4] (.node [v215,v0,v216,v2,v3,v4,v5] .nil .nil) .nil) (.node [v215,v0,v2,v3,v4,v5,v155] (.node [v215,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v296,v0,v1,v2,v3,v4,v5] (.node [v1049,v0,v1,v2,v3,v4,v5] (.node [v215,v216,v2,v3,v4,v5] .nil .nil) .nil) (.node [v74,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1050,v0,v1,v2,v3,v4,v5] (.node [v188,v0,v1,v2,v3,v4,v5] (.node [v1051,v0,v1,v2,v3,v4,v5] (.node [v74,v0,v2,v3,v4,v5,v229] .nil .nil) .nil) (.node [v1052,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1053,v0,v1,v2,v3,v4,v5] (.node [v1054,v0,v1,v2,v3,v4,v5] (.node [v1055,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1056,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v374,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v211,v0,v1,v11,v2,v3,v4] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v1057,v0,v1,v2,v3,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v271,v0,v1,v2,v3,v355,v4] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v473,v0,v1,v2,v3,v4,v5] (.node [v9,v0,v1,v2,v8,v3,v5] (.node [v1058,v0,v1,v2,v3,v4,v5] (.node [v1059,v0,v1,v2,v3,v4,v5] (.node [v1060,v0,v1,v2,v3,v4,v5] (.node [v1061,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v469,v0,v1,v2,v3,v4,v5] (.node [v469,v0,v1,v2,v8,v3,v5] .nil .nil) .nil)) (.node [v9,v0,v223,v1,v2,v4,v5] (.node [v9,v0,v135,v1,v2,v3,v4] (.node [v9,v0,v204,v1,v2,v4,v5] .nil .nil) .nil) (.node [v9,v0,v1,v11,v2,v3,v4] .nil .nil))) (.node [v9,v209,v1,v2,v3,v4,v5] (.node [v9,v0,v1,v2,v3,v4,v5] (.node [v9,v0,v1,v2,v8,v5] (.node [v9,v0,v1,v2,v8,v4,v5] .nil .nil) .nil) (.node [v9,v0,v1,v2,v220,v4,v5] (.node [v9,v0,v1,v2,v3,v4,v141] .nil .nil) .nil)) (.node [v1062,v0,v1,v2,v3,v4,v5] (.node [v9,v1,v2,v220,v4,v5] (.node [v9,v1,v2,v3,v220,v4,v5] .nil .nil) .nil) (.node [v474,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v221,v0,v1,v2,v8,v3,v5] (.node [v1063,v0,v1,v2,v3,v4,v5] (.node [v476,v0,v1,v2,v3,v4,v5] (.node [v1064,v0,v1,v2,v3,v4,v5] (.node [v377,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1065,v0,v1,v2,v3,v4,v5] (.node [v1066,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v221,v0,v218,v1,v2,v3,v5] (.node [v221,v0,v186,v1,v2,v3,v5] (.node [v1067,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v221,v0,v1,v11,v2,v3,v4] .nil .nil))) (.node [v1068,v0,v1,v2,v3,v4,v5] (.node [v221,v1,v2,v3,v4,v222,v5] (.node [v221,v0,v1,v2,v3,v222,v5] (.node [v221,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1069,v0,v1,v2,v3,v4,v5] (.node [v221,v1,v2,v3,v222,v5] .nil .nil) .nil)) (.node [v1070,v0,v1,v2,v3,v4,v5] (.node [v97,v0,v1,v2,v3,v4,v5] (.node [v1071,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v481,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v73,v1,v2,v3,v4,v5,v229] (.node [v1072,v0,v1,v2,v3,v4,v5] (.node [v312,v0,v1,v2,v8,v3,v5] (.node [v312,v0,v165,v1,v2,v3,v4] (.node [v482,v0,v1,v2,v3,v4,v5] (.node [v94,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v312,v0,v1,v11,v2,v3,v4] (.node [v312,v0,v310,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v312,v1,v2,v3,v4,v5,v313] (.node [v312,v0,v1,v2,v3,v4,v313] (.node [v312,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v312,v1,v2,v3,v4,v313] .nil .nil))) (.node [v1073,v0,v1,v2,v3,v4,v5] (.node [v480,v0,v1,v2,v3,v4,v5] (.node [v1074,v0,v1,v2,v3,v4,v5] (.node [v1075,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v484,v0,v1,v2,v3,v4,v5] (.node [v100,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v73,v0,v1,v2,v3,v4,v5] (.node [v1076,v0,v1,v2,v3,v4,v5] (.node [v98,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v73,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1077,v1,v2,v3,v4,v5] (.node [v0,v176,v1,v2,v3,v4,v5] (.node [v0,v1078,v1,v2,v3,v4,v5] (.node [v0,v1079,v1,v2,v3,v4,v5] (.node [v0,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1080,v1,v2,v3,v4,v5] (.node [v0,v1081,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v178,v1,v2,v3,v4,v5] (.node [v0,v1082,v1,v2,v3,v4,v5] (.node [v0,v1083,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v287,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v367,v1,v2,v3,v4,v5] (.node [v0,v289,v1,v2,v3,v4,v5] (.node [v0,v1084,v1,v2,v3,v4,v5] (.node [v0,v1085,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1086,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1087,v1,v2,v3,v4,v5] (.node [v0,v1088,v1,v2,v3,v4,v5] (.node [v0,v1089,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v368,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v1090,v0,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v504,v1,v11,v2,v3,v4] (.node [v0,v1091,v1,v2,v3,v4,v5] (.node [v0,v408,v1,v2,v3,v4,v5] (.node [v0,v1092,v1,v2,v3,v4,v5] (.node [v0,v1093,v1,v2,v3,v4,v5] (.node [v0,v496,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1094,v1,v2,v3,v4,v5] (.node [v0,v1095,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v407,v1,v2,v3,v4,v5] (.node [v0,v1096,v1,v2,v3,v4,v5] (.node [v0,v1097,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1098,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v209,v1,v2,v8,v3,v5] (.node [v0,v410,v1,v2,v3,v4,v5] (.node [v0,v410,v1,v11,v2,v3,v4] (.node [v0,v1099,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v209,v1,v11,v2,v3,v4] (.node [v0,v1100,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1101,v1,v2,v3,v4,v5] (.node [v0,v505,v1,v2,v3,v4,v5] (.node [v0,v209,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1102,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1103,v1,v2,v3,v4,v5] (.node [v0,v225,v1,v226,v3,v4,v5] (.node [v0,v225,v1,v11,v2,v3,v4] (.node [v0,v225,v223,v2,v3,v4,v5] (.node [v0,v504,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v225,v1,v2,v3,v4,v5] (.node [v0,v225,v1,v2,v8,v3,v5] .nil .nil) .nil)) (.node [v0,v1104,v1,v2,v3,v4,v5] (.node [v0,v225,v226,v3,v4,v5] (.node [v0,v225,v2,v226,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1105,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v370,v1,v2,v8,v3,v5] (.node [v0,v509,v1,v2,v3,v4,v5] (.node [v0,v1106,v1,v2,v3,v4,v5] (.node [v0,v507,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1107,v1,v2,v3,v4,v5] (.node [v0,v1108,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1109,v1,v2,v3,v4,v5] (.node [v0,v1110,v1,v2,v3,v4,v5] (.node [v0,v370,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v204,v1,v11,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v216,v1,v2,v3,v4,v5] (.node [v0,v1111,v1,v2,v3,v4,v5] (.node [v0,v186,v1,v11,v2,v3,v4] (.node [v0,v514,v1,v2,v3,v4,v5] (.node [v0,v1112,v1,v2,v3,v4,v5] (.node [v0,v204,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1113,v1,v2,v3,v4,v5] (.node [v0,v1114,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v186,v1,v2,v3,v219,v5] (.node [v0,v186,v1,v2,v3,v4,v5] (.node [v0,v186,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v0,v186,v1,v2,v3,v228,v5] .nil .nil))) (.node [v0,v165,v1,v2,v3,v4,v311] (.node [v0,v165,v1,v11,v2,v3,v4] (.node [v0,v1115,v1,v2,v3,v4,v5] (.node [v0,v1116,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v165,v1,v2,v3,v4,v5] (.node [v0,v165,v1,v2,v8,v3,v5] .nil .nil) .nil)) (.node [v0,v216,v1,v11,v2,v3,v4] (.node [v0,v1117,v1,v2,v3,v4,v5] (.node [v0,v165,v1,v2,v3,v4,v323] .nil .nil) .nil) (.node [v0,v216,v1,v2,v8,v3,v5] .nil .nil)))) (.node [v0,v1118,v1,v2,v3,v4,v5] (.node [v0,v1119,v1,v2,v3,v4,v5] (.node [v0,v1120,v1,v2,v3,v4,v5] (.node [v0,v82,v1,v2,v3,v4,v5] (.node [v0,v1121,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1122,v1,v2,v3,v4,v5] (.node [v0,v1123,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1124,v1,v2,v3,v4,v5] (.node [v0,v1125,v1,v2,v3,v4,v5] (.node [v0,v1126,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1127,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v135,v1,v2,v3,v4,v5] (.node [v0,v1128,v1,v2,v3,v4,v5] (.node [v0,v1129,v1,v2,v3,v4,v5] (.node [v0,v1130,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v135,v1,v2,v3,v4] .nil .nil)) (.node [v0,v523,v1,v2,v3,v4,v5] (.node [v0,v523,v1,v2,v8,v3,v5] (.node [v0,v1131,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1132,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v204,v1,v2,v8,v3,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v0,v497,v1,v2,v3,v4,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v218,v2,v3,v219,v5] (.node [v0,v525,v1,v2,v3,v4,v5] (.node [v0,v1133,v1,v2,v3,v4,v5] (.node [v0,v223,v1,v2,v224,v4,v5] (.node [v0,v223,v1,v2,v3,v4,v5] (.node [v0,v223,v1,v2,v8,v3,v5] .nil .nil) .nil) (.node [v0,v223,v2,v224,v4,v5] (.node [v0,v223,v2,v3,v224,v4,v5] .nil .nil) .nil)) (.node [v0,v526,v1,v2,v3,v4,v5] (.node [v0,v1134,v1,v2,v3,v4,v5] (.node [v0,v1135,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1136,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v218,v1,v2,v8,v3,v5] (.node [v0,v1137,v1,v2,v3,v4,v5] (.node [v0,v1138,v1,v2,v3,v4,v5] (.node [v0,v1139,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v218,v1,v11,v2,v3,v4] (.node [v0,v1140,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v218,v1,v2,v3,v228,v5] (.node [v0,v218,v1,v2,v3,v219,v5] (.node [v0,v218,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v218,v2,v3,v4,v219,v5] .nil .nil)))) (.node [v0,v310,v1,v2,v8,v3,v5] (.node [v0,v533,v1,v2,v3,v4,v5] (.node [v0,v1141,v1,v2,v3,v4,v5] (.node [v0,v1142,v1,v2,v3,v4,v5] (.node [v0,v1143,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1144,v1,v2,v3,v4,v5] (.node [v0,v286,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1145,v1,v2,v3,v4,v5] (.node [v0,v1146,v1,v2,v3,v4,v5] (.node [v0,v1147,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v310,v1,v11,v2,v3,v4] .nil .nil))) (.node [v0,v1148,v1,v2,v3,v4,v5] (.node [v0,v310,v1,v2,v3,v4,v323] (.node [v0,v310,v1,v2,v3,v4,v311] (.node [v0,v310,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v310,v2,v3,v4,v311] (.node [v0,v310,v2,v3,v4,v5,v311] .nil .nil) .nil)) (.node [v0,v536,v1,v2,v3,v4,v5] (.node [v0,v1149,v1,v2,v3,v4,v5] (.node [v0,v1150,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v174,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v1,v1151,v2,v3,v4,v5] (.node [v0,v1,v1152,v2,v3,v4,v5] (.node [v0,v88,v2,v3,v4,v5,v229] (.node [v0,v1153,v1,v2,v3,v4,v5] (.node [v0,v1154,v1,v2,v3,v4,v5] (.node [v0,v1155,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v88,v2,v3,v4,v5] (.node [v0,v88,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1156,v2,v3,v4,v5] (.node [v0,v1,v1157,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1158,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v1159,v2,v3,v4,v5] (.node [v0,v1,v1160,v2,v3,v4,v5] (.node [v0,v1,v1161,v2,v3,v4,v5] (.node [v0,v1,v181,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v294,v2,v3,v4,v5] (.node [v0,v1,v190,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v297,v2,v3,v4,v5] (.node [v0,v1,v1162,v2,v3,v4,v5] (.node [v0,v1,v1163,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1164,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v103,v2,v3,v4,v5] (.node [v0,v1,v1165,v2,v3,v4,v5] (.node [v0,v1,v1166,v2,v3,v4,v5] (.node [v0,v1,v86,v2,v3,v4,v5] (.node [v0,v1,v86,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v534,v2,v3,v4,v5] (.node [v0,v1,v373,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v139,v2,v3,v5] (.node [v0,v1,v139,v2,v3,v4,v5] (.node [v0,v1,v1167,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1168,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v530,v2,v3,v4,v5] (.node [v0,v1,v1169,v2,v3,v4,v5] (.node [v0,v1,v1170,v2,v3,v4,v5] (.node [v0,v1,v103,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v415,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v569,v2,v3,v4,v5] (.node [v0,v1,v569,v2,v8,v3,v5] (.node [v0,v1,v1171,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v571,v11,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v1172,v1,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v227,v3,v4,v228,v5] (.node [v0,v1,v1173,v2,v3,v4,v5] (.node [v0,v1,v89,v4,v5,v229] (.node [v0,v1,v89,v2,v3,v4,v5] (.node [v0,v1,v89,v2,v8,v3,v5] (.node [v0,v1,v89,v11,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v89,v3,v4,v5,v229] (.node [v0,v1,v89,v2,v4,v5,v229] .nil .nil) .nil)) (.node [v0,v1,v1174,v2,v3,v4,v5] (.node [v0,v1,v1175,v2,v3,v4,v5] (.node [v0,v1,v573,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v577,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v579,v2,v3,v4,v5] (.node [v0,v1,v578,v2,v3,v4,v5] (.node [v0,v1,v1176,v2,v3,v4,v5] (.node [v0,v1,v1177,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v579,v11,v2,v3,v4] (.node [v0,v1,v575,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v227,v2,v3,v4,v5] (.node [v0,v1,v227,v2,v8,v3,v5] (.node [v0,v1,v227,v11,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v227,v2,v3,v228,v5] .nil .nil)))) (.node [v0,v1,v11,v11,v2,v3,v4] (.node [v0,v1,v581,v2,v3,v4,v5] (.node [v0,v1,v580,v2,v3,v4,v5] (.node [v0,v1,v1178,v2,v3,v4,v5] (.node [v0,v1,v227,v3,v228,v5] .nil .nil) .nil) (.node [v0,v1,v278,v2,v3,v4,v5] (.node [v0,v1,v1179,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1180,v2,v3,v4,v5] (.node [v0,v1,v1181,v2,v3,v4,v5] (.node [v0,v1,v574,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1182,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v11,v2,v8,v3] (.node [v0,v1,v11,v2,v217,v3,v4] (.node [v0,v1,v11,v2,v84,v3,v4] (.node [v0,v1,v11,v2,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v11,v2,v226,v3,v4] (.node [v0,v1,v11,v2,v152,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v11,v2,v322,v3,v4] (.node [v0,v1,v11,v2,v8,v3,v5] (.node [v0,v1,v11,v2,v8,v3,v4] .nil .nil) .nil) (.node [v0,v1,v11,v2,v3,v220,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v11,v3,v4,v128] (.node [v0,v1,v11,v2,v3,v4,v128] (.node [v0,v1,v11,v2,v3,v4,v228] (.node [v0,v1,v11,v2,v3,v4,v222] (.node [v0,v1,v11,v2,v3,v4] (.node [v0,v1,v11,v2,v3,v355,v4] .nil .nil) .nil) (.node [v0,v1,v11,v2,v3,v4,v24] (.node [v0,v1,v11,v2,v3,v4,v219] .nil .nil) .nil)) (.node [v0,v1,v11,v2,v3,v4,v313] (.node [v0,v1,v11,v2,v3,v4,v5] (.node [v0,v1,v11,v2,v3,v4,v126] .nil .nil) .nil) (.node [v0,v1,v11,v2,v3,v4,v311] .nil .nil))) (.node [v0,v1,v11,v2,v3,v24] (.node [v0,v1,v11,v2,v3,v4,v365] (.node [v0,v1,v11,v2,v3,v4,v323] (.node [v0,v1,v11,v2,v3,v4,v25] .nil .nil) .nil) (.node [v0,v1,v11,v2,v3,v4,v229] (.node [v0,v1,v11,v2,v3,v4,v155] .nil .nil) .nil)) (.node [v0,v1,v11,v2,v4,v25] (.node [v0,v1,v11,v2,v4,v5,v25] (.node [v0,v1,v11,v2,v3,v24,v5] .nil .nil) .nil) (.node [v0,v1,v11,v3,v4,v5,v128] .nil .nil)))) (.node [v0,v1,v233,v2,v3,v4,v5] (.node [v0,v1,v99,v2,v3,v4,v5] (.node [v0,v1,v230,v2,v3,v4,v5] (.node [v0,v1,v76,v2,v3,v4,v5] (.node [v0,v1,v76,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v231,v2,v3,v4,v5] (.node [v0,v1,v232,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v235,v2,v3,v4,v5] (.node [v0,v1,v99,v3,v4,v5,v313] (.node [v0,v1,v99,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v234,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v61,v3,v4,v5] (.node [v0,v1,v61,v2,v3,v4,v5] (.node [v0,v1,v236,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v61,v3,v4,v5,v155] .nil .nil)) (.node [v0,v1,v2,v1183,v3,v4,v5] (.node [v0,v1,v2,v1184,v3,v4,v5] (.node [v0,v1,v2,v1185,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v594,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v11,v2,v3,v224,v4] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v571,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v223,v1,v11,v2,v3,v4] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v598,v3,v4,v5] (.node [v0,v1,v2,v1186,v3,v4,v5] (.node [v0,v1,v2,v588,v3,v4,v5] (.node [v0,v1,v2,v248,v3,v4,v5] (.node [v0,v1,v2,v245,v3,v4,v5] (.node [v0,v1,v2,v246,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v68,v3,v4,v5] (.node [v0,v1,v2,v68,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v299,v3,v4,v5] (.node [v0,v1,v2,v1187,v3,v4,v5] (.node [v0,v1,v2,v1188,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1189,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v446,v3,v4,v5] (.node [v0,v1,v2,v597,v3,v4,v5] (.node [v0,v1,v2,v104,v3,v4,v5] (.node [v0,v1,v2,v104,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v596,v3,v4,v5] (.node [v0,v1,v2,v1190,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v143,v3,v4] (.node [v0,v1,v2,v1191,v3,v4,v5] (.node [v0,v1,v2,v1192,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v143,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1193,v3,v4,v5] (.node [v0,v1,v2,v150,v3,v5] (.node [v0,v1,v2,v599,v3,v4,v5] (.node [v0,v1,v2,v600,v3,v4,v5] (.node [v0,v1,v2,v595,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v150,v3,v4,v5] (.node [v0,v1,v2,v1194,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1195,v3,v4,v5] (.node [v0,v1,v2,v151,v3,v4,v5] (.node [v0,v1,v2,v151,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v662,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v161,v3,v4,v5] (.node [v0,v1,v2,v1196,v3,v4,v5] (.node [v0,v1,v2,v1197,v3,v4,v5] (.node [v0,v1,v2,v1198,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v161,v3,v4] (.node [v0,v1,v2,v161,v217,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v450,v3,v4,v5] (.node [v0,v1,v2,v602,v3,v4,v5] (.node [v0,v1,v2,v84,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v451,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v8,v3,v220,v5] (.node [v0,v1,v2,v601,v3,v4,v5] (.node [v0,v1,v2,v1199,v3,v4,v5] (.node [v0,v1,v2,v1200,v3,v4,v5] (.node [v0,v1,v2,v671,v3,v4,v5] (.node [v0,v1,v2,v217,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1201,v3,v4,v5] (.node [v0,v1,v2,v1202,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v102,v3,v4,v5] (.node [v0,v1,v2,v102,v3,v4] (.node [v0,v1,v2,v102,v226,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v152,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v678,v3,v4,v5] (.node [v0,v1,v2,v226,v8,v3,v5] (.node [v0,v1,v2,v503,v3,v4,v5] (.node [v0,v1,v2,v506,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v678,v8,v3,v5] (.node [v0,v1,v2,v226,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v8,v3,v3,v5] (.node [v0,v1,v2,v8,v322,v3,v5] (.node [v0,v1,v2,v8,v8,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v8,v3,v96,v5] .nil .nil)))) (.node [v0,v1,v2,v8,v3,v5] (.node [v0,v1,v2,v8,v3,v222,v5] (.node [v0,v1,v2,v8,v3,v355,v5] (.node [v0,v1,v2,v8,v3,v224,v5] (.node [v0,v1,v2,v8,v3,v157,v5] .nil .nil) .nil) (.node [v0,v1,v2,v8,v3,v4,v42] (.node [v0,v1,v2,v8,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v8,v3,v228,v5] (.node [v0,v1,v2,v8,v3,v18,v5] (.node [v0,v1,v2,v8,v3,v219,v5] .nil .nil) .nil) (.node [v0,v1,v2,v8,v3,v126,v5] .nil .nil))) (.node [v0,v1,v2,v8,v3,v5,v323] (.node [v0,v1,v2,v8,v3,v5,v128] (.node [v0,v1,v2,v8,v3,v5,v311] (.node [v0,v1,v2,v8,v3,v5,v313] .nil .nil) .nil) (.node [v0,v1,v2,v8,v3,v5,v42] .nil .nil)) (.node [v0,v1,v2,v8,v3,v5,v229] (.node [v0,v1,v2,v8,v3,v5,v155] (.node [v0,v1,v2,v8,v3,v5,v365] .nil .nil) .nil) (.node [v0,v1,v2,v8,v3,v42] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v217,v8,v3,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v723,v3,v4,v5] (.node [v0,v1,v2,v95,v4,v5] (.node [v0,v1,v2,v52,v3,v5] (.node [v0,v1,v2,v75,v3,v5] (.node [v0,v1,v2,v75,v3,v4,v5] (.node [v0,v1,v2,v8,v126,v5] .nil .nil) .nil) (.node [v0,v1,v2,v52,v3,v4,v5] (.node [v0,v1,v2,v317,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v95,v3,v4,v5] (.node [v0,v1,v2,v318,v3,v4,v5] (.node [v0,v1,v2,v316,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v95,v4,v222,v5] .nil .nil))) (.node [v0,v1,v2,v322,v4,v5,v323] (.node [v0,v1,v2,v315,v3,v4,v5] (.node [v0,v1,v2,v319,v3,v4,v5] (.node [v0,v1,v2,v320,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v322,v3,v4,v323] (.node [v0,v1,v2,v322,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v680,v3,v4,v5] (.node [v0,v1,v2,v1203,v3,v4,v5] (.node [v0,v1,v2,v322,v4,v323] .nil .nil) .nil) (.node [v0,v1,v2,v171,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v1204,v4,v5] (.node [v0,v1,v2,v58,v3,v4,v5] (.node [v0,v1,v2,v1205,v3,v4,v5] (.node [v0,v1,v2,v1206,v3,v4,v5] (.node [v0,v1,v2,v679,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v321,v3,v4,v5] (.node [v0,v1,v2,v1207,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v58,v4,v5,v155] (.node [v0,v1,v2,v58,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1208,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v194,v4,v5] (.node [v0,v1,v2,v3,v685,v4,v5] (.node [v0,v1,v2,v3,v1209,v4,v5] (.node [v0,v1,v2,v3,v686,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1210,v4,v5] (.node [v0,v1,v2,v3,v1211,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1212,v4,v5] (.node [v0,v1,v2,v3,v330,v4,v5] (.node [v0,v1,v2,v3,v331,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v333,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1213,v4,v5] (.node [v0,v1,v2,v3,v1214,v4,v5] (.node [v0,v1,v2,v3,v1215,v4,v5] (.node [v0,v1,v2,v3,v688,v4,v5] (.node [v0,v1,v2,v3,v87,v5] (.node [v0,v1,v2,v3,v87,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v460,v4,v5] (.node [v0,v1,v2,v3,v1216,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v138,v5] (.node [v0,v1,v2,v3,v138,v4,v5] (.node [v0,v1,v2,v3,v687,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v920,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v137,v4,v5] (.node [v0,v1,v2,v3,v693,v4,v5] (.node [v0,v1,v2,v3,v691,v4,v5] (.node [v0,v1,v2,v3,v692,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v137,v220,v5] (.node [v0,v1,v2,v3,v1217,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v695,v4,v5] (.node [v0,v1,v2,v3,v96,v4,v5] (.node [v0,v1,v2,v3,v137,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1218,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v1219,v4,v5] (.node [v0,v1,v2,v3,v163,v4,v5] (.node [v0,v1,v2,v3,v472,v4,v5] (.node [v0,v1,v2,v3,v471,v4,v5] (.node [v0,v1,v2,v3,v1220,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v163,v224,v5] (.node [v0,v1,v2,v3,v220,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v694,v4,v5] (.node [v0,v1,v2,v3,v157,v4,v5] (.node [v0,v1,v2,v3,v163,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1221,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v355,v4,v5] (.node [v0,v1,v2,v3,v522,v4,v5] (.node [v0,v1,v2,v3,v524,v4,v5] (.node [v0,v1,v2,v3,v1222,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v224,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v355,v365] (.node [v0,v1,v2,v3,v355,v5,v365] (.node [v0,v1,v2,v3,v355,v4,v365] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1223,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v332,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v8,v4,v126,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v167,v5] (.node [v0,v1,v2,v3,v62,v5,v155] (.node [v0,v1,v2,v3,v51,v4,v5] (.node [v0,v1,v2,v3,v1224,v4,v5] (.node [v0,v1,v2,v3,v1225,v4,v5] (.node [v0,v1,v2,v3,v1226,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1227,v4,v5] (.node [v0,v1,v2,v3,v1228,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v62,v4,v5] (.node [v0,v1,v2,v3,v51,v5,v323] (.node [v0,v1,v2,v3,v51,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v62,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v192,v5] (.node [v0,v1,v2,v3,v78,v5,v229] (.node [v0,v1,v2,v3,v78,v5] (.node [v0,v1,v2,v3,v78,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1229,v5] (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v140,v5] (.node [v0,v1,v2,v3,v4,v1230,v5] (.node [v0,v1,v2,v3,v4,v1231,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v93,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1232,v5] (.node [v0,v1,v2,v3,v4,v1233,v5] (.node [v0,v1,v2,v3,v4,v1234,v5] (.node [v0,v1,v2,v3,v4,v80,v5] (.node [v0,v1,v2,v3,v4,v55,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1235,v5] (.node [v0,v1,v2,v3,v4,v1236,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1237,v5] (.node [v0,v1,v2,v3,v4,v156,v5] (.node [v0,v1,v2,v3,v4,v1238,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1239,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1240,v5] (.node [v0,v1,v2,v3,v4,v144,v5] (.node [v0,v1,v2,v3,v4,v1241,v5] (.node [v0,v1,v2,v3,v4,v107,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1242,v5] (.node [v0,v1,v2,v3,v4,v697,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v222,v5] (.node [v0,v1,v2,v3,v4,v478,v5] (.node [v0,v1,v2,v3,v4,v1243,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1244,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v698,v5] (.node [v0,v1,v2,v3,v4,v1245,v5] (.node [v0,v1,v2,v3,v4,v1246,v5] (.node [v0,v1,v2,v3,v4,v1247,v5] (.node [v0,v1,v2,v3,v4,v1248,v5] (.node [v0,v1,v2,v3,v4,v1249,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1250,v5] (.node [v0,v1,v2,v3,v4,v1251,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v531,v5] (.node [v0,v1,v2,v3,v4,v1252,v5] (.node [v0,v1,v2,v3,v4,v1253,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v219,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v18,v5] (.node [v0,v1,v2,v3,v4,v71,v5] (.node [v0,v1,v2,v3,v4,v71,v228] (.node [v0,v1,v2,v3,v4,v71] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v24,v5] (.node [v0,v1,v2,v3,v4,v631,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v696,v5] (.node [v0,v1,v2,v3,v4,v1254,v5] (.node [v0,v1,v2,v3,v4,v228,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1255,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v5] (.node [v0,v1,v2,v3,v4,v59,v155] (.node [v0,v1,v2,v3,v4,v1256,v5] (.node [v0,v1,v2,v3,v4,v1257,v5] (.node [v0,v1,v2,v3,v4,v126,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v59,v5] (.node [v0,v1,v2,v3,v4,v59] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v77,v229] (.node [v0,v1,v2,v3,v4,v77,v5] (.node [v0,v1,v2,v3,v4,v77] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1258] (.node [v0,v1,v2,v3,v4,v5,v304] (.node [v0,v1,v2,v3,v4,v5,v1259] (.node [v0,v1,v2,v3,v4,v5,v1260] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1261] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1262] (.node [v0,v1,v2,v3,v4,v5,v1263] (.node [v0,v1,v2,v3,v4,v5,v1264] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v153] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1265,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1266] (.node [v0,v1,v2,v3,v4,v5,v483] (.node [v0,v1,v2,v3,v4,v5,v1267] (.node [v0,v1,v2,v3,v4,v5,v81] (.node [v0,v1,v2,v3,v4,v5,v72] (.node [v0,v1,v2,v3,v4,v5,v101] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v605] (.node [v0,v1,v2,v3,v4,v5,v1268] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v141] (.node [v0,v1,v2,v3,v4,v5,v1269] (.node [v0,v1,v2,v3,v4,v5,v92] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1270] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1271] (.node [v0,v1,v2,v3,v4,v5,v1272] (.node [v0,v1,v2,v3,v4,v5,v1273] (.node [v0,v1,v2,v3,v4,v5,v313] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1274] (.node [v0,v1,v2,v3,v4,v5,v1275] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v535] (.node [v0,v1,v2,v3,v4,v5,v1276] (.node [v0,v1,v2,v3,v4,v5,v1277] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v311] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1278] (.node [v0,v1,v2,v3,v4,v5,v42] (.node [v0,v1,v2,v3,v4,v5,v128] (.node [v0,v1,v2,v3,v4,v5,v604] (.node [v0,v1,v2,v3,v4,v5,v1279] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1280] (.node [v0,v1,v2,v3,v4,v5,v1281] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v365] (.node [v0,v1,v2,v3,v4,v5,v323] (.node [v0,v1,v2,v3,v4,v5,v25] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1282] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1283] (.node [v0,v1,v2,v3,v4,v5,v229] (.node [v0,v1,v2,v3,v4,v5,v155] (.node [v0,v1,v2,v3,v4,v5,v1284] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1285] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1286] (.node [v0,v1,v2,v3,v4,v5,v1287] (.node [v0,v1,v2,v3,v4,v5,v1288] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1289] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v156,v5] (.node [v0,v1,v2,v3,v4,v81] (.node [v0,v1,v2,v3,v4,v5,v1290] (.node [v0,v1,v2,v3,v4,v5,v1291] (.node [v0,v1,v2,v3,v4,v5,v1292] (.node [v0,v1,v2,v3,v4,v5,v1293] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1294] (.node [v0,v1,v2,v3,v4,v5,v1295] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v101] (.node [v0,v1,v2,v3,v4,v145] (.node [v0,v1,v2,v3,v4,v153] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v72] .nil .nil))) (.node [v0,v1,v2,v3,v4,v323,v365] (.node [v0,v1,v2,v3,v4,v313,v311] (.node [v0,v1,v2,v3,v4,v141] (.node [v0,v1,v2,v3,v4,v92] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v42] (.node [v0,v1,v2,v3,v4,v313,v323] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v55,v5] (.node [v0,v1,v2,v3,v93,v5] (.node [v0,v1,v2,v3,v140,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v80,v5] .nil .nil)))) (.node [v0,v1,v3,v4,v18,v5] (.node [v0,v1,v2,v3,v228,v5,v365] (.node [v0,v1,v2,v3,v222,v219,v5] (.node [v0,v1,v2,v3,v144,v5] (.node [v0,v1,v2,v3,v107,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v24,v5] (.node [v0,v1,v2,v3,v222,v228,v5] .nil .nil) .nil)) (.node [v0,v1,v8,v3,v4,v18,v5] (.node [v0,v1,v2,v4,v5,v323,v229] (.node [v0,v1,v2,v4,v5,v25] .nil .nil) .nil) (.node [v0,v1,v8,v3,v18,v5] .nil .nil))) (.node [v186,v1,v2,v3,v4,v222,v5] (.node [v209,v1,v2,v217,v3,v4,v5] (.node [v209,v204,v1,v2,v3,v4,v5] (.node [v0,v1,v3,v4,v228,v5,v229] .nil .nil) .nil) (.node [v204,v1,v2,v3,v220,v4,v5] .nil .nil)) (.node [v82,v1,v2,v3,v4,v5] (.node [v216,v1,v2,v3,v4,v5,v155] (.node [v165,v1,v2,v3,v4,v5,v313] .nil .nil) .nil) (.node [v82,v1,v2,v3,v4,v5,v229] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1296] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v145] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v169,v4,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v2,v247,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v1297,v0,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v207,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v2,v3,v4,v5] (.node [v267,v0,v1,v2,v3,v4,v5] (.node [v13,v0,v1,v2,v3,v4] (.node [v183,v0,v1,v2,v3,v4,v5] (.node [v164,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v185,v0,v1,v2,v3,v4,v5] (.node [v270,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v200,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v40,v0,v1,v2,v3,v4,v5] (.node [v35,v0,v1,v2,v3,v5] (.node [v35,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v271,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v202,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v268,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v6,v0,v1,v2,v3,v4,v5] (.node [v199,v0,v1,v2,v3,v4,v5] (.node [v64,v0,v1,v2,v3,v4,v5] (.node [v57,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v210,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v208,v0,v1,v2,v3,v4,v5] (.node [v197,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v211,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v215,v0,v1,v2,v3,v4,v5] (.node [v201,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v184,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v221,v0,v1,v2,v3,v4,v5] (.node [v9,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v312,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v8,v3,v5] (.node [v0,v310,v1,v2,v3,v4,v5] (.node [v0,v165,v1,v2,v3,v4,v5] (.node [v0,v204,v1,v2,v3,v4,v5] (.node [v0,v225,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v186,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v223,v1,v2,v3,v4,v5] (.node [v0,v216,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v218,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v11,v2,v3,v4,v5] (.node [v0,v1,v227,v2,v3,v4,v5] (.node [v0,v1,v89,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v11,v2,v3,v4] .nil .nil)) (.node [v0,v1,v2,v226,v3,v4,v5] (.node [v0,v1,v2,v217,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v8,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v126,v5] (.node [v0,v1,v2,v3,v355,v4,v5] (.node [v0,v1,v2,v3,v220,v4,v5] (.node [v0,v1,v2,v322,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v224,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v219,v5] (.node [v0,v1,v2,v3,v4,v222,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v228,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v323] (.node [v0,v1,v2,v3,v4,v5,v311] (.node [v0,v1,v2,v3,v4,v5,v313] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v128] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v155] (.node [v0,v1,v2,v3,v4,v5,v365] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v229] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v209,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [9, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4001409152) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123259

open PEqualNP.Outside.L_meta_123259 in
theorem PEqualNP.Outside.L_meta_123259 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 4001409152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4001409152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4007717088 * 2 ^ 32 + 4001409152) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123296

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

def v0 : W := 0x639c7f8e78f8ff2298368c58d8b6
def v1 : W := 0xbce3b8f19f1fc738c338e11e16c5
def v2 : W := 0xc0ffc0ffe01fffc036c05be00d6b
def v3 : W := 0xff03ff01ffe0f8d503ed01b5a0d8
def v4 : W := 0xfffc0001ffff00effc0000eb7b00
def v5 : W := 0xfffffffe000000ffeddbb6000000
def v6 : W := 0x3f003f01e01fff3fdb1bede00d6b
def v7 : W := 0xffffc0ffffff00effcc012eb7b00
def v8 : W := 0xfc00ffffe0f82aee36b7b5a0d8
def v9 : W := 0xfffc00ffffff00effc12b6eb7b00
def v10 : W := 0x3fffe0000ff1003ed5b1484fb
def v11 : W := 0x3ffc3ffe1fff0715352d5a55adb3
def v12 : W := 0x1ffffff00122449f5adfb
def v13 : W := 0x1ffffff001224495edef7
def v14 : W := 0xdf7fc77fe7e7381a5b0e6d46ce73
def v15 : W := 0x1f8ffff00122449f8ddff
def v16 : W := 0xa363bf7198e700e2aef6d7b8d5dd
def v17 : W := 0x3fffe0000ff10033eed1484f7
def v18 : W := 0x3fff00000ff1003fde11484dd
def v19 : W := 0x43e047f060ff3fedc0d5e0abb61d
def v20 : W := 0xfc00fe001f072ad812ec4a5e27
def v21 : W := 0xfc008e001f072afc128c4a5b26
def v22 : W := 0x9c607f8f8707ffcd64368cb3a3b6
def v23 : W := 0x3ffffffff001011dbb6eb7b00
def v24 : W := 0xff000001ffff00c5100000eb7b00
def v25 : W := 0x208038801818c720803080181084
def v26 : W := 0xc0ffc0ffe01fff00120049400c63
def v27 : W := 0xff03ff01ffe0f810032c011480d0
def v28 : W := 0xffff00001ff83affed015edbd8
def v29 : W := 0xfffffe0000003aeddbb6000000
def v30 : W := 0xffc0fe001fff0036c05b400d6b
def v31 : W := 0xffffc0ffffffffc536c05be12d6b
def v32 : W := 0xffffffffffe000ffeddbb6a12000
def v33 : W := 0x3f003f01ffe0f815032d01b5a0d8
def v34 : W := 0x3f003f001fe0003ac93ea41ed294
def v35 : W := 0x3f000001ffff002fd80000eb7b00
def v36 : W := 0xfffffffe000000d525c912000000
def v37 : W := 0x3f03c0fe1fe0ff2fcac05b0b766b
def v38 : W := 0xfffffffe1fe000ffeddbb60b7200
def v39 : W := 0xbce380f19f1fc728c200410a1641
def v40 : W := 0x431c400e60e038c73cc01ae1692a
def v41 : W := 0xffffffffffe0f8d527ed13b5a0d8
def v42 : W := 0xc0fffffe000000d025dbb6000000
def v43 : W := 0xbce3b8f19f1fc7100328411404c1
def v44 : W := 0x639c7f8e78f8ff001024085088b2
def v45 : W := 0x431c470e60e038c534c51ae1a93a
def v46 : W := 0xfffc0001ffff00c5340000e12900
def v47 : W := 0x431c7f8e60e0ff0218368c50c8b6
def v48 : W := 0x431fb8f060e0c7d73f38e1f56dc5
def v49 : W := 0x431c470f9f1fc7c72ee3571e16c5
def v50 : W := 0xbce00001ffff0028d00000eb7b00
def v51 : W := 0x9c638071870700d527c953a52549
def v52 : W := 0xfffc470fffff00effcc316eb7b00
def v53 : W := 0xffffffff9f1f00ffeddbb60a1200
def v54 : W := 0x431ffffe000000d72ddbb6000000
def v55 : W := 0xfffc7f8fffffff2ad8368c5adab6
def v56 : W := 0x9c9f808f871807f79bdb8ded786e
def v57 : W := 0x9ce380f1871f0738c318e10e1645
def v58 : W := 0xffe3fff1ffffff10032c411484d1
def v59 : W := 0x7c1c780e7f0038f8f5f8bafe1bae
def v60 : W := 0xfffc400fffff38effcc01aeb7b2a
def v61 : W := 0x7f007f007fe038d501ed00b5a098
def v62 : W := 0xc003c001e000f8c002c001a00048
def v63 : W := 0xbfe000019fff002fc800000b7200
def v64 : W := 0xffffffff870700ffeddbb6a32300
def v65 : W := 0xffe3fff1ffffffd503ed41b5a4d9
def v66 : W := 0xffffff01fffff8ffffed01fffbd8
def v67 : W := 0xffffffffe01fffffffdbffe00d6b
def v68 : W := 0x9c600001ffff00cd740000eb7b00
def v69 : W := 0x9c63807078f8ffdd75ed3a58d8b6
def v70 : W := 0x7f007f007fe0f815012d0015a090
def v71 : W := 0x639ffffe0000003289dbb6000000
def v72 : W := 0xff007f01ffe0f8c5002400b1a090
def v73 : W := 0xfffc7f8fffff00effc1284eb7b00
def v74 : W := 0x9c6380719f1fc7184328611e16c5
def v75 : W := 0xffffffff9f1fc73acb3ae51e16c5
def v76 : W := 0xbfe3bff19fffc73acb3ee51ed6d5
def v77 : W := 0xbf6000019fe700efec0000ab7300
def v78 : W := 0xfffc008fffff07effc128ceb7b26
def v79 : W := 0xff600001ffe700cd640000a32300
def v80 : W := 0x9ce380f1871fc718430861060641
def v81 : W := 0xffe3fff1ffffff38c33ce11e96d5
def v82 : W := 0xfffc408fffffffeffc0008eb7b22
def v83 : W := 0xe3fffffe000000e2acd296000000
def v84 : W := 0xff63ff71ffe7f8d527ed53b5a5d9
def v85 : W := 0xfffc0001ffff002ad800004a5a00
def v86 : W := 0xfffffffe78f8fffffdffbe58d8b6
def v87 : W := 0xfffffffe0000003ac91aa4000000
def v88 : W := 0xffffb8f1ffffc7ffff38e1ff7fc5
def v89 : W := 0xffe00001ffff00edc00000ab3200
def v90 : W := 0x19f1fc7000220411e16c5
def v91 : W := 0x78f8ff001224495cdcf7
def v92 : W := 0x78f8ff0010240858d8b6
def v93 : W := 0x9c638070000000dd65c932000000
def v94 : W := 0x639c7f8ff8ffff229a36cdf8ddff
def v95 : W := 0x639c7f8fffffff229a36cd5edef7
def v96 : W := 0x9c638071870700dd65c932a32300
def v97 : W := 0x78f8ff0012244958dcff
def v98 : W := 0x431c470e000000c72cc316000000
def v99 : W := 0xbce3b8f1ffffff38d33ce95edef7
def v100 : W := 0x639c7f8e000000e7acd396000000
def v101 : W := 0x1e01fff00122449f48dfb
def v102 : W := 0x1e01fff00120049e00d6b
def v103 : W := 0x3f003f001fe0003fc91ba40b7200
def v104 : W := 0x3f003f000000003fc91ba4000000
def v105 : W := 0xc0ffc0ffffffffc036e45bf5adfb
def v106 : W := 0xc0ffc0fff8ffffc036e45bf8ddff
def v107 : W := 0x1e01fff00122449f08dff
def v108 : W := 0x1f8ffff00122449f08dfb
def v109 : W := 0x1f8ffff0012244958dcf7
def v110 : W := 0x409c408e6018ff00100008400822
def v111 : W := 0xe3fffffff8ffffe2bef6dff8ddff
def v112 : W := 0x1ffe0f800022401b5a0d8
def v113 : W := 0xfc00fe0000002aec12b6000000
def v114 : W := 0x1ffff0000100000eb7b00
def v115 : W := 0xc0ffc0fe000000eaecd2b6000000
def v116 : W := 0xff03ff01ffffffd513ed49f5adfb
def v117 : W := 0x3fffe0000001001dbb6000000
def v118 : W := 0xffffffffffffff3adb3eed5edef7
def v119 : W := 0xffffffffffffffd537ed5bf5adfb
def v120 : W := 0x3b8f00000c7100338e11404c5
def v121 : W := 0x431c000060e000c73c0000e16900
def v122 : W := 0x7f8e0000ff0000368c1080b6
def v123 : W := 0x9c600001870700cd640000a32300
def v124 : W := 0x1ffffff00122449ffbfff
def v125 : W := 0x1ffffff00122449fdfdff
def v126 : W := 0x1ffffff00122449fbffff
def v127 : W := 0x1ffffff00122449fedfff
def v128 : W := 0x1ffffff00122449fffff7
def v129 : W := 0x1ffffff00122449fffeff
def v130 : W := 0x1ffffff00122449fffffb
def v131 : W := 0x639ffffe78f8ff329b3eed5cdcf7
def v132 : W := 0xbce000019f1f00ede40000ab3300
def v133 : W := 0xbce3ffff9f1fff38c33eed1e96f7
def v134 : W := 0x431c470e60e000c73cc316e16900
def v135 : W := 0xbce3fff19f1fff38c3fde11e96dd
def v136 : W := 0x3bff00000c710033ee51484d5
def v137 : W := 0x3b8f00000ff10033ce91484f7
def v138 : W := 0x3b8f00000ff10033ce11484dd
def v139 : W := 0x3bff00000c710033de11484d5
def v140 : W := 0x3c0fe0000ff0002c05b00046b
def v141 : W := 0x3f0000001fe0002fc800000b7200
def v142 : W := 0x3ff000000ff1003ed411484dd
def v143 : W := 0x3ff000000f81003ed011480d8
def v144 : W := 0xff000001ffe000efc80000ab7200
def v145 : W := 0xc0ffffffe01fffd037ed5bf48dfb
def v146 : W := 0xfc0000001f002afc00004a5b00
def v147 : W := 0xfc00fe001f002afc12b64a5b00
def v148 : W := 0xff03ffffffe0ffd503ed5bb5a4fb
def v149 : W := 0xff03fff1ffe0ffd503fde1b5a4dd
def v150 : W := 0x3fff00000ff1003ed411484d9
def v151 : W := 0x3ff700000f81003ed611484d9
def v152 : W := 0x3ff700000f81003ed531484d9
def v153 : W := 0x3ff000000ff1003ed491484fb
def v154 : W := 0x3fff00000ff10033ce11484d5
def v155 : W := 0xbc03b8019f00c0100328011400c0
def v156 : W := 0xffe3fff1fffffffdc3fde1bfb6dd
def v157 : W := 0x3fffe0000ff1003ffed1484ff
def v158 : W := 0x3fffe0000ff1003feff1484ff
def v159 : W := 0x3fffe0000ff1003fdfb1484ff
def v160 : W := 0x3fffe0000ff1003ffdf1484ff
def v161 : W := 0x3fffe0000ff1003ffff1484f7
def v162 : W := 0x3fffe0000ff1003fff71484dd
def v163 : W := 0x3fffe0000ff1003ffff1484fb
def v164 : W := 0xffffffffffff00fffddbb6eb7b00
def v165 : W := 0xfffc0000000000efec0000000000
def v166 : W := 0x1ffffe000000122ddbb6000000
def v167 : W := 0xe000f0001f0728c010e00a1605
def v168 : W := 0x9c008e0018072298128c485826
def v169 : W := 0x63fc7ffe78ffff2ad836ec5adeb7
def v170 : W := 0x63fc7f8e78ffff2afc368c5adbb6
def v171 : W := 0x9c038001870000d503c901a52048
def v172 : W := 0x9c7f8e0018ff2298368c58d8b6
def v173 : W := 0x9c008e0018072ad8128c4a5a26
def v174 : W := 0x9c008e0018072ad812ac4a5a26
def v175 : W := 0x9ffffe0000003289dbb6000000
def v176 : W := 0x4300470060e038c500c500a1a018
def v177 : W := 0xfc008e001f072ad8128c4a5a26
def v178 : W := 0xbcffb8ff9f1fc73adb3aed5e5ee7
def v179 : W := 0x63007f0078e0f8c500e500b1a098
def v180 : W := 0xff000001ffe000c5000000a12000
def v181 : W := 0x639c000078f80022980000485800
def v182 : W := 0xfffc7f8fffffffeffc368cfbfbb6
def v183 : W := 0xff000001ffe0f8c5022401b5a0d8
def v184 : W := 0xfc00fe001f070034005a400d23
def v185 : W := 0xff003f01ffe000d5012d00b5a090
def v186 : W := 0xfc00fe001f072afc12fe4a5e27
def v187 : W := 0xfc00fe001f072afc12de4a5f27
def v188 : W := 0xfc00fe001f072afc12be4a5b26
def v189 : W := 0xfc00fe001f072afc12ec4a5f27
def v190 : W := 0xfc00fe001f072afc12fe4a5f27
def v191 : W := 0xfc00fe001f072afc12fe4a5f23
def v192 : W := 0xff03ff00000000d501c900000000
def v193 : W := 0xffc0ffe01fff0036c05be00d6b
def v194 : W := 0xffffffffffe0f8ffefffb7b5a0d8
def v195 : W := 0xfffffe0000001025dbb6000000
def v196 : W := 0x23003f0018e0002288368418d094
def v197 : W := 0x80638071800700c026c053a00549
def v198 : W := 0x1c000001ffff000d500000eb7b00
def v199 : W := 0x7f9c7f8e7ff8ff3ad93eac5edab6
def v200 : W := 0x3c0038001f000038c138a01e1284
def v201 : W := 0x401c400e600038c034c01ae0092a
def v202 : W := 0x3c000001ffff0028d00000eb7b00
def v203 : W := 0x23803f8018f8c72288368418d094
def v204 : W := 0x409fc0fe6018ff0012c05b400c6b
def v205 : W := 0x401fc0fe6000ffc036c05be00d6b
def v206 : W := 0x3f003f001fe00015012d0015a090
def v207 : W := 0x80ff80ff801fc70036005b400d63
def v208 : W := 0xc0ffc0fe000000c024c012000000
def v209 : W := 0x3f0000019fe7002fc80000ab7300
def v210 : W := 0x3f000001ffff0005100000eb7b00
def v211 : W := 0x3f0000019fff002fc800000b7200
def v212 : W := 0x80ff80ff801f07c036c05be00d6b
def v213 : W := 0x80e380f1801fc700020041000441
def v214 : W := 0xc0ffc0fe001f07c034c05a400d23
def v215 : W := 0x3f003f001fe0003fc93fa41ed294
def v216 : W := 0x3f003f001fe0003fc93ea41ff294
def v217 : W := 0x3f003f001fe0003fc93fa41bf294
def v218 : W := 0x3f003f001fe0003fc93fa41ff294
def v219 : W := 0x3f003f001fe0003fc93fa41fb294
def v220 : W := 0x3ffc0001ffff002ffc0000eb7b00
def v221 : W := 0x3f003f007fe0f815012d0015a090
def v222 : W := 0xc0fc0001e01f00c0340000e00900
def v223 : W := 0xffffc0ffffffffeffec05beb7f6b
def v224 : W := 0x3f03ff01ffe0f81503ed01b5a0d8
def v225 : W := 0x3ffffffe0000003feddbb6000000
def v226 : W := 0xc3ffc0ffe0ffffc73ec05be16d6b
def v227 : W := 0xc3ffc7ffe0ffffc536c55be1ad7b
def v228 : W := 0x401c400e600038c534c11ae1292a
def v229 : W := 0x401c400e600038c534c01ae1292a
def v230 : W := 0x3f003f007fe03815012d00b5a098
def v231 : W := 0x401ffffe000000d025dbb6000000
def v232 : W := 0xe3fffffff8ffffc036e45bf08dfb
def v233 : W := 0xe3fffffff8ffff229a36cd58dcf7
def v234 : W := 0x40ffc0fe601fff0036c05b400d6b
def v235 : W := 0x409ffffe0000001001dbb6000000
def v236 : W := 0x409c7f8e6018ff0010368c5088b6
def v237 : W := 0x40ffc0fe601fffc036c05be00d6b
def v238 : W := 0x80e380f1801fc728c210e10a1645
def v239 : W := 0xff1fff0fffe0f8d537ed1bf5a9fa
def v240 : W := 0x431c400e60e038c534c01ae1292a
def v241 : W := 0xbce000019f1f0028c000000a1200
def v242 : W := 0xbce000019f1fc728c220411e16c5
def v243 : W := 0x431c470e60e0380218060c40c832
def v244 : W := 0xbce380719f1f0038c308610e1641
def v245 : W := 0x9c63807187070018430861060641
def v246 : W := 0x431c470e60e038c73cc51ae1e93a
def v247 : W := 0x431c470e60e038c73cc31ee1692a
def v248 : W := 0x431c470e60e038c73cc71ee1e93a
def v249 : W := 0x431c470e60e038c73cc71ee1a93a
def v250 : W := 0x431c470e60e038c73cc61ee1e93a
def v251 : W := 0x431c470e60e038c73cc71ee1e932
def v252 : W := 0xbce3b8f000000038c118a0000000
def v253 : W := 0xffffffff9f1fc7ffeffbf71e16c5
def v254 : W := 0x431c7f8e78f8ff0218368c58d8b6
def v255 : W := 0x431ffffe0000001209dbb6000000
def v256 : W := 0x63007f0078e0f800002400108090
def v257 : W := 0x439c7f8e60f8ff2298368c58d8b6
def v258 : W := 0x439c7f8e60f8ff0218368c50c8b6
def v259 : W := 0x43fffffe000000ffeddbb6000000
def v260 : W := 0x7f9c7f8e7ff8ff37993f8c5df8b6
def v261 : W := 0x631c7f0e78e0382298368c58d8b6
def v262 : W := 0xff9fff8ffff8ff329b3e8d5cd8f6
def v263 : W := 0xff9fff8ffff8fff79bff8dfdf8fe
def v264 : W := 0xff9c7f8ffff8ffe798368cf9f8b6
def v265 : W := 0xff9fff8ffff8ffd513ed09f5a8fa
def v266 : W := 0x631c7f8e78e0ff0218368c50c8b6
def v267 : W := 0x631c7f0e78f8ff0218260c58d8b6
def v268 : W := 0x631c7f0e78e0f80218260c50c8b2
def v269 : W := 0x631c7f0e78f8ff2298368c58d8b6
def v270 : W := 0x63807f8078f8ff20803480189094
def v271 : W := 0x631c7f8e78e0ff2298368c58d8b6
def v272 : W := 0x639c7f8e0000ff2288368c1080b6
def v273 : W := 0x639c7f8e00000022881284000000
def v274 : W := 0x639c008e78f8072298128c485826
def v275 : W := 0x639c408e78f8ff22980008485822
def v276 : W := 0x639ffffe78f8ff3299ffbe58d8b6
def v277 : W := 0xfffffffe78f8ff3ad93eac58d8b6
def v278 : W := 0xe3fffffe78f8ffe2bcf69e58d8b6
def v279 : W := 0x639c7f8e60f8ff2298168c40c832
def v280 : W := 0x639c7f8e60e0382298168c40c832
def v281 : W := 0x639c7f8e1818c722883284181084
def v282 : W := 0x639c7f8e60e0ff2298368c50c8b6
def v283 : W := 0x639c7f8e78f80022981284485800
def v284 : W := 0x639c7f8e78e0ff2288368c1080b6
def v285 : W := 0x639c7f8e78f8ff0010240858d8b6
def v286 : W := 0x639c7f8e78f8ff0218260c50c8b2
def v287 : W := 0x639c7f8e78f8ff0010368c5088b6
def v288 : W := 0x639c7f8e78f8ff2298368c5088b2
def v289 : W := 0x639c7f8e78f8ff2298128c485822
def v290 : W := 0x639c7f8e78f8ff22883684189094
def v291 : W := 0x639c7f8e78f8ff2298240858d8b2
def v292 : W := 0x639ffffe00000032891aa4000000
def v293 : W := 0x639ffffe0000002288d296000000
def v294 : W := 0x639ffffe000000f7addbb6000000
def v295 : W := 0x63fffffe0000003aeddbb6000000
def v296 : W := 0xfcfff8ffff1ffff8f7f8fbfe1fef
def v297 : W := 0x7f007f01ffe0f815032d01b5a0d8
def v298 : W := 0x7f007f007fe0f80500240011a090
def v299 : W := 0x7f007f007fe03815012d0015a090
def v300 : W := 0x7f007f007fe0f810012c00148090
def v301 : W := 0x7f007f007fe0f8d501ed00b5a098
def v302 : W := 0x7f1c0001ffff00effc0000eb7b00
def v303 : W := 0x7f03ff007fe0f81503ed0115a0d8
def v304 : W := 0x7f007f01ffe0f8d503ed01b5a0d8
def v305 : W := 0x7f03ff007fe0f8d503ed01b5a0d8
def v306 : W := 0x7f9c0001ffff002fd80000eb7b00
def v307 : W := 0x7f1ffffe000000ffeddbb6000000
def v308 : W := 0xdcffc0ffe71fffd877c87be60f6b
def v309 : W := 0xfcfff8ffff1fff38d338e95e1ee7
def v310 : W := 0xfcffc0ffff1fffe8f6c05bea1f6b
def v311 : W := 0xfcfff8ffff1fffd037e85bf40deb
def v312 : W := 0x80ffc0ff801fff0036c05b400d6b
def v313 : W := 0x80ff80ffe01fff0036005be00d6b
def v314 : W := 0x80ff80ffe01fffc036c05be00d6b
def v315 : W := 0x9c000001ffff00c5100000eb7b00
def v316 : W := 0x80ffc0ff801fffc036c05be00d6b
def v317 : W := 0x9c600001ffff0008500000eb7b00
def v318 : W := 0x9c6000019fe700cd640000ab7300
def v319 : W := 0x9c600001ffe700cd640000a32300
def v320 : W := 0x9c638071871f07184308610e1645
def v321 : W := 0x9c638071871fc718430861060641
def v322 : W := 0x7f9ffffe0000003fc9dbb6000000
def v323 : W := 0x639c7f8e78f8ff209034885898b6
def v324 : W := 0xc0ffc0fe0000ffc026c05b00046b
def v325 : W := 0xbc000001ffff0000100000eb7b00
def v326 : W := 0x9ce380f1871fc738c318e10e1645
def v327 : W := 0x9c63b8f19f1fc7184338e11e16c5
def v328 : W := 0x9ce380f1871f0718430861060641
def v329 : W := 0x9ce380f1871fc710030841040441
def v330 : W := 0x9ce380f1871fc708420041020641
def v331 : W := 0x9ce3b8f1871fc738c338e11e16c5
def v332 : W := 0x9ce380f19f1fc738c338e11e16c5
def v333 : W := 0x9ce380f19f1fc7184328611e16c5
def v334 : W := 0x9ce3b8f1871fc7184338e11606c5
def v335 : W := 0x9cfffffe000000ffeddbb6000000
def v336 : W := 0x9cfc0001ffff00effc0000eb7b00
def v337 : W := 0xbc63b8719f1fc738c338e11e16c5
def v338 : W := 0xbc63b8719f1fc7184328611e16c5
def v339 : W := 0xffe3b8f1ffffc7fdc338e1bf36c5
def v340 : W := 0xbce3b8f1ffffc738d338e1ff7fc5
def v341 : W := 0xbfe3b8f19fffc73fcb38e11f76c5
def v342 : W := 0xffff80f1ffffc7effe0041eb7f41
def v343 : W := 0xbce380f19f1fc728c210e10a1645
def v344 : W := 0xbce00001ffff00edf40000eb7b00
def v345 : W := 0xbce00001ffff0028c00000ab3200
def v346 : W := 0xbce000019fff0028c000000b7200
def v347 : W := 0xbce00001ffff0028d000004a5a00
def v348 : W := 0xbce380f19f1fc700020041000441
def v349 : W := 0xbce380f19f1f0738c318e10e1645
def v350 : W := 0xbce380719f1fc738c328611e16c5
def v351 : W := 0xbce3b8f19f1f0738c118e00a1605
def v352 : W := 0xbce380f19f1fc738c308610e1641
def v353 : W := 0xbce380f19f1fc728c220411e16c5
def v354 : W := 0xbce3b8f1871fc738c318e1060641
def v355 : W := 0xbce3b8f1871f0738c318e10e1645
def v356 : W := 0xbce3b8f19f1f0038c118a00a1200
def v357 : W := 0xbce3b8f19f1f0738c338e11e16c5
def v358 : W := 0xffffb8f1ffffc73adb38e15e5ec5
def v359 : W := 0xbce3b8f19f1fc738c328411e16c1
def v360 : W := 0xbce3b8f19f1fc728c230c11a16c5
def v361 : W := 0xbce3b8f19f1fc7100338e11404c5
def v362 : W := 0xbce3b8f19f1fc7100328411e16c5
def v363 : W := 0xbce3b8f19f1fc7184328611606c1
def v364 : W := 0xbce3b8f19f1fc738c138a01a1284
def v365 : W := 0xbce3b8f19f1fc7308338c11c14c5
def v366 : W := 0xbce3b8f19f1fc738c318e10a1641
def v367 : W := 0xbf03bf01ffe0f815032d01b5a0d8
def v368 : W := 0xbcfc0001ffff002afc0000eb7b00
def v369 : W := 0xbce3b8f19f1fc738c338e11404c1
def v370 : W := 0xbcfffffe0000003aeddbb6000000
def v371 : W := 0xbf6000019fe7002fc800000b7200
def v372 : W := 0xbf03bf01ffe0f8d503ed01b5a0d8
def v373 : W := 0xbf6000019fe700cd640000a32300
def v374 : W := 0xbfe00001ffff002fd80000eb7b00
def v375 : W := 0xbfe000019fff002dc000000b3200
def v376 : W := 0xbf600001ffff00effc0000eb7b00
def v377 : W := 0xffffffff9fe700ffeddbb6ab7300
def v378 : W := 0xbfe000019fff002ac800000a5200
def v379 : W := 0xffffffff9fff00ffeddbb60b7200
def v380 : W := 0xbfe000019fff00efec0000ab7300
def v381 : W := 0xbfffbffe000000ffeddbb6000000
def v382 : W := 0xbffc00019fff00effc0000eb7b00
def v383 : W := 0xbffc00019fff002ffc00004b7b00
def v384 : W := 0xbfffbffe0000003fed1bb6000000
def v385 : W := 0xc0ffc0ff801fffc026c05b00046b
def v386 : W := 0xc0ffffffe01fffd037dbffe00d6b
def v387 : W := 0xc0e3c0f1e01fffc002c041a00449
def v388 : W := 0xc063c071e007f8c026c053a00549
def v389 : W := 0xc0fc408fe01fffc0340008e00922
def v390 : W := 0xc0fc400fe01f38c034c01ae0092a
def v391 : W := 0xffffffffe01fffd537c95be00d6b
def v392 : W := 0xe3ffffffe01fffe2bed2dfe00d6b
def v393 : W := 0xc0ffc0fe001fffc036c05b400d6b
def v394 : W := 0xc0ffc0fe601fffc034c05a400d23
def v395 : W := 0xc0ffc0ffe01fff0012c05b400c6b
def v396 : W := 0xc0ffc0ffe01f00c034c012e00900
def v397 : W := 0xc0ffc0ffe000f8c026c013a00048
def v398 : W := 0xc0ffc0ffe01fff00120049e00d6b
def v399 : W := 0xc0ffc0ffe01fffc034c01ae00922
def v400 : W := 0xc0ffc0ffe01fffc012c049e00c6b
def v401 : W := 0xc0ffc0ffe01fff0036005b400d63
def v402 : W := 0xc0ffc0ffe01fffc026c053a00449
def v403 : W := 0xc0ffc0ffe01fffc036c05b400c63
def v404 : W := 0xc0ffc0ffe01fffc0360049e00d63
def v405 : W := 0xe3fffffe000000f2addbb6000000
def v406 : W := 0xdf7c0001ffff00cf7c0000eb7b00
def v407 : W := 0xc0fffffe000000faeddbb6000000
def v408 : W := 0xc0fffffe000000d025c912000000
def v409 : W := 0xdcfc0001ffff00cd740000eb7b00
def v410 : W := 0xc3fffffe000000d72ddbb6000000
def v411 : W := 0xdcfffffe000000dd65dbb6000000
def v412 : W := 0xe3fffffe00000022881284000000
def v413 : W := 0xdf7ffffe000000df6ddbb6000000
def v414 : W := 0xe3fffffe000000c024c012000000
def v415 : W := 0xe3fffffe000000e7acd396000000
def v416 : W := 0xffffffffffff00effcd296eb7b00
def v417 : W := 0xe3fffffe000000eaecd2b6000000
def v418 : W := 0xfcfffffe000000f8e5dbb6000000
def v419 : W := 0xfcfc0001ffff00e8f40000eb7b00
def v420 : W := 0xff63ff01ffe7f8dd67ed01b7a3d8
def v421 : W := 0xff03ff01fffff8d513ed01fffbd8
def v422 : W := 0xffe3ff01fffff8fdc3ed01bfb2d8
def v423 : W := 0xffffff01fffff8d537ed01f5a9d8
def v424 : W := 0xfffc7f01fffff8effc2400fbfb90
def v425 : W := 0xff000001ffff00c5000000ab3200
def v426 : W := 0xff000001ffe700c5000000a32300
def v427 : W := 0xff03ff01ffe000d501c900a12000
def v428 : W := 0xff003f01ffe0f8d5032d01b5a0d8
def v429 : W := 0xff000001ffff00efd80000eb7b00
def v430 : W := 0xff007f01ffe0f800002400108090
def v431 : W := 0xff007f01ffe038d501ed00b5a098
def v432 : W := 0xff007f01ffe0f8c5022401b5a0d8
def v433 : W := 0xff007f01ffe0f8c500e500b1a098
def v434 : W := 0xff007f01ffe0f8d5012d00b5a090
def v435 : W := 0xff03ff007fe038d501ed00b5a098
def v436 : W := 0xff03ff007fe0f8d501ed0015a090
def v437 : W := 0xff03ff01ffe0f815032d0115a0d0
def v438 : W := 0xff03ff01ffe038d503ed01b5a0d8
def v439 : W := 0xff03ff01ffe038d501cd00a1a018
def v440 : W := 0xff03ff01ffe0f810032c01b5a0d8
def v441 : W := 0xff03ff01ffe0f81003ed011480d8
def v442 : W := 0xff03ff01ffe0f8d5032c01b5a0d0
def v443 : W := 0xff03ff01ffe0f8d003ec01b480d8
def v444 : W := 0xff03ff01ffe0f8c502e401b1a0d8
def v445 : W := 0xff03ff01ffe0f8d501ed00b1a090
def v446 : W := 0xff03ff01ffe0f8d503ed011480d0
def v447 : W := 0xff03ff01ffe0f8d503c901a12048
def v448 : W := 0xff000001ffff00c5100000e12900
def v449 : W := 0xff7c0001ffe700cf7c0000e36b00
def v450 : W := 0xff600001ffe700c5240000a12100
def v451 : W := 0xff1ffffe000000d72ddbb6000000
def v452 : W := 0xff600001ffe700cd400000a32200
def v453 : W := 0xff600001ffe700efec0000ab7300
def v454 : W := 0xffffffffffe700ffeddbb6a32300
def v455 : W := 0xff600001ffff00cd740000eb7b00
def v456 : W := 0xff9c0001ffff00e7980000eb7b00
def v457 : W := 0xff7fff7e000000df6dcb36000000
def v458 : W := 0xff7c0001ffe700effc0000eb7b00
def v459 : W := 0xff7fff7e000000ffeddbb6000000
def v460 : W := 0xffe00001ffff0028c000000a1200
def v461 : W := 0xff9ffffe000000f789dbb6000000
def v462 : W := 0xffe00001ffff00c5000000a12000
def v463 : W := 0xfffc00019f1f00efec00000a1200
def v464 : W := 0xffe00001ffff00efc80000ab7200
def v465 : W := 0xffe00001ffff00edd00000eb7b00
def v466 : W := 0xffffffffffff00ffeddbb6ab3200
def v467 : W := 0xffe00001ffff00ede40000ab3300
def v468 : W := 0xfffc00001fe000efec00000b7200
def v469 : W := 0xfffc0001870700efec0000a32300
def v470 : W := 0xfffc0001ffe700efec0000a32300
def v471 : W := 0xfffc00019fff00efec00000b7200
def v472 : W := 0xfffc00019fe700efec0000ab7300
def v473 : W := 0xfffc0001ffe000efec0000a12000
def v474 : W := 0xfffffffe0000003ac9dbb6000000
def v475 : W := 0xfffc0001ffff00e7bc0000e97900
def v476 : W := 0xfffc0001ffff002fd800004b7a00
def v477 : W := 0xfffc0001ffff002afc00004a5b00
def v478 : W := 0xfffc0001ffff00c73c0000e16900
def v479 : W := 0xfffc0001ffff00c5340000eb7b00
def v480 : W := 0xfffc0001ffff00cd740000e32b00
def v481 : W := 0xfffc0001ffff00efec0000ab3200
def v482 : W := 0xfffc0001ffff00edf40000eb3b00
def v483 : W := 0xfffc0001ffff00eafc0000ea5b00
def v484 : W := 0xfffc0001ffff00efd80000eb7a00
def v485 : W := 0xfffc0001ffff00effc0000e12900
def v486 : W := 0xfffc0001ffff00effc00004a5a00
def v487 : W := 0xfffffffe000000f7addb96000000
def v488 : W := 0xfffffffe000000d525dbb6000000
def v489 : W := 0xfffffffe0000003fc91ba4000000
def v490 : W := 0xfffffffe0000003aed1ab6000000
def v491 : W := 0xfffffffe000000dd65c932000000
def v492 : W := 0xfffffffe000000d72dcb16000000
def v493 : W := 0xfffffffe000000efecd296000000
def v494 : W := 0xfffffffe000000ffed1aa4000000
def v495 : W := 0xfffffffe000000fde5d9b2000000
def v496 : W := 0xfffffffe000000faeddab6000000
def v497 : W := 0xfffffffe000000ffc9dba4000000
def v498 : W := 0xfffffffe000000ffedc912000000
def v499 : W := 0xfffc0001ffff002ad80000eb7b00
def v500 : W := 0xff1c0001ffff00c73c0000eb7b00
def v501 : W := 0xc0fffffe000000c024d296000000
def v502 : W := 0xfffffffe1f0000ffeddbb60a1200
def v503 : W := 0xfffffffe0018c7ffeddbb6000000
def v504 : W := 0xfffffffe000000ffeddbb6a12008
def v505 : W := 0xfffffffe000000ffeddbb60a5200
def v506 : W := 0xfffffffe000000ffeddbb60a1204
def v507 : W := 0xfffffffe000000ffeddbb6a00108
def v508 : W := 0xfffffffe000700ffeddbb6020300
def v509 : W := 0xfffffffe000000ffeddbb6a12100
def v510 : W := 0xfffffffe001807ffeddbb6081004
def v511 : W := 0xfffffffe070000ffeddbb6052000
def v512 : W := 0xfffffffe00e000ffeddbb6016000
def v513 : W := 0xfffffffe001f00ffeddbb60a1200
def v514 : W := 0xfffffffe070000ffeddbb6032200
def v515 : W := 0xfffffffe181800ffeddbb6081000
def v516 : W := 0xfffffffe070000ffeddbb6060200
def v517 : W := 0xfffffffe18e000ffeddbb6085000
def v518 : W := 0xffffffff801f00ffeddbb6000000
def v519 : W := 0xfffffffe6000f8ffeddbb6000000
def v520 : W := 0xfffffffe1fe000ffeddbb6012000
def v521 : W := 0xfffffffe600038ffeddbb6a00008
def v522 : W := 0xfffffffe78e000ffeddbb6000000
def v523 : W := 0xfffffffe60e000ffeddbb6a12000
def v524 : W := 0xffffffff800700ffeddbb6a00100
def v525 : W := 0xffffffff9f0000ffeddbb6000000
def v526 : W := 0xffffffff870700ffeddbb6020200
def v527 : W := 0xffffffff870000ffeddbb6a12000
def v528 : W := 0xffffffff9f1f00ffeddbb6ab3300
def v529 : W := 0xfffc000fffff00effc001aeb7b22
def v530 : W := 0xfffc0001ffff00effc1284eb7b04
def v531 : W := 0xffffffffffe000ffeddbb6ab7200
def v532 : W := 0xffffffffe00000ffeddbb6a00000
def v533 : W := 0xfffc0001ffff00effc10a0eb7b04
def v534 : W := 0xfffc0001ffff00effcc112eb7b00
def v535 : W := 0xfffc0001ffff00effcc012eb7b08
def v536 : W := 0xfffc0001ffff00effc12a4eb7b00
def v537 : W := 0xfffc0001ffff00effcc100eb7b08
def v538 : W := 0xfffc0001ffff38effc0008eb7b2a
def v539 : W := 0xfffc0001ffff07effc0008eb7b26
def v540 : W := 0xfffc0001ffffffeffc0008eb7b22
def v541 : W := 0xfffc0081ffff07effc1080eb7b04
def v542 : W := 0xfffc000fffff00effc0216eb7b00
def v543 : W := 0xfffc000fffff00effc020ceb7b22
def v544 : W := 0xfffc0071ffff00effc0032eb7b00
def v545 : W := 0xfffc008fffff00effc1284eb7b00
def v546 : W := 0xfffc0081ffffc7effc0000eb7b00
def v547 : W := 0xfffc008fffff07effc0008eb7b22
def v548 : W := 0xfffc00fe000000efec12b6000000
def v549 : W := 0xfffc00f1ffff00effc10a0eb7b00
def v550 : W := 0xfffc00ffffff00effc0012eb7b00
def v551 : W := 0xfffc0701ffff00effc0304eb7b00
def v552 : W := 0xfffc00ffffff07effc12beeb7b26
def v553 : W := 0xfffc47ffffff00effcd3b6eb7b00
def v554 : W := 0xfffc400fffff00effcc012eb7b00
def v555 : W := 0xfffc4001ffff38effcc000eb7b08
def v556 : W := 0xfffc3f01ffff00effc1284eb7b00
def v557 : W := 0xfffc4001fffff8effc0000eb7b00
def v558 : W := 0xfffc400fffff38effc0008eb7b22
def v559 : W := 0xfffc408fffff00effc0000eb7b00
def v560 : W := 0xfffc470e000000efecc316000000
def v561 : W := 0xfffc408fffffffeffcc01aeb7b2a
def v562 : W := 0xfffc408fffffffeffc128ceb7b26
def v563 : W := 0xfffc4701ffff00effcc100eb7b00
def v564 : W := 0xfffc470fffff00effc0204eb7b00
def v565 : W := 0xfffc470fffff38effcc31eeb7b2a
def v566 : W := 0xfffc7f8fffff00effcd396eb7b00
def v567 : W := 0xfffc7f8e000000efec1284000000
def v568 : W := 0xfffc7f01ffff00effc0000eb7b00
def v569 : W := 0xfffc7f8fffffffeffc128ceb7b22
def v570 : W := 0xfffc7f8fffff07effc128ceb7b26
def v571 : W := 0xffffc001ffff00effcc000eb7b00
def v572 : W := 0xffff8071ffff00effcc012eb7b00
def v573 : W := 0xfffc7fffffff00effc12b6eb7b00
def v574 : W := 0xffff80f1ffff00effc0000eb7b00
def v575 : W := 0xffffc0fe000000efecc012000000
def v576 : W := 0xff03fff1ffe0ffd503ed41b5a4d9
def v577 : W := 0xff03ff01ffe0f8d527ed13b5a0d8
def v578 : W := 0xffffc0ffffffffeffcc01aeb7b22
def v579 : W := 0xffffc0ffffff38effcc01aeb7b2a
def v580 : W := 0xffffc7ffffff00effcc316eb7b00
def v581 : W := 0xff03ff01ffe0f8d527ed01b5a1d8
def v582 : W := 0xff03ff01ffffffd503ed41b5a4d9
def v583 : W := 0xff03ff01ffe0ffd503ed41b5a4dd
def v584 : W := 0xff03ff01ffe0f8d527ed13b5a1d8
def v585 : W := 0xff03ff01ffe7f8d503ed41b5a5d9
def v586 : W := 0xff03ff71ffe0f8d503ed53b5a4d9
def v587 : W := 0xff03ff71ffe0f8d503ed33b5a0d8
def v588 : W := 0xff03ff71ffe0f8d503ed61b5a4d9
def v589 : W := 0xff83ff81fff8ffd503ed01b5a0d8
def v590 : W := 0xff63ff01ffe7f8d527ed01b5a1d8
def v591 : W := 0xff1fff0fffe0f8d527ed13b5a0d8
def v592 : W := 0xff03ffffffe0f8d503ed13b5a0d8
def v593 : W := 0xff63ff71ffe7f8d503ed41b5a4d9
def v594 : W := 0xff63ff71ffe0f8d527ed13b5a0d8
def v595 : W := 0xffe3fff1ffe0f8d503ed01b5a0d8
def v596 : W := 0xff9fff8fffe0f8d503ed01b5a0d8
def v597 : W := 0xffe3ff01fffff8d503ed01b5a0d8
def v598 : W := 0xffe3fff1ffffffd527ed53b5a5d9
def v599 : W := 0xffffc0ffffff00effcd2b6eb7b00
def v600 : W := 0xfffc3881ffff00effc1080eb7b00
def v601 : W := 0xdcffc0ffe71fffc536c05be12d6b
def v602 : W := 0xc0ffc0ffe01fffc536c05be12d6b
def v603 : W := 0xffffffffffe7f8d527ed53b5a5d9
def v604 : W := 0xffffffffffffffd527ed53b5a4d9
def v605 : W := 0xc0ffc0ffe71fffc036c05be52d6b
def v606 : W := 0xc0ffc0ffe01fffc536c15be12d6b
def v607 : W := 0xc0ffc0ffe01fffc536c15be00d6b
def v608 : W := 0xc0ffc0ffe0ffffc036c05be16d6b
def v609 : W := 0xc3ffc0ffe0ffffc536c05be12d6b
def v610 : W := 0xc0ffc0ffffffffc036c05be12d6b
def v611 : W := 0xc3ffc7ffe01fffc536c15be00d6b
def v612 : W := 0xffffc0ffe01fffc536c05be00d6b
def v613 : W := 0xe3ffffffe01fffc036c05be00d6b
def v614 : W := 0xe3ffc0fff8ffffc036c05be00d6b
def v615 : W := 0xfcffc0ffff1fffc036c05be00d6b
def v616 : W := 0xff03c001ffe0f8c502c001a12048
def v617 : W := 0xbce3b8f19f1fc73acb3ae51e16c5
def v618 : W := 0xbce3b8f19f1fc73acb38e11e56c5
def v619 : W := 0xfce3f8f1ff1fff38c338e11e16c5
def v620 : W := 0xbce3ffff9f1fc738c33ae51e16c5
def v621 : W := 0xbce3bff19f1fc738c33be51e16c5
def v622 : W := 0xbce3b8f19fffc738c33ce11ed6d5
def v623 : W := 0xbce3b8f19f1fff38c33ce11e96dd
def v624 : W := 0xbce3b8f1ffffff38c33ce11e96d5
def v625 : W := 0xbce3bff19f1fc738c33ee51e96d5
def v626 : W := 0xbce3bff19f1fc738c33de11e96d5
def v627 : W := 0xbce3fff19f1fff38c33ce11e96d5
def v628 : W := 0xbfe3bff19f1fc73acb3ae51e16c5
def v629 : W := 0xbcffb8ff9f1fc73acb3ae51e16c5
def v630 : W := 0xbfe3b8f19fffc73acb38e11e56c5
def v631 : W := 0xbfe3bff19fffc738c33ce11e96d5
def v632 : W := 0xffe3fff1ffffff3acb3ee51ed6d5
def v633 : W := 0xfcfff8ff9f1fc738c338e11e16c5
def v634 : W := 0xffe3fff19f1fc738c338e11e16c5
def v635 : W := 0xffe3b8f1ffffc738c338e11e16c5
def v636 : W := 0xffffb8f19f1fc73acb38e11e16c5
def v637 : W := 0xffffffffffffff3acb3ee51e96d5
def v638 : W := 0xffffffff9fffc73acb3ee51ed6d5
def v639 : W := 0xbce3b8f19f1fc73acb3ae51e56c5
def v640 : W := 0x639c7f8e7ff8ff2298368c5edab6
def v641 : W := 0x639c7f8e78f8ff2ad8368c5adab6
def v642 : W := 0x639c7f8e78f8ff2ad836ac5adab6
def v643 : W := 0x639c7f8e78f8ff2ad836ac58d8b6
def v644 : W := 0x639c7f8e78ffff2298368c5adbb6
def v645 : W := 0x7f9c7f8e7ff8ff2ad8368c5adab6
def v646 : W := 0x63fc7f8e78ffff2ad8368c5adab6
def v647 : W := 0x639c7f8fffffff2298368c5adab6
def v648 : W := 0x63fc7ffe78f8ff2ad836ac58d8b6
def v649 : W := 0xdcffc0ffe71fffd537c95be52d6b
def v650 : W := 0x9c638071870700dd67c973a52549
def v651 : W := 0x9c638071870700dd67c953a72749
def v652 : W := 0x9c638071870700dd67c973a32749
def v653 : W := 0x9c638071870700dd67c973a72749
def v654 : W := 0x9c638071870700dd67c973a72649
def v655 : W := 0xbce038819f1fc728c030801a1284
def v656 : W := 0xfffc7f8e78f8ff2ad8368c58d8b6
def v657 : W := 0xe3fffffe78f8ff2298368c58d8b6
def v658 : W := 0xe3fc7f8ff8ffff2298368c58d8b6
def v659 : W := 0xff9c7f8ffff8ff2298368c58d8b6
def v660 : W := 0xffffff01ffe0f8d527ed01b5a0d8
def v661 : W := 0xfffffffe000000ffeddbb6085004
def v662 : W := 0x1818c700002000181084
def v663 : W := 0xc524c112000000
def v664 : W := 0x2ac812a4000000
def v665 : W := 0x28c010a00a1204
def v666 : W := 0x22881284085004
def v667 : W := 0x0
def v668 : W := 0x2ac800000a5200
def v669 : W := 0xc500c100a12008
def v670 : W := 0xc024c012a00108
def v671 : W := 0xc5240000a12100
def v672 : W := 0x180700100008485826
def v673 : W := 0xff000024081080b6
def v674 : W := 0xf8000224011480d8
def v675 : W := 0xc7000220411404c5
def v676 : W := 0xff0002004900046b
def v677 : W := 0x1f07000000400a1605
def v678 : W := 0x1f00001000004a5b00
def v679 : W := 0x1f0700100048400d23
def v680 : W := 0x60e0380010040840c832
def v681 : W := 0x60003800100008e0092a
def v682 : W := 0x1fe000000000000b7200
def v683 : W := 0x1f0000000020001e1284
def v684 : W := 0x18e0000000240018d094
def v685 : W := 0x1fe0000000240015a090
def v686 : W := 0x60e00000100000e16900
def v687 : W := 0x6018ff00100008400822
def v688 : W := 0x60e03800000400a1a018
def v689 : W := 0x78f80000100000485800
def v690 : W := 0x78e0f800002400108090
def v691 : W := 0x187000000020001a52048
def v692 : W := 0x180070000020041a00549
def v693 : W := 0x1801fc700020041000441
def v694 : W := 0x19f00c0000220011400c0
def v695 : W := 0x187070000020041060641
def v696 : W := 0x187070000000000a32300
def v697 : W := 0x19f1f00000000000a1200
def v698 : W := 0x1e000f800020001a00048
def v699 : W := 0x1e01f0000100000e00900
def v700 : W := 0x1ffe00000000000a12000
def v701 : W := 0x1ff1fff00122049fe1fef
def v702 : W := 0x1fff8ff00122409fdf8fe
def v703 : W := 0x1fffff800122401fffbd8
def v704 : W := 0x1ffffc700122041ff7fc5
def v705 : W := 0x1ffffff00102408fbfbb6
def v706 : W := 0x1ffffff00022441bfb6dd
def v707 : W := 0x1ffffff00120049eb7f6b
def v708 : W := 0x47000000380000c500008018
def v709 : W := 0xfe0000070000005a000423
def v710 : W := 0xf0000007000010e0000405
def v711 : W := 0x8e0000070000128c000026
def v712 : W := 0xfe000000000012b6000000
def v713 : W := 0x3f0000000010011ba4000000
def v714 : W := 0x38800000c700003080100084
def v715 : W := 0x3800000000100138a0140084
def v716 : W := 0x3f0000000000003684108094
def v717 : W := 0x400e0000380000c01a00002a
def v718 : W := 0x3f0000000010012d00148090
def v719 : W := 0x408e0000ff00000008000022
def v720 : W := 0x7f000000f800002400108090
def v721 : W := 0x470e0000380000060c008032
def v722 : W := 0x470e0000000000c316000000
def v723 : W := 0x7f8e00000000001284000000
def v724 : W := 0x7f8e78f8ff0010368c58d8b6
def v725 : W := 0x380000000001003c901040048
def v726 : W := 0x3b8f19f1fc7100338e11e16c5
def v727 : W := 0x3b8f0000000100118a0000000
def v728 : W := 0x380f00000c700020041000441
def v729 : W := 0x3807000000010030861040441
def v730 : W := 0x380700000001001c932000000
def v731 : W := 0x3b8000000c0100328011400c0
def v732 : W := 0x3c0fe0000000000c012000000
def v733 : W := 0x3c0000000f80002c001000048
def v734 : W := 0x3c0ffe01fff0012c05be00d6b
def v735 : W := 0x3ff000000001001c900000000
def v736 : W := 0x3f8fe0000ff1003f8fb1404ef
def v737 : W := 0x3ff8e0000ff1003ff8d1480fe
def v738 : W := 0x3ff01ffe0f81003ed01b5a0d8
def v739 : W := 0x3fffe0000ff0002f6df1084ff
def v740 : W := 0x3fffe0000c71003fbf71404c5
def v741 : W := 0x3fffe0000f81003ffb71480d8
def v742 : W := 0x3fffe0000ff1001ffbe1080b6
def v743 : W := 0x3fffe0000ff1003dbff00046b
def v744 : W := 0x80008000180720801080081004
def v745 : W := 0x60000000070008640000020300
def v746 : W := 0x1c000e0000000218020c404822
def v747 : W := 0x1c000e0000000034001a400922
def v748 : W := 0x1c0000000000023c0000404900
def v749 : W := 0x1c000e000000022c0216000000
def v750 : W := 0x60007000070000240052000501
def v751 : W := 0x60007000000008640032000000
def v752 : W := 0x60007000070008400060020601
def v753 : W := 0x9c008e00000022881284000000
def v754 : W := 0x9c000000180022980000485800
def v755 : W := 0x8000800018c700000000000000
def v756 : W := 0x9c008e00180700100008400822
def v757 : W := 0xe000f000000028c010a0000000
def v758 : W := 0x9c008e78f8ff2298368c58d8b6
def v759 : W := 0xe00000001f0028c000000a1200
def v760 : W := 0xe000f0001f0700000040000401
def v761 : W := 0xfc00000000002aec0000000000
def v762 : W := 0xe000f19f1fc728c230e11e16c5
def v763 : W := 0xe3b8f0001fc738c338e11e16c5
def v764 : W := 0xfc0000001f0000340000400900
def v765 : W := 0xfc0001ffff002afc0000eb7b00
def v766 : W := 0xfc00fe00000000240012000000
def v767 : W := 0xfc00f0001f072afc10e04a5f05
def v768 : W := 0xfc00fe0018072afc12be485826
def v769 : W := 0x380700000000002c053000449
def v770 : W := 0x300070000000007080304000000
def v771 : W := 0xfc00fe001f072afc12fe400d23
def v772 : W := 0xfc00fe001f0728f410fa4a1f27
def v773 : W := 0xfc00fe001f0722bc12de485d27
def v774 : W := 0xfc00fe001f072aec12f60a1605
def v775 : W := 0xfc00fe001f072afc005a4a5f23
def v776 : W := 0xfc00ffe01fff0036005be00d6b
def v777 : W := 0x300000000e00007080000016000
def v778 : W := 0x2080000018180020800000081000
def v779 : W := 0x1c00000007000015010900052000
def v780 : W := 0x1c0000000000001d410920000000
def v781 : W := 0x300070000e0000500050001a010
def v782 : W := 0x300070000e0000208060400c010
def v783 : W := 0x1c0000000700000d400000032200
def v784 : W := 0x2000380018000020803080181084
def v785 : W := 0x1c00000007000018410820060200
def v786 : W := 0x200038001800c000002000100080
def v787 : W := 0x2080388000000020801080000000
def v788 : W := 0x20e038f0181fc728c030e01a1685
def v789 : W := 0x2083b8f01818c7308338e11c14c5
def v790 : W := 0x20807f8e1818ff2080368c1890b6
def v791 : W := 0x208038819f1fc7208230c11e16c5
def v792 : W := 0x209c388e1818c72298328c5858a6
def v793 : W := 0x23003f0000000022881284000000
def v794 : W := 0x2300000018e00022880000085000
def v795 : W := 0x23003f0018e00000002400108090
def v796 : W := 0x3c0000001f000028c000000a1200
def v797 : W := 0x23007f8e18e0ff2288368c18d0b6
def v798 : W := 0x23003f0078f8ff2298368c58d8b6
def v799 : W := 0x239c3f8e18f8072298368c58d8b6
def v800 : W := 0x3c0038001f000010012800140080
def v801 : W := 0x3c00380000000038c118a0000000
def v802 : W := 0x3c0038019f1fc738c338e11e16c5
def v803 : W := 0x3c03b8f01f00c738c338e11e16c5
def v804 : W := 0x2080388078f8ff2090348858d8b6
def v805 : W := 0x3f0000001fe00005000000012000
def v806 : W := 0x3f0000000000002fc80000000000
def v807 : W := 0x3ce038f01f1f0738c138e01e1685
def v808 : W := 0x3f0038001fe0003fc938a01f7284
def v809 : W := 0x3f003f0000000015010900000000
def v810 : W := 0x3f003f0018e0003fc93fa418d094
def v811 : W := 0x3f003f001f00003fc93ba41e1284
def v812 : W := 0x3f003f001fe00037893f841df094
def v813 : W := 0x3f003f001fe0002fc836841bf294
def v814 : W := 0x3ffc00001fff002ffc00004b7b00
def v815 : W := 0x3f003f001fe0003fc93fa415a090
def v816 : W := 0x3f003f001fe0003fc92d001ff290
def v817 : W := 0x3f03ff001fe0f81503ed0115a0d8
def v818 : W := 0x3f03fffe0000003fc9dbb6000000
def v819 : W := 0x401c0000600000c0340000e00900
def v820 : W := 0x40004000600038c000c000a00008
def v821 : W := 0x3ffc3ffe0000003fed1bb6000000
def v822 : W := 0x400040006000f800000000000000
def v823 : W := 0x401c400e60003800100008400822
def v824 : W := 0x401c400e000000c024c012000000
def v825 : W := 0x409c408e00000000000000000000
def v826 : W := 0x401c400fe01fffc036c05be00d6b
def v827 : W := 0x409c000060180000100000400800
def v828 : W := 0x3f003f001fe0003dc13da01fb294
def v829 : W := 0x3c8038801f18c738c138a01e1284
def v830 : W := 0x409c408e78f8ff0010240858d8b6
def v831 : W := 0x409c408e6018ff2298128c485826
def v832 : W := 0x409c408e6018ffc034c01ae0092a
def v833 : W := 0x40fc40fe601fff0034005a400d23
def v834 : W := 0x409c408fe01fff00120049e00d6b
def v835 : W := 0x40fc40fe601f3fc034c05ae00d2b
def v836 : W := 0x43004700000000c500c100000000
def v837 : W := 0x4300000060e000c5000000a12000
def v838 : W := 0x4300470060e03800000400008010
def v839 : W := 0x43004701ffe0f8c502e501b5a0d8
def v840 : W := 0x431c0000000000c72c0000000000
def v841 : W := 0x4303ff0060e0f8d503ed01b5a0d8
def v842 : W := 0x431c000060e00002180000404800
def v843 : W := 0x431c0001ffff00c73c0000eb7b00
def v844 : W := 0x431c470e00000002080204000000
def v845 : W := 0x431c470e600038c73cc31ee0092a
def v846 : W := 0x431c470e60e038c23cc61ee0c93a
def v847 : W := 0x431c470e60e038c73c060ce1e932
def v848 : W := 0x431c470e60e038c718c70ce1e83a
def v849 : W := 0x431c470e60e038c72cc716a1a018
def v850 : W := 0x431c470e78f8ff0218260c58d8b6
def v851 : W := 0x431c470e60e038c73cc71e40c832
def v852 : W := 0x439c478e60f8ff0218060c40c832
def v853 : W := 0x439c478e60f83f2298168c48d836
def v854 : W := 0x43fc000060ff00effc0000eb7b00
def v855 : W := 0x431c470060e038c73cc500e1e918
def v856 : W := 0x63007f01ffe0f800022401b5a0d8
def v857 : W := 0x63007f0000000000000000000000
def v858 : W := 0x6300000078e00000000000000000
def v859 : W := 0x609c788e7818ff209030885818a6
def v860 : W := 0x63007f0078e0f82288368418d094
def v861 : W := 0x63007f0078f8ff0010240858d8b6
def v862 : W := 0x6303ff0078e0f81003ed011480d8
def v863 : W := 0x63007f8e78e0ff0000368c1080b6
def v864 : W := 0x639c000000000022880000000000
def v865 : W := 0x639c000078f800e7bc0000e97900
def v866 : W := 0x639c0001ffff0022980000eb7b00
def v867 : W := 0x639c000078f8ff2298240858d8b6
def v868 : W := 0x639c470e78f8382298060c48d832
def v869 : W := 0x639c3f0078f8002298368458d894
def v870 : W := 0x639c7f0078f8f82298240058d890
def v871 : W := 0x639c7f8e6018ff2298128c400822
def v872 : W := 0x639c7f8e0018072298128c485826
def v873 : W := 0x639c7f8e18e0002288368418d094
def v874 : W := 0x639c7f8e78e0f822883684108090
def v875 : W := 0x639c7f8e78f8ffe2bcf69ef8d9be
def v876 : W := 0x639c7f8e78f8ffe7bc368cf9f9b6
def v877 : W := 0x639c7f8e78f8ffe798f78cf9f8be
def v878 : W := 0x639c7f8e78f8ffe7bcf79e58d8b6
def v879 : W := 0x639c388078f8c722983080585884
def v880 : W := 0x43fc47fe000000efecd3b6000000
def v881 : W := 0x639c7f8fffffff2298368cfbfbb6
def v882 : W := 0x639c7f8ffff8ff229a368dfdf8fe
def v883 : W := 0x639fff8e78f8ff329bff8d5cd8fe
def v884 : W := 0x639ffffe78f8ff229af6df58dcff
def v885 : W := 0x63fc7ffe78f8ff2afc36be58d8b6
def v886 : W := 0x63fc000078ff002afc00004a5b00
def v887 : W := 0x63fc7ffe0000002aec12b6000000
def v888 : W := 0x63fc7ffe78ffff22bc36de58ddb7
def v889 : W := 0x7f9c7f8e78f8ff3fd93fac58d8b6
def v890 : W := 0x7f1c00007fe000effc0000eb7b00
def v891 : W := 0x7f9c00007ff8002fd800004b7a00
def v892 : W := 0x7f1c7f0e000000ffeddbb6000000
def v893 : W := 0x7f9c7f8e0000003fc91ba4000000
def v894 : W := 0x80038001800000c002c001a00048
def v895 : W := 0x7f9c7f8e7ff8ff2fd8368c5bfab6
def v896 : W := 0x80600001800700c0240000a00100
def v897 : W := 0x800380018000c000020001000040
def v898 : W := 0x80638070000000c024c012000000
def v899 : W := 0x80e380f19f1fc7000220411e16c5
def v900 : W := 0x80e00001801f0000000000000000
def v901 : W := 0x80638071e01fffc036c05be00d6b
def v902 : W := 0x8063c0ff8007ffc026c05ba0056b
def v903 : W := 0x80e380f000000000000000000000
def v904 : W := 0x80e380f1801fc7c026c053a00549
def v905 : W := 0x80e3c0ff801fff0002c05b00046b
def v906 : W := 0x80e3b8f1801fc7100338e11404c5
def v907 : W := 0x80e380f1e01fff00120049e00d6b
def v908 : W := 0x9c038000000000d501c900000000
def v909 : W := 0x9c000001870000c5000000a12000
def v910 : W := 0x9c03800187000010030801040040
def v911 : W := 0x9c60000187070008400000020200
def v912 : W := 0x9c03ff018700f8d503ed01b5a0d8
def v913 : W := 0x9c038001ffe0f8d503ed01b5a0d8
def v914 : W := 0x9c600000000000cd640000000000
def v915 : W := 0x8063807180070000020041000441
def v916 : W := 0x9c638071870700dd67c973060641
def v917 : W := 0x9c63807000000018410820000000
def v918 : W := 0x9c638001870700dd67c901a72348
def v919 : W := 0x9c638071800700dd67c973a00549
def v920 : W := 0x9c638071870000dd67c933a52048
def v921 : W := 0x9c638071870700d867c873a60749
def v922 : W := 0x9c638071870700cd66c053a32749
def v923 : W := 0x9c638071870700dd43c961a72649
def v924 : W := 0x9c638071870700dd670861a72741
def v925 : W := 0x9cfc0001871f00effc0000eb7b00
def v926 : W := 0x9c63b8f18707c7184338e11606c5
def v927 : W := 0x9c63fffe000000dd65dbb6000000
def v928 : W := 0xbc03b80000000010010800000000
def v929 : W := 0xa0e3b8f1981fc7208230c11814c5
def v930 : W := 0x9cff80fe000000ffeddbb6000000
def v931 : W := 0xbc0000019f000000000000000000
def v932 : W := 0xbc83b8819f18c7308338811c10c4
def v933 : W := 0xbc03b8f19f00c7100338e11404c5
def v934 : W := 0xbc03b8019f1fc7100328411e16c5
def v935 : W := 0xbc03b8019f00c0d503e901b520c8
def v936 : W := 0xbc03b8019f00c038c338a11e12c4
def v937 : W := 0xbc03b801ffe0f810032c01b5a0d8
def v938 : W := 0xbc63b8719f070038c338e11e16c5
def v939 : W := 0xbc03ff019f00f81003ed011480d8
def v940 : W := 0xbc63b8719f07c0184328611606c1
def v941 : W := 0xbce0000000000028c00000000000
def v942 : W := 0xbce038019f1f0038c138a01e1284
def v943 : W := 0xbce000f19f1f0728c010e00a1605
def v944 : W := 0xbce3b8019f1fc038c328011e12c0
def v945 : W := 0xbce3b8f1ff1fff38d338e9fe1fef
def v946 : W := 0xbce3b8f01f000038c138a01e1284
def v947 : W := 0xbce3b8f0001f0738c118e00a1605
def v948 : W := 0xbce3b8f00000c738c338e11404c5
def v949 : W := 0xbce3b8f0000000fde5d9b2000000
def v950 : W := 0xbce3b8f01818c738c138a0181084
def v951 : W := 0xbce3b8f187070038c318e1060641
def v952 : W := 0xbce3b8f1801fc738c318e1000441
def v953 : W := 0xbce3b8f19f00c038c338a11400c0
def v954 : W := 0xbce3b8f19f1fc7f8e7f8f3be17cd
def v955 : W := 0xbce3b8f19f1fc7fde738e1bf37c5
def v956 : W := 0xbce3b8f19f1fc7fdc3f9e1bf36cd
def v957 : W := 0xbce3b8f19f1fc7fde7f9f31e16c5
def v958 : W := 0xbcfc00019f1f002afc00004a5b00
def v959 : W := 0xbce3b8f1ffffff38c33ce1bfb6dd
def v960 : W := 0xbce3f8ff9f1fff38c3f8fb1e16ef
def v961 : W := 0xbce3ffff9f1fc738c3fbf71e16c5
def v962 : W := 0xbce3fffe00000038c1dbb6000000
def v963 : W := 0xbcffb8fe0000003aed1ab6000000
def v964 : W := 0xbcffb8f19f1fc73aff38e15e5fc5
def v965 : W := 0xbcffb8ff9f1fc738f738fb5e1fe7
def v966 : W := 0xbf03bf019fe000d503ed01b5a0d8
def v967 : W := 0xbcffb8ff9f1fc73aef3af71e16c5
def v968 : W := 0xbf03bf019fe0c015032d0115a0d0
def v969 : W := 0xc003c001ffe0f8c002e401b5a0d8
def v970 : W := 0xbfe3bff19fffc73dc33de11fb6d5
def v971 : W := 0xbf63bf70000000ffeddbb6000000
def v972 : W := 0xbfe3bff19f1fc73fcb3be51e16c5
def v973 : W := 0xbfe3bff00000003fc91ba4000000
def v974 : W := 0xc003c000000000c000c000000000
def v975 : W := 0xc0000001e00000c0000000a00000
def v976 : W := 0xc003c001e01fffc012c049e00d6b
def v977 : W := 0xc07fc07fe00738c036c05be00d6b
def v978 : W := 0xc01fc00fe000f8c036c01be0096a
def v979 : W := 0xc003ff01e000f8d003ed01b480d8
def v980 : W := 0xc003c0ffe000ffc002c05ba0046b
def v981 : W := 0xc09fc08fe018ffc012c009e0086a
def v982 : W := 0xc0fc0000000000c0240000000000
def v983 : W := 0xc0fc0001e01fffc0360049e00d6b
def v984 : W := 0xc0fc0001e01f00eafc0000ea5b00
def v985 : W := 0xc0fc0001ffff00c0340000eb7b00
def v986 : W := 0xc0ffc0fe6018ffc034c01a400822
def v987 : W := 0xc0ffc001e01ff8c036c001e00948
def v988 : W := 0xc0ff8071e01f00c036c053e00d49
def v989 : W := 0xc0ff80f1e01fc7c0360041e00d41
def v990 : W := 0xc0ffc0fe600038c034c01ae0092a
def v991 : W := 0xc0ffc0ffe01fffe2bed2dfe85d6f
def v992 : W := 0xc0ffc0ff801fc7c026c053000441
def v993 : W := 0xc0ffc0ff800700c026c053a00549
def v994 : W := 0xc0ffc0ffe01fffeafec05bea5f6b
def v995 : W := 0xc0ffc0ffe01fffe8f6d0fbea1f6f
def v996 : W := 0xc0ffc0ffe01fffeafed2ffe00d6b
def v997 : W := 0xc0ffc0ffffffffc036c05beb7f6b
def v998 : W := 0xc0ffc0ffff1fffc036e05bfe1fef
def v999 : W := 0xdcffc0ffe71fffcd76c05be32f6b
def v1000 : W := 0xc3ffc7fe000000c72cc316000000
def v1001 : W := 0xc0ffffffe01fffc036f6dff08dff
def v1002 : W := 0xc3fc0001e0ff00c73c0000e16900
def v1003 : W := 0xc303c701e0e0f8c502c501a1a058
def v1004 : W := 0xdc03c001e700f8d503c901a52048
def v1005 : W := 0xc3ffc7ffe0ffffc23ec65fe0cd7b
def v1006 : W := 0xc3ffc7ffe01fffc73ec35fe00d6b
def v1007 : W := 0xdcffc0fe000000dd65c932000000
def v1008 : W := 0xdcfc0001e71f00cd740000e32b00
def v1009 : W := 0xdcffc0ffe01fffdd77c97be00d6b
def v1010 : W := 0xe3fc0001f8ff00e2bc0000e85900
def v1011 : W := 0xdf7fc77e000000df6dcb36000000
def v1012 : W := 0xdf03c701e7e038d503cd01a5a058
def v1013 : W := 0xdf7c0001e7e700cf7c0000e36b00
def v1014 : W := 0xe303ff01f8e0f8c002e401b080d8
def v1015 : W := 0xe0fff8fff81fffe0b6f0dbf81def
def v1016 : W := 0xe39fff8ff8f8ffe29af68df8d8fe
def v1017 : W := 0xe3ffc0fff8ffffe2bec05be85d6b
def v1018 : W := 0xe3fc7f8ff8ffffe2bc368cf8d9b6
def v1019 : W := 0xc0fff8ffe01fffd037f8fbf40def
def v1020 : W := 0xc0fc00ffe01f07c034005ae00d23
def v1021 : W := 0xfcfff8ff9f1fc7f8e7f8f31e16c5
def v1022 : W := 0xfcfc0001ff1f00e8f40000ea1b00
def v1023 : W := 0xfc03f801ff00f8d003e801b400c8
def v1024 : W := 0xfce3f8f1ff1ffff8c3f8e1be16cd
def v1025 : W := 0xfcffb8f1ff1fc7f8f738e1fe1fc5
def v1026 : W := 0xfcfff8fe000000f8e5d8b2000000
def v1027 : W := 0xff000000000000c5000000000000
def v1028 : W := 0xfcfff8ffe01ffff8f7d8fbe00d6b
def v1029 : W := 0xff004701ffe038c500c500a1a018
def v1030 : W := 0xff038001ffe000d503c901a52048
def v1031 : W := 0xff03b801ffe0c0d5032801b520c0
def v1032 : W := 0xff03ff01ffe0f8fdc3fda1bfb2dc
def v1033 : W := 0xff03ff019f00c0d503e9011400c0
def v1034 : W := 0xff03ff001fe000d501ed0015a090
def v1035 : W := 0xff03ff00000000ffc9dba4000000
def v1036 : W := 0xff03ff000000f8d503ed011480d8
def v1037 : W := 0xff03ff0078e0f8d501ed00108090
def v1038 : W := 0xff03ff0060e038d501cd00a1a018
def v1039 : W := 0xff03ff01870000d503c901a52048
def v1040 : W := 0xff03ff01e000f8d503c901a00048
def v1041 : W := 0xff03ff01ffe0f8f78bff85bdf0dc
def v1042 : W := 0xff03fffe000000d501dbb6000000
def v1043 : W := 0xff03ff01ffffffd503ed41bfb6dd
def v1044 : W := 0xff03ff01fff8ffd513ed09fdf8fe
def v1045 : W := 0xff03ff01ffe0f8ffcbffa5b5a0d8
def v1046 : W := 0xff03ff01ffe0f8ffcbed01bff2d8
def v1047 : W := 0xff03ff8fffe0ffd503ff8db5a0fe
def v1048 : W := 0xff1fff01ffe0f8d73fed01f5e9d8
def v1049 : W := 0xff03ffffffe0f8d503ffb7b5a0d8
def v1050 : W := 0xff1c0001ffe000c73c0000e16900
def v1051 : W := 0xff1fff0e000000d72dcb16000000
def v1052 : W := 0xff1fff0fffe0f8d71bef0df5e8fa
def v1053 : W := 0xff9c0001fff800e7980000e97800
def v1054 : W := 0xff63ff71ffe0f8dd67ed33b5a0d8
def v1055 : W := 0xff63ff70000000dd65c932000000
def v1056 : W := 0xff63ff71ffe7f8dd43ed61b7a6d9
def v1057 : W := 0xff83ff81fff8fff583fd81bdb0dc
def v1058 : W := 0xff9fff8fffe0f8f78bff85b5a0d8
def v1059 : W := 0xff9fff8e000000f789db84000000
def v1060 : W := 0xff9fff01fff8f8f79bed01fdf8d8
def v1061 : W := 0xff9fff8e78f8fff799ff8c58d8b6
def v1062 : W := 0xffe3fff0000000fdc1d9a0000000
def v1063 : W := 0xffe3fff1ffe0f8fdc3fda1b5a0d8
def v1064 : W := 0xffe3fff19f1fc7fdc3f9e11e16c5
def v1065 : W := 0xfffc0000001f00effc00004a5b00
def v1066 : W := 0xfffc000078f800effc0000485800
def v1067 : W := 0xfffc0001e01f00effc0000e00900
def v1068 : W := 0xfffc0001ffffc7effe2041ff7fc5
def v1069 : W := 0xfffc0001ffffffeffc2408fbfbb6
def v1070 : W := 0xfffc0001fffff8effe2401fffbd8
def v1071 : W := 0xfffc0001ffffffeffe0049eb7f6b
def v1072 : W := 0xfffc3f01ffff00fffd1ba4eb7b00
def v1073 : W := 0xfffc3801ffff00fffd38a0ff7b84
def v1074 : W := 0xfffc00f1ffff07effc10e0eb7f05
def v1075 : W := 0xfffc00ffffff07effc005aeb7f23
def v1076 : W := 0xfffc3f00000000ffed1ba4000000
def v1077 : W := 0xfffc3881ffffc7effc3080fb7b84
def v1078 : W := 0xfffc3f01ffff00effc3684fbfb94
def v1079 : W := 0xfffc4701ffff38effcc500ebfb18
def v1080 : W := 0xfffc3f01ffff00fffd2d00fffb90
def v1081 : W := 0xfffc470fffff38effc060cebfb32
def v1082 : W := 0xfffc000060e000effc0000e16900
def v1083 : W := 0xff1fff0fffe0f8d72fef17b5a0d8
def v1084 : W := 0xffffc001fffff8effec001eb7b48
def v1085 : W := 0xffff8071ffff00fffdc932eb7b00
def v1086 : W := 0xfffc7f8e78f8ffeffc368c58d8b6
def v1087 : W := 0xffff8070000000ffedc932000000
def v1088 : W := 0xffff8001ffff00ffffc901ef7b48
def v1089 : W := 0xffff8071ffff00effec053eb7f49
def v1090 : W := 0xffffb8f19f1fc7ffef38e11e16c5
def v1091 : W := 0xffffb801ffffc0ffff2801ff7bc0
def v1092 : W := 0xffff8071ffff00ffff0861ef7f41
def v1093 : W := 0xffffb8f0000000ffed18a0000000
def v1094 : W := 0xffffb8f1ffff00fffd18a0eb7b00
def v1095 : W := 0xffffff01ffff00fffdc900eb7b00
def v1096 : W := 0xffffc0ffe01fffeffec05be00d6b
def v1097 : W := 0xffffff00000000ffedc900000000
def v1098 : W := 0xfffff8fffffffffffff8fbff7fef
def v1099 : W := 0xffffff01ffe0f8ffefed01b5a0d8
def v1100 : W := 0xfffffff1fffffffffffde1ffffdd
def v1101 : W := 0xffffff8fffffffffffff8dfffbfe
def v1102 : W := 0xfffffffe1fe000ffedffb615a090
def v1103 : W := 0xfffffffe001807fffddbbe485826
def v1104 : W := 0xfffffffe0000c7ffeffbf71404c5
def v1105 : W := 0xfffffffe0000ffffedffbe1080b6
def v1106 : W := 0xfffffffe0000f8ffefffb71480d8
def v1107 : W := 0xfffffffe0000ffffefdbff00046b
def v1108 : W := 0xfffffffe1818c7ffedfbb6181084
def v1109 : W := 0xfffffffe001f07ffeddbf60a1605
def v1110 : W := 0xfffffffe001f00fffddbb64a5b00
def v1111 : W := 0xfffffffe001f07fffddbfe400d23
def v1112 : W := 0xfffffffe1f0000ffedfbb61e1284
def v1113 : W := 0xfffffffe18e000ffedffb618d094
def v1114 : W := 0xfffffffe60e038fffddfbe40c832
def v1115 : W := 0xfffffffe60e000fffddbb6e16900
def v1116 : W := 0xfffffffe6018fffffddbbe400822
def v1117 : W := 0xfffffffe600038fffddbbee0092a
def v1118 : W := 0xfffffffe60e038ffeddfb6a1a018
def v1119 : W := 0xfffffffe78f800fffddbb6485800
def v1120 : W := 0xfffffffe78e0f8ffedffb6108090
def v1121 : W := 0xffffffff801fc7ffefdbf7000441
def v1122 : W := 0xffffffff800700ffefdbf7a00549
def v1123 : W := 0xffffffff870000ffefdbb7a52048
def v1124 : W := 0xffffffff9f00c0ffeffbb71400c0
def v1125 : W := 0xffffffff870700ffefdbf7060641
def v1126 : W := 0xfffffffffffffff7bfffdffdfdff
def v1127 : W := 0xffffffffe01f00fffddbb6e00900
def v1128 : W := 0xffffffffe000f8ffefdbb7a00048
def v1129 : W := 0xffffffffff1ffffffffbfffe1fef
def v1130 : W := 0xfffffffff8fffffffffffff8ddff
def v1131 : W := 0xfffffffffffff8ffffffb7fffbd8
def v1132 : W := 0xfffffffffff8ffffffffbffdf8fe
def v1133 : W := 0xffffffffffffc7fffffbf7ff7fc5
def v1134 : W := 0xffffffffffffffeffef6dffbffff
def v1135 : W := 0xffffffffffffffffffffff5edef7
def v1136 : W := 0xfffffffffffffffffdffbefbfbb6
def v1137 : W := 0xffffffffffffffffdbffedfffeff
def v1138 : W := 0xfffffffffffffffdf7fdfbffbfff
def v1139 : W := 0xfffffffffffffffafffefffedfff
def v1140 : W := 0xffffffffffffffffeffff7bfb6dd
def v1141 : W := 0xffffffffffffffffffdbffeb7f6b
def v1142 : W := 0xffffffffffffffffff3eedfffff7
def v1143 : W := 0xffffffffffffffffffed5bfffffb
def v1144 : W := 0xfffffffffffffffffffffff5adfb

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (4007717600 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4l : BinaryTree (List W) := (.node [v6,v0,v1,v3,v7] (.node [v8,v0,v1,v2,v9] (.node [v10,v11,v0,v1,v5] (.node [v12,v11,v0,v1,v4] (.node [v13,v2,v14,v3,v4] (.node [v15,v16,v1,v3,v4] .nil .nil) .nil) (.node [v17,v2,v14,v3,v5] (.node [v18,v19,v0,v2,v5] .nil .nil) .nil)) (.node [v20,v2,v14,v4,v5] (.node [v21,v22,v1,v2,v5] (.node [v23,v0,v1,v2,v3] .nil .nil) .nil) (.node [v8,v0,v1,v2,v4] (.node [v8,v0,v1,v2,v24] .nil .nil) .nil))) (.node [v25,v26,v27,v4,v5] (.node [v28,v0,v1,v2,v5] (.node [v28,v29,v0,v1,v2] (.node [v30,v28,v0,v1,v5] .nil .nil) .nil) (.node [v28,v0,v1,v31,v5] (.node [v28,v0,v1,v2,v32] .nil .nil) .nil)) (.node [v6,v33,v0,v1,v4] (.node [v34,v14,v3,v4,v5] (.node [v35,v6,v0,v1,v3] .nil .nil) .nil) (.node [v6,v0,v1,v3,v4] .nil .nil)))) (.node [v11,v0,v1,v4,v36] (.node [v37,v0,v1,v3,v38] (.node [v37,v0,v39,v3,v5] (.node [v37,v40,v0,v3,v5] (.node [v6,v0,v1,v4,v41] .nil .nil) .nil) (.node [v37,v0,v1,v3,v5] (.node [v37,v0,v1,v42,v3] .nil .nil) .nil)) (.node [v11,v0,v43,v4,v5] (.node [v11,v44,v1,v4,v5] (.node [v11,v45,v0,v4,v5] .nil .nil) .nil) (.node [v11,v0,v1,v46,v5] .nil .nil))) (.node [v47,v48,v2,v3,v5] (.node [v49,v0,v50,v2,v3] (.node [v11,v51,v1,v4,v5] (.node [v11,v0,v1,v4,v5] .nil .nil) .nil) (.node [v49,v0,v2,v3,v52] (.node [v49,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v48,v0,v2,v3,v53] (.node [v48,v0,v2,v3,v5] (.node [v48,v54,v0,v2,v3] .nil .nil) .nil) (.node [v48,v2,v3,v55,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by decide +kernel
def tree_4r : BinaryTree (List W) := (.node [v56,v57,v2,v4,v5] (.node [v0,v2,v58,v4,v5] (.node [v0,v59,v3,v60,v5] (.node [v0,v59,v61,v4,v5] (.node [v44,v43,v62,v4,v5] (.node [v19,v0,v2,v4,v5] .nil .nil) .nil) (.node [v0,v59,v3,v4,v5] (.node [v0,v59,v63,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v3,v31,v53] (.node [v0,v1,v3,v31,v64] (.node [v0,v59,v65,v4,v5] .nil .nil) .nil) (.node [v0,v1,v31,v66,v32] (.node [v0,v1,v7,v67,v41] .nil .nil) .nil))) (.node [v22,v1,v2,v3,v64] (.node [v68,v69,v1,v2,v3] (.node [v70,v16,v1,v4,v5] (.node [v71,v22,v1,v2,v3] .nil .nil) .nil) (.node [v22,v1,v2,v3,v5] (.node [v22,v1,v2,v72,v5] .nil .nil) .nil)) (.node [v69,v1,v2,v3,v73] (.node [v69,v1,v2,v3,v4] (.node [v69,v74,v2,v3,v4] .nil .nil) .nil) (.node [v69,v2,v3,v4,v75] .nil .nil)))) (.node [v16,v76,v3,v4,v5] (.node [v16,v1,v77,v3,v5] (.node [v56,v1,v2,v78,v5] (.node [v56,v1,v2,v4,v5] (.node [v56,v1,v2,v79,v5] .nil .nil) .nil) (.node [v80,v16,v3,v4,v5] (.node [v56,v2,v81,v4,v5] .nil .nil) .nil)) (.node [v16,v1,v3,v82,v5] (.node [v16,v1,v3,v4,v5] (.node [v16,v1,v83,v3,v4] .nil .nil) .nil) (.node [v16,v1,v84,v4,v5] .nil .nil))) (.node [v2,v14,v3,v85,v5] (.node [v1,v3,v55,v31,v5] (.node [v1,v2,v3,v55,v32] (.node [v1,v2,v3,v55,v38] .nil .nil) .nil) (.node [v2,v14,v27,v4,v5] (.node [v26,v14,v3,v4,v5] .nil .nil) .nil)) (.node [v2,v3,v73,v86,v75] (.node [v2,v14,v3,v4,v5] (.node [v2,v14,v3,v4,v87] .nil .nil) .nil) (.node [v2,v3,v55,v88,v53] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by decide +kernel
def tree_4 : BinaryTree (List W) := .node [v19,v0,v2,v89,v5] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lllll : BinaryTree (List W) := (.node [v90,v0,v2,v3,v4,v75] (.node [v91,v0,v1,v2,v3,v4] (.node [v92,v93,v1,v2,v3,v4] (.node [v92,v94,v1,v2,v3,v4] (.node [v92,v0,v1,v2,v3,v7] .nil .nil) (.node [v92,v95,v1,v2,v3,v4] .nil .nil)) (.node [v92,v96,v1,v2,v3,v4] (.node [v92,v69,v1,v2,v3,v4] .nil .nil) (.node [v97,v0,v1,v2,v3,v4] .nil .nil))) (.node [v90,v49,v0,v2,v3,v4] (.node [v90,v98,v0,v2,v3,v4] (.node [v90,v98,v0,v50,v2,v3] .nil .nil) (.node [v90,v98,v0,v2,v3,v52] .nil .nil)) (.node [v90,v0,v99,v2,v3,v4] (.node [v90,v100,v0,v2,v3,v4] .nil .nil) (.node [v90,v0,v2,v3,v4,v87] .nil .nil)))) (.node [v101,v0,v1,v2,v3,v4] (.node [v102,v0,v1,v2,v3,v73] (.node [v102,v103,v0,v1,v3,v4] (.node [v102,v104,v0,v1,v3,v4] .nil .nil) (.node [v102,v6,v0,v1,v3,v4] .nil .nil)) (.node [v102,v0,v1,v105,v3,v4] (.node [v102,v0,v1,v106,v3,v4] .nil .nil) (.node [v107,v0,v1,v2,v3,v4] .nil .nil))) (.node [v15,v0,v1,v2,v3,v4] (.node [v108,v0,v1,v2,v3,v4] (.node [v109,v0,v1,v2,v3,v4] .nil .nil) (.node [v15,v110,v1,v111,v3,v4] .nil .nil)) (.node [v112,v113,v0,v1,v2,v4] (.node [v112,v113,v0,v1,v2,v24] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := (.node [v13,v17,v0,v1,v2,v3] (.node [v114,v29,v0,v1,v2,v3] (.node [v112,v0,v1,v2,v4,v36] (.node [v112,v0,v1,v115,v2,v4] (.node [v112,v8,v0,v1,v2,v4] .nil .nil) (.node [v112,v0,v1,v2,v116,v4] .nil .nil)) (.node [v114,v117,v0,v1,v2,v3] (.node [v112,v0,v1,v2,v4,v41] .nil .nil) (.node [v114,v23,v0,v1,v2,v3] .nil .nil))) (.node [v114,v0,v1,v2,v42,v3] (.node [v114,v0,v71,v1,v2,v3] (.node [v114,v54,v0,v1,v2,v3] .nil .nil) (.node [v114,v0,v39,v2,v3,v5] .nil .nil)) (.node [v114,v0,v1,v3,v31,v5] (.node [v114,v0,v1,v2,v72,v5] .nil .nil) (.node [v114,v1,v2,v3,v55,v5] .nil .nil)))) (.node [v12,v10,v0,v1,v2,v3] (.node [v13,v0,v1,v26,v3,v4] (.node [v13,v25,v2,v3,v4,v118] (.node [v13,v20,v0,v1,v2,v4] .nil .nil) (.node [v13,v34,v0,v1,v3,v4] .nil .nil)) (.node [v13,v0,v1,v2,v3,v85] (.node [v13,v0,v1,v2,v27,v4] .nil .nil) (.node [v13,v0,v1,v2,v3,v4] .nil .nil))) (.node [v12,v0,v1,v62,v4,v119] (.node [v12,v44,v1,v2,v3,v4] (.node [v12,v45,v0,v2,v3,v4] .nil .nil) (.node [v12,v0,v43,v2,v3,v4] .nil .nil)) (.node [v12,v0,v1,v2,v3,v4] (.node [v12,v0,v1,v2,v3,v46] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v112,v113,v0,v1,v2,v9] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrl : BinaryTree (List W) := (.node [v120,v121,v0,v2,v3,v5] (.node [v122,v71,v123,v1,v2,v3] (.node [v124,v0,v1,v2,v3,v4] (.node [v125,v0,v1,v2,v3,v4] (.node [v126,v0,v1,v2,v3,v4] .nil .nil) (.node [v127,v0,v1,v2,v3,v4] .nil .nil)) (.node [v128,v0,v1,v2,v3,v4] (.node [v129,v0,v1,v2,v3,v4] .nil .nil) (.node [v130,v0,v1,v2,v3,v4] .nil .nil))) (.node [v122,v22,v1,v2,v3,v5] (.node [v122,v123,v1,v2,v3,v5] (.node [v122,v131,v1,v2,v3,v5] .nil .nil) (.node [v122,v123,v1,v2,v3,v64] .nil .nil)) (.node [v122,v1,v2,v3,v85,v5] (.node [v122,v132,v1,v2,v3,v5] .nil .nil) (.node [v122,v1,v2,v3,v55,v5] .nil .nil)))) (.node [v120,v0,v133,v2,v3,v5] (.node [v120,v0,v1,v2,v3,v38] (.node [v120,v134,v0,v2,v3,v5] (.node [v120,v40,v0,v2,v3,v5] .nil .nil) (.node [v120,v48,v0,v2,v3,v5] .nil .nil)) (.node [v120,v0,v1,v3,v31,v5] (.node [v120,v0,v1,v2,v3,v32] .nil .nil) (.node [v120,v0,v135,v2,v3,v5] .nil .nil))) (.node [v136,v0,v1,v2,v3,v5] (.node [v137,v0,v1,v2,v3,v5] (.node [v138,v0,v1,v2,v3,v5] .nil .nil) (.node [v139,v0,v1,v2,v3,v5] .nil .nil)) (.node [v140,v141,v0,v1,v42,v3] (.node [v136,v0,v76,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := (.node [v142,v0,v1,v2,v3,v5] (.node [v143,v21,v0,v1,v2,v5] (.node [v140,v0,v1,v144,v3,v5] (.node [v140,v37,v0,v1,v3,v5] (.node [v140,v141,v0,v1,v3,v38] .nil .nil) (.node [v140,v0,v1,v145,v3,v5] .nil .nil)) (.node [v140,v0,v1,v3,v31,v5] (.node [v140,v0,v1,v3,v46,v5] .nil .nil) (.node [v143,v146,v0,v1,v2,v5] .nil .nil))) (.node [v143,v0,v1,v2,v3,v53] (.node [v143,v28,v0,v1,v2,v5] (.node [v143,v147,v0,v1,v2,v5] .nil .nil) (.node [v143,v0,v1,v2,v3,v64] .nil .nil)) (.node [v143,v0,v1,v2,v148,v5] (.node [v143,v0,v1,v2,v149,v5] .nil .nil) (.node [v143,v1,v2,v3,v55,v5] .nil .nil)))) (.node [v150,v0,v1,v2,v65,v5] (.node [v151,v0,v1,v2,v3,v5] (.node [v152,v0,v1,v2,v3,v5] (.node [v153,v0,v1,v2,v3,v5] .nil .nil) (.node [v152,v0,v1,v2,v84,v5] .nil .nil)) (.node [v154,v0,v2,v3,v81,v5] (.node [v154,v0,v1,v2,v3,v5] .nil .nil) (.node [v150,v0,v1,v2,v3,v5] .nil .nil))) (.node [v117,v35,v0,v1,v2,v3] (.node [v18,v0,v1,v2,v3,v5] (.node [v18,v0,v155,v2,v156,v5] .nil .nil) (.node [v117,v23,v0,v1,v2,v3] .nil .nil)) (.node [v117,v0,v50,v1,v2,v3] (.node [v117,v0,v68,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v140,v141,v0,v1,v3,v5] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v12,v51,v1,v2,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrll : BinaryTree (List W) := (.node [v10,v51,v1,v2,v3,v5] (.node [v17,v0,v1,v2,v3,v87] (.node [v17,v25,v2,v3,v5,v118] (.node [v117,v0,v2,v3,v4,v75] (.node [v117,v0,v1,v2,v4,v41] .nil .nil) (.node [v17,v20,v0,v1,v2,v5] .nil .nil)) (.node [v17,v0,v1,v26,v3,v5] (.node [v17,v34,v0,v1,v3,v5] .nil .nil) (.node [v17,v0,v1,v2,v27,v5] .nil .nil))) (.node [v10,v0,v43,v2,v3,v5] (.node [v10,v45,v0,v2,v3,v5] (.node [v17,v0,v1,v2,v3,v5] .nil .nil) (.node [v10,v44,v1,v2,v3,v5] .nil .nil)) (.node [v10,v0,v1,v2,v3,v36] (.node [v10,v0,v1,v62,v5,v119] .nil .nil) (.node [v10,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v23,v0,v1,v2,v3] (.node [v157,v0,v1,v2,v3,v5] (.node [v158,v0,v1,v2,v3,v5] (.node [v159,v0,v1,v2,v3,v5] .nil .nil) (.node [v160,v0,v1,v2,v3,v5] .nil .nil)) (.node [v161,v0,v1,v2,v3,v5] (.node [v162,v0,v1,v2,v3,v5] .nil .nil) (.node [v163,v0,v1,v2,v3,v5] .nil .nil))) (.node [v23,v0,v1,v2,v3,v164] (.node [v23,v0,v1,v2,v3,v4] (.node [v23,v0,v1,v2,v3,v165] .nil .nil) (.node [v23,v0,v1,v2,v3,v5] .nil .nil)) (.node [v166,v0,v1,v2,v3,v4] (.node [v166,v0,v1,v2,v3,v89] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := (.node [v167,v19,v0,v2,v4,v5] (.node [v168,v51,v1,v2,v4,v5] (.node [v168,v169,v1,v2,v4,v5] (.node [v168,v0,v1,v4,v31,v5] (.node [v168,v0,v1,v2,v46,v5] .nil .nil) (.node [v168,v170,v1,v2,v4,v5] .nil .nil)) (.node [v168,v171,v1,v2,v4,v5] (.node [v168,v171,v1,v2,v79,v5] .nil .nil) (.node [v168,v171,v1,v2,v78,v5] .nil .nil))) (.node [v172,v123,v1,v2,v3,v5] (.node [v173,v0,v1,v2,v4,v5] (.node [v168,v56,v1,v2,v4,v5] .nil .nil) (.node [v174,v0,v1,v2,v4,v5] .nil .nil)) (.node [v175,v0,v1,v2,v3,v4] (.node [v175,v0,v1,v2,v3,v79] .nil .nil) (.node [v167,v176,v0,v2,v4,v5] .nil .nil)))) (.node [v177,v1,v2,v4,v55,v5] (.node [v167,v0,v2,v81,v4,v5] (.node [v167,v0,v178,v2,v4,v5] (.node [v167,v179,v0,v2,v4,v5] .nil .nil) (.node [v167,v0,v2,v27,v4,v5] .nil .nil)) (.node [v146,v0,v1,v2,v78,v5] (.node [v146,v28,v0,v1,v2,v5] .nil .nil) (.node [v177,v0,v1,v2,v4,v5] .nil .nil))) (.node [v21,v0,v1,v2,v78,v5] (.node [v21,v0,v1,v2,v180,v5] (.node [v21,v181,v1,v2,v182,v5] .nil .nil) (.node [v21,v0,v1,v2,v4,v5] .nil .nil)) (.node [v113,v0,v1,v2,v183,v4] (.node [v113,v8,v0,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v168,v0,v43,v2,v4,v5] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrl : BinaryTree (List W) := (.node [v8,v0,v1,v2,v3,v4] (.node [v20,v0,v1,v2,v4,v5] (.node [v20,v34,v0,v1,v4,v5] (.node [v184,v0,v1,v185,v4,v5] (.node [v184,v11,v0,v1,v4,v5] .nil .nil) (.node [v20,v25,v2,v4,v5,v118] .nil .nil)) (.node [v20,v0,v1,v2,v85,v5] (.node [v20,v0,v1,v26,v4,v5] .nil .nil) (.node [v20,v0,v1,v2,v4,v87] .nil .nil))) (.node [v186,v0,v1,v2,v4,v5] (.node [v187,v0,v1,v2,v4,v5] (.node [v188,v0,v1,v2,v4,v5] .nil .nil) (.node [v189,v0,v1,v2,v4,v5] .nil .nil)) (.node [v190,v0,v1,v2,v4,v5] (.node [v191,v0,v1,v2,v4,v5] .nil .nil) (.node [v8,v0,v1,v2,v192,v4] .nil .nil)))) (.node [v193,v0,v1,v3,v4,v5] (.node [v30,v29,v0,v1,v3,v4] (.node [v8,v0,v1,v2,v4,v5] (.node [v8,v0,v1,v2,v4] .nil .nil) (.node [v8,v0,v1,v2,v4,v194] .nil .nil)) (.node [v30,v0,v1,v3,v4,v5] (.node [v30,v0,v1,v180,v66,v5] .nil .nil) (.node [v30,v0,v1,v3,v4,v32] .nil .nil))) (.node [v28,v0,v1,v2,v66,v5] (.node [v28,v0,v1,v2,v3,v5] (.node [v28,v0,v1,v2,v180,v5] .nil .nil) (.node [v28,v0,v1,v2,v4,v5] .nil .nil)) (.node [v195,v0,v1,v2,v3,v4] (.node [v28,v0,v1,v2,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := (.node [v196,v197,v80,v3,v4,v5] (.node [v25,v26,v3,v4,v5,v118] (.node [v29,v0,v1,v3,v4,v31] (.node [v29,v0,v1,v2,v3,v4] (.node [v29,v0,v1,v2,v24,v3] .nil .nil) (.node [v29,v0,v1,v2,v3,v164] .nil .nil)) (.node [v198,v0,v1,v2,v3,v5] (.node [v198,v0,v1,v2,v83,v3] .nil .nil) (.node [v25,v34,v3,v4,v5,v118] .nil .nil))) (.node [v25,v2,v3,v4,v87,v118] (.node [v25,v2,v27,v4,v5,v118] (.node [v25,v2,v14,v3,v4,v5] .nil .nil) (.node [v25,v2,v3,v85,v5,v118] .nil .nil)) (.node [v196,v70,v197,v1,v4,v5] (.node [v25,v2,v3,v4,v5,v118] .nil .nil) (.node [v196,v199,v1,v3,v4,v5] .nil .nil)))) (.node [v200,v201,v0,v3,v4,v5] (.node [v196,v16,v1,v3,v4,v5] (.node [v196,v197,v1,v84,v4,v5] (.node [v196,v197,v1,v3,v4,v5] .nil .nil) (.node [v196,v197,v76,v3,v4,v5] .nil .nil)) (.node [v202,v0,v1,v2,v3,v5] (.node [v203,v2,v3,v4,v5,v118] .nil .nil) (.node [v200,v201,v0,v63,v3,v5] .nil .nil))) (.node [v141,v37,v0,v1,v3,v5] (.node [v200,v0,v59,v3,v4,v5] (.node [v200,v201,v0,v3,v60,v5] .nil .nil) (.node [v200,v0,v76,v3,v4,v5] .nil .nil)) (.node [v141,v204,v0,v1,v3,v5] (.node [v141,v205,v0,v1,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v29,v0,v1,v2,v180,v66] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v184,v206,v0,v1,v4,v5] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v117,v0,v1,v2,v24,v3] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrlll : BinaryTree (List W) := (.node [v206,v0,v207,v1,v4,v5] (.node [v35,v0,v1,v208,v3,v67] (.node [v209,v0,v1,v2,v3,v5] (.node [v141,v0,v1,v2,v3,v53] (.node [v141,v0,v1,v2,v3,v64] .nil .nil) (.node [v141,v1,v2,v3,v55,v5] .nil .nil)) (.node [v210,v0,v1,v2,v3,v5] (.node [v211,v0,v1,v2,v3,v5] .nil .nil) (.node [v35,v33,v0,v1,v2,v5] .nil .nil))) (.node [v35,v0,v1,v2,v5,v41] (.node [v35,v0,v1,v2,v3,v5] (.node [v35,v0,v1,v2,v42,v3] .nil .nil) (.node [v35,v0,v1,v2,v3,v164] .nil .nil)) (.node [v206,v11,v0,v1,v4,v5] (.node [v104,v6,v0,v1,v3,v4] .nil .nil) (.node [v206,v0,v212,v1,v4,v5] .nil .nil)))) (.node [v34,v0,v1,v3,v4,v5] (.node [v34,v0,v213,v3,v4,v5] (.node [v206,v0,v2,v81,v4,v5] (.node [v206,v0,v1,v214,v4,v5] .nil .nil) (.node [v34,v201,v0,v3,v4,v5] .nil .nil)) (.node [v34,v0,v1,v3,v85,v5] (.node [v34,v0,v1,v27,v4,v5] .nil .nil) (.node [v34,v0,v1,v3,v4,v87] .nil .nil))) (.node [v215,v0,v1,v3,v4,v5] (.node [v216,v0,v1,v3,v4,v5] (.node [v34,v0,v76,v3,v4,v5] .nil .nil) (.node [v217,v0,v1,v3,v4,v5] .nil .nil)) (.node [v218,v0,v1,v3,v4,v5] (.node [v219,v0,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := (.node [v220,v0,v1,v2,v3,v5] (.node [v33,v0,v1,v2,v4,v5] (.node [v6,v0,v1,v3,v4] (.node [v6,v0,v1,v208,v3,v4] (.node [v221,v0,v1,v2,v4,v5] .nil .nil) (.node [v6,v0,v1,v2,v3,v4] .nil .nil)) (.node [v6,v0,v1,v3,v4,v67] (.node [v6,v0,v1,v3,v4,v5] .nil .nil) (.node [v33,v0,v1,v208,v4,v67] .nil .nil))) (.node [v37,v0,v1,v3,v4,v5] (.node [v37,v0,v1,v222,v3,v5] (.node [v33,v0,v1,v2,v7,v5] .nil .nil) (.node [v37,v0,v1,v2,v3,v5] .nil .nil)) (.node [v37,v0,v1,v3,v5] (.node [v37,v0,v1,v3,v223,v5] .nil .nil) (.node [v224,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v201,v0,v2,v27,v4,v5] (.node [v11,v0,v1,v4,v5] (.node [v11,v0,v1,v2,v4,v5] (.node [v11,v0,v1,v62,v4,v5] .nil .nil) (.node [v11,v0,v1,v3,v4,v5] .nil .nil)) (.node [v225,v0,v1,v2,v3,v4] (.node [v11,v0,v1,v4,v5,v119] .nil .nil) (.node [v201,v0,v59,v3,v4,v5] .nil .nil))) (.node [v201,v2,v3,v4,v55,v5] (.node [v201,v0,v226,v3,v4,v5] (.node [v201,v0,v2,v3,v85,v5] .nil .nil) (.node [v201,v0,v227,v3,v4,v5] .nil .nil)) (.node [v228,v0,v2,v3,v4,v5] (.node [v229,v0,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v230,v0,v1,v2,v4,v5] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrl : BinaryTree (List W) := (.node [v176,v0,v43,v2,v4,v5] (.node [v110,v1,v111,v3,v82,v5] (.node [v110,v1,v83,v111,v3,v4] (.node [v110,v16,v1,v3,v4,v5] (.node [v231,v0,v1,v2,v3,v4] .nil .nil) (.node [v110,v1,v77,v111,v3,v5] .nil .nil)) (.node [v110,v1,v232,v3,v4,v5] (.node [v110,v1,v233,v3,v4,v5] .nil .nil) (.node [v110,v1,v111,v3,v4,v5] .nil .nil))) (.node [v234,v0,v1,v3,v4,v5] (.node [v235,v0,v1,v77,v2,v3] (.node [v236,v123,v1,v2,v3,v5] .nil .nil) (.node [v235,v0,v1,v2,v3,v4] .nil .nil)) (.node [v176,v19,v0,v2,v4,v5] (.node [v237,v0,v1,v3,v4,v5] .nil .nil) (.node [v176,v0,v238,v2,v4,v5] .nil .nil)))) (.node [v40,v0,v222,v3,v223,v5] (.node [v121,v0,v2,v3,v60,v5] (.node [v176,v0,v2,v65,v4,v5] (.node [v176,v0,v2,v239,v4,v5] .nil .nil) (.node [v121,v48,v0,v2,v3,v5] .nil .nil)) (.node [v240,v0,v3,v4,v31,v5] (.node [v240,v0,v2,v3,v4,v5] .nil .nil) (.node [v40,v0,v241,v2,v3,v5] .nil .nil))) (.node [v98,v0,v242,v2,v3,v4] (.node [v40,v0,v2,v3,v60,v5] (.node [v40,v0,v2,v3,v4,v5] .nil .nil) (.node [v98,v49,v0,v2,v3,v4] .nil .nil)) (.node [v243,v244,v2,v3,v4,v5] (.node [v243,v245,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := (.node [v49,v0,v2,v3,v4,v5] (.node [v246,v0,v2,v3,v4,v5] (.node [v45,v0,v2,v3,v4,v36] (.node [v45,v0,v62,v4,v5,v119] (.node [v45,v44,v2,v3,v4,v5] .nil .nil) (.node [v45,v0,v2,v3,v46,v5] .nil .nil)) (.node [v45,v51,v2,v3,v4,v5] (.node [v45,v0,v2,v3,v4,v5] .nil .nil) (.node [v247,v0,v2,v3,v4,v5] .nil .nil))) (.node [v248,v0,v2,v3,v4,v5] (.node [v249,v0,v2,v3,v4,v5] (.node [v250,v0,v2,v3,v4,v5] .nil .nil) (.node [v251,v0,v2,v3,v4,v5] .nil .nil)) (.node [v49,v0,v1,v2,v3,v4] (.node [v49,v0,v252,v2,v3,v4] .nil .nil) (.node [v49,v0,v2,v3,v4] .nil .nil)))) (.node [v48,v0,v1,v2,v3,v5] (.node [v47,v1,v2,v3,v4,v5] (.node [v47,v54,v1,v2,v3,v4] (.node [v49,v0,v2,v3,v4,v253] .nil .nil) (.node [v47,v241,v2,v3,v88,v5] .nil .nil)) (.node [v254,v1,v2,v3,v4,v5] (.node [v47,v1,v2,v3,v4,v53] .nil .nil) (.node [v48,v0,v241,v2,v3,v5] .nil .nil))) (.node [v255,v0,v1,v2,v3,v4] (.node [v48,v0,v2,v3,v88,v5] (.node [v48,v0,v2,v3,v4,v5] .nil .nil) (.node [v48,v0,v2,v3,v5] .nil .nil)) (.node [v54,v0,v50,v1,v2,v3] (.node [v54,v0,v241,v2,v3,v88] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v243,v2,v14,v3,v4,v5] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v231,v0,v1,v63,v2,v3] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrll : BinaryTree (List W) := (.node [v256,v56,v1,v2,v4,v5] (.node [v19,v0,v2,v156,v4,v5] (.node [v257,v1,v2,v3,v4,v5] (.node [v54,v1,v2,v3,v4,v55] (.node [v54,v0,v1,v2,v3,v164] .nil .nil) (.node [v258,v1,v2,v3,v4,v5] .nil .nil)) (.node [v19,v0,v1,v2,v4,v5] (.node [v19,v0,v155,v2,v4,v5] .nil .nil) (.node [v19,v0,v2,v3,v4,v5] .nil .nil))) (.node [v256,v0,v1,v2,v46,v5] (.node [v259,v0,v1,v2,v3,v4] (.node [v19,v0,v2,v4,v5] .nil .nil) (.node [v256,v0,v43,v2,v4,v5] .nil .nil)) (.node [v256,v260,v1,v2,v4,v5] (.node [v256,v0,v1,v4,v31,v5] .nil .nil) (.node [v256,v51,v1,v2,v4,v5] .nil .nil)))) (.node [v261,v245,v2,v3,v4,v5] (.node [v256,v1,v2,v262,v4,v5] (.node [v256,v1,v2,v84,v4,v5] (.node [v256,v57,v2,v263,v4,v5] .nil .nil) (.node [v256,v1,v2,v264,v4,v5] .nil .nil)) (.node [v256,v1,v2,v263,v4,v5] (.node [v256,v1,v2,v265,v4,v5] .nil .nil) (.node [v256,v2,v263,v81,v4,v5] .nil .nil))) (.node [v266,v1,v2,v3,v4,v5] (.node [v267,v1,v2,v3,v4,v5] (.node [v268,v245,v2,v3,v4,v5] .nil .nil) (.node [v269,v1,v2,v3,v4,v5] .nil .nil)) (.node [v270,v2,v3,v4,v5,v118] (.node [v271,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := (.node [v272,v123,v1,v2,v3,v5] (.node [v273,v68,v1,v2,v3,v86] (.node [v274,v1,v2,v3,v182,v5] (.node [v181,v1,v2,v3,v55,v5] (.node [v181,v1,v2,v72,v182,v5] .nil .nil) (.node [v181,v1,v2,v3,v182,v5] .nil .nil)) (.node [v273,v0,v1,v2,v3,v7] (.node [v275,v1,v2,v3,v182,v5] .nil .nil) (.node [v273,v276,v1,v2,v3,v4] .nil .nil))) (.node [v273,v1,v2,v3,v4,v277] (.node [v273,v74,v2,v3,v4,v86] (.node [v273,v69,v1,v2,v3,v4] .nil .nil) (.node [v273,v1,v2,v278,v3,v4] .nil .nil)) (.node [v273,v1,v2,v3,v73,v86] (.node [v273,v1,v2,v3,v4,v86] .nil .nil) (.node [v273,v2,v3,v4,v86,v75] .nil .nil)))) (.node [v44,v1,v62,v4,v5,v119] (.node [v279,v1,v2,v3,v4,v5] (.node [v280,v245,v2,v3,v4,v5] (.node [v281,v2,v3,v4,v5,v118] .nil .nil) (.node [v282,v1,v2,v3,v4,v5] .nil .nil)) (.node [v283,v1,v2,v3,v182,v5] (.node [v284,v1,v2,v3,v4,v5] .nil .nil) (.node [v44,v43,v2,v3,v4,v5] .nil .nil))) (.node [v285,v1,v2,v3,v4,v5] (.node [v44,v1,v2,v3,v4,v36] (.node [v44,v1,v2,v3,v46,v5] .nil .nil) (.node [v44,v1,v2,v3,v4,v5] .nil .nil)) (.node [v286,v1,v2,v3,v4,v5] (.node [v287,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v181,v22,v1,v2,v3,v5] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrl : BinaryTree (List W) := (.node [v0,v59,v3,v4,v5] (.node [v0,v71,v1,v2,v3,v4] (.node [v288,v1,v2,v3,v4,v5] (.node [v289,v1,v2,v3,v4,v5] (.node [v290,v1,v2,v3,v4,v5] .nil .nil) (.node [v291,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v292,v1,v2,v3,v4] (.node [v0,v293,v1,v2,v3,v4] .nil .nil) (.node [v0,v71,v68,v1,v2,v3] .nil .nil))) (.node [v0,v59,v213,v3,v4,v5] (.node [v0,v294,v1,v2,v3,v4] (.node [v0,v71,v1,v2,v3,v164] .nil .nil) (.node [v0,v295,v1,v2,v3,v4] .nil .nil)) (.node [v0,v59,v2,v3,v4,v5] (.node [v0,v59,v1,v3,v4,v5] .nil .nil) (.node [v0,v59,v296,v3,v4,v5] .nil .nil)))) (.node [v0,v297,v1,v2,v4,v5] (.node [v0,v298,v1,v2,v4,v5] (.node [v0,v61,v213,v296,v4,v5] (.node [v0,v299,v1,v2,v4,v5] .nil .nil) (.node [v0,v61,v1,v2,v4,v5] .nil .nil)) (.node [v0,v70,v1,v2,v4,v5] (.node [v0,v300,v1,v2,v4,v5] .nil .nil) (.node [v0,v301,v1,v2,v4,v5] .nil .nil))) (.node [v0,v302,v1,v2,v3,v5] (.node [v0,v303,v1,v2,v4,v5] (.node [v0,v304,v1,v2,v4,v5] .nil .nil) (.node [v0,v305,v1,v2,v4,v5] .nil .nil)) (.node [v0,v306,v1,v2,v3,v5] (.node [v0,v307,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := (.node [v0,v123,v1,v2,v3,v32] (.node [v0,v213,v296,v3,v4,v5] (.node [v0,v213,v308,v3,v4,v5] (.node [v0,v213,v2,v27,v4,v5] (.node [v0,v213,v76,v3,v4,v5] .nil .nil) (.node [v0,v213,v2,v3,v85,v5] .nil .nil)) (.node [v0,v213,v309,v3,v4,v5] (.node [v0,v213,v310,v3,v4,v5] .nil .nil) (.node [v0,v213,v311,v3,v4,v5] .nil .nil))) (.node [v0,v312,v1,v3,v4,v5] (.node [v0,v313,v1,v3,v4,v5] (.node [v0,v213,v296,v65,v4,v5] .nil .nil) (.node [v0,v314,v1,v3,v4,v5] .nil .nil)) (.node [v0,v315,v1,v2,v3,v5] (.node [v0,v316,v1,v3,v4,v5] .nil .nil) (.node [v0,v123,v1,v2,v3,v38] .nil .nil)))) (.node [v0,v68,v2,v3,v5,v75] (.node [v0,v317,v1,v2,v3,v5] (.node [v0,v318,v1,v2,v3,v5] (.node [v0,v123,v1,v3,v31,v5] .nil .nil) (.node [v0,v319,v1,v2,v3,v5] .nil .nil)) (.node [v0,v68,v1,v2,v3,v5] (.node [v0,v68,v74,v2,v3,v5] .nil .nil) (.node [v0,v68,v1,v2,v3,v164] .nil .nil))) (.node [v0,v320,v2,v3,v4,v5] (.node [v0,v69,v1,v2,v3,v4] (.node [v0,v22,v1,v2,v3,v5] .nil .nil) (.node [v0,v245,v2,v65,v4,v5] .nil .nil)) (.node [v0,v74,v2,v3,v4,v5] (.node [v0,v321,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v0,v322,v1,v2,v3,v4] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v323,v1,v2,v3,v4,v5] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v54,v0,v1,v2,v3,v4] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v141,v0,v1,v324,v3,v5] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rllll : BinaryTree (List W) := (.node [v0,v325,v1,v2,v3,v5] (.node [v0,v326,v2,v3,v4,v5] (.node [v0,v57,v2,v3,v4,v5] (.node [v0,v56,v1,v2,v4,v5] (.node [v0,v327,v2,v3,v4,v5] .nil .nil) (.node [v0,v328,v2,v3,v4,v5] .nil .nil)) (.node [v0,v329,v2,v3,v4,v5] (.node [v0,v330,v2,v3,v4,v5] .nil .nil) (.node [v0,v80,v2,v3,v4,v5] .nil .nil))) (.node [v0,v331,v2,v3,v4,v5] (.node [v0,v332,v2,v3,v4,v5] (.node [v0,v333,v2,v3,v4,v5] .nil .nil) (.node [v0,v334,v2,v3,v4,v5] .nil .nil)) (.node [v0,v335,v1,v2,v3,v4] (.node [v0,v336,v1,v2,v3,v5] .nil .nil) (.node [v0,v16,v1,v3,v4,v5] .nil .nil)))) (.node [v0,v241,v1,v2,v3,v32] (.node [v0,v155,v2,v156,v4,v5] (.node [v0,v155,v2,v81,v4,v5] (.node [v0,v155,v2,v89,v156,v5] .nil .nil) (.node [v0,v155,v2,v65,v4,v5] .nil .nil)) (.node [v0,v337,v2,v3,v4,v5] (.node [v0,v338,v2,v3,v4,v5] .nil .nil) (.node [v0,v241,v1,v2,v3,v38] .nil .nil))) (.node [v0,v241,v2,v3,v339,v5] (.node [v0,v241,v340,v2,v3,v5] (.node [v0,v241,v1,v3,v31,v5] .nil .nil) (.node [v0,v241,v341,v2,v3,v5] .nil .nil)) (.node [v0,v241,v2,v3,v342,v5] (.node [v0,v241,v2,v3,v60,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := (.node [v0,v343,v2,v3,v4,v5] (.node [v0,v344,v1,v2,v3,v5] (.node [v0,v345,v1,v2,v3,v5] (.node [v0,v241,v2,v3,v88,v53] (.node [v0,v241,v2,v3,v88,v5] .nil .nil) (.node [v0,v346,v1,v2,v3,v5] .nil .nil)) (.node [v0,v50,v1,v2,v3,v5] (.node [v0,v347,v1,v2,v3,v5] .nil .nil) (.node [v0,v50,v1,v2,v3,v164] .nil .nil))) (.node [v0,v348,v3,v4,v31,v5] (.node [v0,v349,v2,v3,v4,v5] (.node [v0,v350,v2,v3,v4,v5] .nil .nil) (.node [v0,v348,v2,v3,v4,v5] .nil .nil)) (.node [v0,v39,v2,v3,v4,v5] (.node [v0,v39,v222,v3,v223,v5] .nil .nil) (.node [v0,v39,v2,v3,v5,v164] .nil .nil)))) (.node [v0,v351,v2,v3,v4,v5] (.node [v0,v252,v2,v3,v4,v253] (.node [v0,v352,v2,v3,v4,v5] (.node [v0,v353,v2,v3,v4,v5] .nil .nil) (.node [v0,v252,v2,v3,v4,v75] .nil .nil)) (.node [v0,v354,v2,v3,v4,v5] (.node [v0,v355,v2,v3,v4,v5] .nil .nil) (.node [v0,v356,v2,v3,v4,v253] .nil .nil))) (.node [v0,v43,v2,v3,v4,v36] (.node [v0,v43,v62,v4,v5,v119] (.node [v0,v357,v2,v3,v4,v5] .nil .nil) (.node [v0,v43,v2,v3,v46,v5] .nil .nil)) (.node [v0,v43,v2,v65,v4,v5] (.node [v0,v43,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v0,v241,v2,v3,v358,v5] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrl : BinaryTree (List W) := (.node [v0,v1,v77,v2,v3,v5] (.node [v0,v359,v2,v3,v4,v5] (.node [v0,v360,v2,v3,v4,v5] (.node [v0,v361,v2,v3,v4,v5] (.node [v0,v362,v2,v3,v4,v5] .nil .nil) (.node [v0,v363,v2,v3,v4,v5] .nil .nil)) (.node [v0,v364,v2,v3,v4,v5] (.node [v0,v365,v2,v3,v4,v5] .nil .nil) (.node [v0,v366,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v367,v2,v4,v5] (.node [v0,v1,v368,v2,v3,v5] (.node [v0,v369,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v370,v2,v3,v4] .nil .nil)) (.node [v0,v1,v371,v2,v3,v5] (.node [v0,v1,v372,v2,v4,v5] .nil .nil) (.node [v0,v1,v373,v2,v3,v5] .nil .nil)))) (.node [v0,v1,v374,v2,v3,v5] (.node [v0,v1,v375,v2,v3,v5] (.node [v0,v1,v376,v2,v3,v5] (.node [v0,v1,v77,v2,v3,v377] .nil .nil) (.node [v0,v1,v378,v2,v3,v5] .nil .nil)) (.node [v0,v1,v63,v2,v3,v379] (.node [v0,v1,v63,v2,v3,v5] .nil .nil) (.node [v0,v1,v380,v2,v3,v5] .nil .nil))) (.node [v0,v1,v381,v2,v3,v4] (.node [v0,v1,v382,v2,v3,v5] (.node [v0,v1,v383,v2,v3,v5] .nil .nil) (.node [v0,v1,v384,v2,v3,v4] .nil .nil)) (.node [v0,v1,v62,v4,v36,v119] (.node [v0,v1,v62,v46,v5,v119] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := (.node [v0,v1,v385,v3,v4,v5] (.node [v0,v1,v208,v386,v3,v4] (.node [v0,v1,v222,v3,v223,v5] (.node [v0,v1,v387,v4,v5,v119] (.node [v0,v1,v388,v4,v5,v119] .nil .nil) (.node [v0,v1,v222,v3,v31,v5] .nil .nil)) (.node [v0,v1,v389,v3,v223,v5] (.node [v0,v1,v390,v3,v223,v5] .nil .nil) (.node [v0,v1,v208,v2,v3,v73] .nil .nil))) (.node [v0,v1,v208,v3,v7,v67] (.node [v0,v1,v208,v3,v4,v391] (.node [v0,v1,v208,v392,v3,v4] .nil .nil) (.node [v0,v1,v208,v3,v4,v67] .nil .nil)) (.node [v0,v1,v393,v3,v4,v5] (.node [v0,v1,v208,v4,v67,v41] .nil .nil) (.node [v0,v1,v394,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v395,v3,v4,v5] (.node [v0,v1,v26,v3,v85,v5] (.node [v0,v1,v396,v3,v223,v5] (.node [v0,v1,v397,v4,v5,v119] .nil .nil) (.node [v0,v1,v26,v27,v4,v5] .nil .nil)) (.node [v0,v1,v26,v3,v4,v5] (.node [v0,v1,v26,v3,v4,v87] .nil .nil) (.node [v0,v1,v398,v3,v4,v5] .nil .nil))) (.node [v0,v1,v399,v3,v4,v5] (.node [v0,v1,v400,v3,v4,v5] (.node [v0,v1,v401,v3,v4,v5] .nil .nil) (.node [v0,v1,v402,v3,v4,v5] .nil .nil)) (.node [v0,v1,v403,v3,v4,v5] (.node [v0,v1,v404,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v1,v62,v4,v5,v119] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v43,v2,v156,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrll : BinaryTree (List W) := (.node [v0,v1,v2,v405,v3,v4] (.node [v0,v1,v2,v406,v3,v5] (.node [v0,v1,v2,v407,v3,v4] (.node [v0,v1,v2,v42,v3,v4] (.node [v0,v1,v2,v408,v3,v4] .nil .nil) (.node [v0,v1,v2,v42,v3,v164] .nil .nil)) (.node [v0,v1,v2,v409,v3,v5] (.node [v0,v1,v2,v410,v3,v4] .nil .nil) (.node [v0,v1,v2,v411,v3,v4] .nil .nil))) (.node [v0,v1,v2,v83,v3,v4] (.node [v0,v1,v2,v412,v3,v4] (.node [v0,v1,v2,v413,v3,v4] .nil .nil) (.node [v0,v1,v2,v414,v3,v4] .nil .nil)) (.node [v0,v1,v2,v415,v3,v4] (.node [v0,v1,v2,v83,v3,v416] .nil .nil) (.node [v0,v1,v2,v417,v3,v4] .nil .nil)))) (.node [v0,v1,v2,v180,v78,v5] (.node [v0,v1,v2,v180,v3,v53] (.node [v0,v1,v2,v418,v3,v4] (.node [v0,v1,v2,v419,v3,v5] .nil .nil) (.node [v0,v1,v2,v180,v3,v64] .nil .nil)) (.node [v0,v1,v2,v180,v420,v5] (.node [v0,v1,v2,v180,v421,v5] .nil .nil) (.node [v0,v1,v2,v180,v422,v5] .nil .nil))) (.node [v0,v1,v2,v180,v66,v32] (.node [v0,v1,v2,v180,v423,v5] (.node [v0,v1,v2,v180,v424,v5] .nil .nil) (.node [v0,v1,v2,v180,v66,v5] .nil .nil)) (.node [v0,v1,v2,v425,v3,v5] (.node [v0,v1,v2,v426,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v427,v4,v194] (.node [v0,v1,v2,v72,v5,v164] (.node [v0,v1,v2,v428,v4,v5] (.node [v0,v1,v2,v24,v3,v164] (.node [v0,v1,v2,v24,v3,v5] .nil .nil) (.node [v0,v1,v2,v429,v3,v5] .nil .nil)) (.node [v0,v1,v2,v430,v4,v5] (.node [v0,v1,v2,v431,v4,v5] .nil .nil) (.node [v0,v1,v2,v72,v4,v5] .nil .nil))) (.node [v0,v1,v2,v192,v4,v41] (.node [v0,v1,v2,v432,v4,v5] (.node [v0,v1,v2,v433,v4,v5] .nil .nil) (.node [v0,v1,v2,v434,v4,v5] .nil .nil)) (.node [v0,v1,v2,v435,v4,v5] (.node [v0,v1,v2,v192,v4,v194] .nil .nil) (.node [v0,v1,v2,v436,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v437,v4,v5] (.node [v0,v1,v2,v27,v4,v87] (.node [v0,v1,v2,v438,v4,v5] (.node [v0,v1,v2,v439,v4,v5] .nil .nil) (.node [v0,v1,v2,v27,v85,v5] .nil .nil)) (.node [v0,v1,v2,v440,v4,v5] (.node [v0,v1,v2,v27,v4,v5] .nil .nil) (.node [v0,v1,v2,v441,v4,v5] .nil .nil))) (.node [v0,v1,v2,v442,v4,v5] (.node [v0,v1,v2,v443,v4,v5] (.node [v0,v1,v2,v444,v4,v5] .nil .nil) (.node [v0,v1,v2,v445,v4,v5] .nil .nil)) (.node [v0,v1,v2,v446,v4,v5] (.node [v0,v1,v2,v447,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v1,v2,v448,v3,v5] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v89,v5] (.node [v0,v1,v2,v3,v449,v5] (.node [v0,v1,v2,v3,v79,v5] (.node [v0,v1,v2,v3,v450,v5] (.node [v0,v1,v2,v3,v451,v4] .nil .nil) (.node [v0,v1,v2,v3,v452,v5] .nil .nil)) (.node [v0,v1,v2,v3,v453,v5] (.node [v0,v1,v2,v3,v79,v454] .nil .nil) (.node [v0,v1,v2,v3,v455,v5] .nil .nil))) (.node [v0,v1,v2,v3,v456,v5] (.node [v0,v1,v2,v3,v457,v4] (.node [v0,v1,v2,v3,v458,v5] .nil .nil) (.node [v0,v1,v2,v3,v459,v4] .nil .nil)) (.node [v0,v1,v2,v3,v460,v5] (.node [v0,v1,v2,v3,v461,v4] .nil .nil) (.node [v0,v1,v2,v3,v462,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v463,v164] (.node [v0,v1,v2,v3,v464,v5] (.node [v0,v1,v2,v3,v465,v5] (.node [v0,v1,v2,v3,v89,v466] .nil .nil) (.node [v0,v1,v2,v3,v467,v5] .nil .nil)) (.node [v0,v1,v2,v3,v468,v164] (.node [v0,v1,v2,v3,v165,v164] .nil .nil) (.node [v0,v1,v2,v3,v469,v164] .nil .nil))) (.node [v0,v1,v2,v3,v470,v5] (.node [v0,v1,v2,v3,v471,v5] (.node [v0,v1,v2,v3,v472,v5] .nil .nil) (.node [v0,v1,v2,v3,v473,v164] .nil .nil)) (.node [v0,v1,v2,v3,v85,v5] (.node [v0,v1,v2,v3,v85,v87] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v474] (.node [v0,v1,v2,v3,v475,v5] (.node [v0,v1,v2,v3,v46,v5] (.node [v0,v1,v2,v3,v476,v5] (.node [v0,v1,v2,v3,v477,v5] .nil .nil) (.node [v0,v1,v2,v3,v46,v36] .nil .nil)) (.node [v0,v1,v2,v3,v478,v5] (.node [v0,v1,v2,v3,v479,v5] .nil .nil) (.node [v0,v1,v2,v3,v480,v5] .nil .nil))) (.node [v0,v1,v2,v3,v481,v5] (.node [v0,v1,v2,v3,v482,v5] (.node [v0,v1,v2,v3,v483,v5] .nil .nil) (.node [v0,v1,v2,v3,v484,v5] .nil .nil)) (.node [v0,v1,v2,v3,v485,v5] (.node [v0,v1,v2,v3,v486,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v87] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v487] (.node [v0,v1,v2,v3,v4,v488] (.node [v0,v1,v2,v3,v4,v489] (.node [v0,v1,v2,v3,v4,v490] .nil .nil) (.node [v0,v1,v2,v3,v4,v36] .nil .nil)) (.node [v0,v1,v2,v3,v4,v491] (.node [v0,v1,v2,v3,v4,v492] .nil .nil) (.node [v0,v1,v2,v3,v4,v493] .nil .nil))) (.node [v0,v1,v2,v3,v4,v494] (.node [v0,v1,v2,v3,v4,v495] (.node [v0,v1,v2,v3,v4,v496] .nil .nil) (.node [v0,v1,v2,v3,v4,v497] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v498] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v499,v5] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v500,v5] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v1,v2,v501,v3,v4] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v502] (.node [v0,v1,v2,v3,v4,v503] (.node [v0,v1,v2,v3,v4,v504] (.node [v0,v1,v2,v3,v4,v505] (.node [v0,v1,v2,v3,v4,v506] .nil .nil) (.node [v0,v1,v2,v3,v4,v507] .nil .nil)) (.node [v0,v1,v2,v3,v4,v508] (.node [v0,v1,v2,v3,v4,v509] .nil .nil) (.node [v0,v1,v2,v3,v4,v510] .nil .nil))) (.node [v0,v1,v2,v3,v4,v511] (.node [v0,v1,v2,v3,v4,v512] (.node [v0,v1,v2,v3,v4,v513] .nil .nil) (.node [v0,v1,v2,v3,v4,v514] .nil .nil)) (.node [v0,v1,v2,v3,v4,v515] (.node [v0,v1,v2,v3,v4,v516] .nil .nil) (.node [v0,v1,v2,v3,v4,v517] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v518] (.node [v0,v1,v2,v3,v4,v519] (.node [v0,v1,v2,v3,v4,v38] (.node [v0,v1,v2,v3,v4,v520] .nil .nil) (.node [v0,v1,v2,v3,v4,v521] .nil .nil)) (.node [v0,v1,v2,v3,v4,v522] (.node [v0,v1,v2,v3,v4,v523] .nil .nil) (.node [v0,v1,v2,v3,v4,v524] .nil .nil))) (.node [v0,v1,v2,v3,v4,v525] (.node [v0,v1,v2,v3,v4,v526] (.node [v0,v1,v2,v3,v4,v527] .nil .nil) (.node [v0,v1,v2,v3,v4,v64] .nil .nil)) (.node [v0,v1,v2,v3,v4,v528] (.node [v0,v1,v2,v3,v4,v53] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v529,v5] (.node [v0,v1,v2,v3,v530,v5] (.node [v0,v1,v2,v3,v4,v531] (.node [v0,v1,v2,v3,v4,v532] (.node [v0,v1,v2,v3,v4,v379] .nil .nil) (.node [v0,v1,v2,v3,v4,v32] .nil .nil)) (.node [v0,v1,v2,v3,v4,v466] (.node [v0,v1,v2,v3,v4,v454] .nil .nil) (.node [v0,v1,v2,v3,v533,v5] .nil .nil))) (.node [v0,v1,v2,v3,v534,v5] (.node [v0,v1,v2,v3,v535,v5] (.node [v0,v1,v2,v3,v536,v5] .nil .nil) (.node [v0,v1,v2,v3,v537,v5] .nil .nil)) (.node [v0,v1,v2,v3,v538,v5] (.node [v0,v1,v2,v3,v539,v5] .nil .nil) (.node [v0,v1,v2,v3,v540,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v78,v5] (.node [v0,v1,v2,v3,v541,v5] (.node [v0,v1,v2,v3,v542,v5] (.node [v0,v1,v2,v3,v543,v5] .nil .nil) (.node [v0,v1,v2,v3,v544,v5] .nil .nil)) (.node [v0,v1,v2,v3,v545,v5] (.node [v0,v1,v2,v3,v546,v5] .nil .nil) (.node [v0,v1,v2,v3,v547,v5] .nil .nil))) (.node [v0,v1,v2,v3,v9,v5] (.node [v0,v1,v2,v3,v548,v164] (.node [v0,v1,v2,v3,v549,v5] .nil .nil) (.node [v0,v1,v2,v3,v550,v5] .nil .nil)) (.node [v0,v1,v2,v3,v551,v5] (.node [v0,v1,v2,v3,v552,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v377] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v553,v5] (.node [v0,v1,v2,v3,v82,v5] (.node [v0,v1,v2,v3,v554,v5] (.node [v0,v1,v2,v3,v555,v5] (.node [v0,v1,v2,v3,v556,v5] .nil .nil) (.node [v0,v1,v2,v3,v557,v5] .nil .nil)) (.node [v0,v1,v2,v3,v60,v5] (.node [v0,v1,v2,v3,v558,v5] .nil .nil) (.node [v0,v1,v2,v3,v559,v5] .nil .nil))) (.node [v0,v1,v2,v3,v560,v164] (.node [v0,v1,v2,v3,v561,v5] (.node [v0,v1,v2,v3,v562,v5] .nil .nil) (.node [v0,v1,v2,v3,v563,v5] .nil .nil)) (.node [v0,v1,v2,v3,v52,v5] (.node [v0,v1,v2,v3,v564,v5] .nil .nil) (.node [v0,v1,v2,v3,v565,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v182,v32] (.node [v0,v1,v2,v3,v566,v5] (.node [v0,v1,v2,v3,v567,v164] (.node [v0,v1,v2,v3,v568,v5] .nil .nil) (.node [v0,v1,v2,v3,v73,v5] .nil .nil)) (.node [v0,v1,v2,v3,v569,v5] (.node [v0,v1,v2,v3,v570,v5] .nil .nil) (.node [v0,v1,v2,v3,v182,v38] .nil .nil))) (.node [v0,v1,v2,v3,v571,v5] (.node [v0,v1,v2,v3,v572,v5] (.node [v0,v1,v2,v3,v573,v5] .nil .nil) (.node [v0,v1,v2,v3,v574,v5] .nil .nil)) (.node [v0,v1,v2,v3,v7,v5] (.node [v0,v1,v2,v3,v575,v164] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v576,v4,v5] (.node [v0,v1,v2,v577,v4,v5] (.node [v0,v1,v2,v3,v223,v53] (.node [v0,v1,v2,v3,v578,v5] (.node [v0,v1,v2,v3,v579,v5] .nil .nil) (.node [v0,v1,v2,v3,v223,v64] .nil .nil)) (.node [v0,v1,v2,v3,v5,v416] (.node [v0,v1,v2,v3,v580,v5] .nil .nil) (.node [v0,v1,v2,v581,v4,v5] .nil .nil))) (.node [v0,v1,v2,v582,v4,v5] (.node [v0,v1,v2,v583,v4,v5] (.node [v0,v1,v2,v584,v4,v5] .nil .nil) (.node [v0,v1,v2,v585,v4,v5] .nil .nil)) (.node [v0,v1,v2,v586,v4,v5] (.node [v0,v1,v2,v587,v4,v5] .nil .nil) (.node [v0,v1,v2,v588,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v589,v4,v5] (.node [v0,v1,v2,v590,v4,v5] (.node [v0,v1,v2,v591,v4,v5] (.node [v0,v1,v2,v592,v4,v5] .nil .nil) (.node [v0,v1,v2,v450,v84,v5] .nil .nil)) (.node [v0,v1,v2,v593,v4,v5] (.node [v0,v1,v2,v594,v4,v5] .nil .nil) (.node [v0,v1,v2,v84,v4,v5] .nil .nil))) (.node [v0,v1,v2,v595,v4,v5] (.node [v0,v1,v2,v462,v65,v5] (.node [v0,v1,v2,v596,v4,v5] .nil .nil) (.node [v0,v1,v2,v597,v4,v5] .nil .nil)) (.node [v0,v1,v2,v598,v4,v5] (.node [v0,v1,v2,v65,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v599,v5] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v600,v5] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrll : BinaryTree (List W) := (.node [v0,v1,v601,v3,v4,v5] (.node [v0,v1,v602,v3,v4,v5] (.node [v0,v1,v2,v4,v5,v603] (.node [v0,v1,v2,v4,v36,v194] (.node [v0,v1,v2,v4,v36,v41] .nil .nil) (.node [v0,v1,v2,v4,v5,v41] .nil .nil)) (.node [v0,v1,v2,v4,v41,v164] (.node [v0,v1,v2,v4,v5,v604] .nil .nil) (.node [v0,v1,v2,v7,v5,v41] .nil .nil))) (.node [v0,v1,v605,v3,v4,v5] (.node [v0,v1,v606,v3,v4,v5] (.node [v0,v1,v607,v3,v4,v5] .nil .nil) (.node [v0,v1,v608,v3,v4,v5] .nil .nil)) (.node [v0,v1,v609,v3,v4,v5] (.node [v0,v1,v610,v3,v4,v5] .nil .nil) (.node [v0,v1,v611,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v3,v4,v612,v5] (.node [v0,v1,v180,v31,v66,v5] (.node [v0,v1,v613,v3,v4,v5] (.node [v0,v1,v614,v3,v4,v5] .nil .nil) (.node [v0,v1,v615,v3,v4,v5] .nil .nil)) (.node [v0,v1,v3,v46,v31,v5] (.node [v0,v1,v616,v4,v5,v119] .nil .nil) (.node [v0,v1,v3,v46,v223,v5] .nil .nil))) (.node [v0,v1,v3,v31,v5,v164] (.node [v0,v1,v3,v4,v31,v32] (.node [v0,v1,v3,v4,v31,v5] .nil .nil) (.node [v0,v1,v3,v182,v31,v5] .nil .nil)) (.node [v0,v617,v2,v3,v4,v5] (.node [v0,v618,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := (.node [v0,v2,v619,v3,v4,v5] (.node [v0,v620,v2,v3,v4,v5] (.node [v0,v621,v2,v3,v4,v5] (.node [v0,v622,v2,v3,v4,v5] (.node [v0,v623,v2,v3,v4,v5] .nil .nil) (.node [v0,v624,v2,v3,v4,v5] .nil .nil)) (.node [v0,v625,v2,v3,v4,v5] (.node [v0,v626,v2,v3,v4,v5] .nil .nil) (.node [v0,v627,v2,v3,v4,v5] .nil .nil))) (.node [v0,v628,v2,v3,v4,v5] (.node [v0,v378,v76,v2,v3,v5] (.node [v0,v629,v2,v3,v4,v5] .nil .nil) (.node [v0,v630,v2,v3,v4,v5] .nil .nil)) (.node [v0,v76,v2,v3,v4,v5] (.node [v0,v631,v2,v3,v4,v5] .nil .nil) (.node [v0,v2,v14,v3,v4,v5] .nil .nil)))) (.node [v0,v2,v3,v632,v4,v5] (.node [v0,v2,v3,v460,v81,v5] (.node [v0,v2,v27,v81,v4,v5] (.node [v0,v2,v633,v3,v4,v5] .nil .nil) (.node [v0,v2,v27,v156,v4,v5] .nil .nil)) (.node [v0,v2,v3,v634,v4,v5] (.node [v0,v2,v3,v635,v4,v5] .nil .nil) (.node [v0,v2,v3,v81,v4,v5] .nil .nil))) (.node [v0,v2,v3,v4,v5,v75] (.node [v0,v2,v3,v4,v87,v75] (.node [v0,v2,v3,v4,v636,v5] .nil .nil) (.node [v0,v2,v3,v4,v87,v253] .nil .nil)) (.node [v0,v2,v3,v4,v5,v637] (.node [v0,v2,v3,v4,v5,v638] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v639,v2,v3,v4,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrl : BinaryTree (List W) := (.node [v171,v56,v1,v2,v4,v5] (.node [v640,v1,v2,v3,v4,v5] (.node [v641,v1,v2,v3,v4,v5] (.node [v0,v2,v81,v4,v5,v119] (.node [v0,v2,v3,v73,v5,v75] .nil .nil) (.node [v0,v2,v65,v4,v5,v118] .nil .nil)) (.node [v642,v1,v2,v3,v4,v5] (.node [v643,v1,v2,v3,v4,v5] .nil .nil) (.node [v644,v1,v2,v3,v4,v5] .nil .nil))) (.node [v645,v1,v2,v3,v4,v5] (.node [v646,v1,v2,v3,v4,v5] (.node [v647,v1,v2,v3,v4,v5] .nil .nil) (.node [v648,v1,v2,v3,v4,v5] .nil .nil)) (.node [v197,v1,v649,v3,v4,v5] (.node [v197,v16,v1,v3,v4,v5] .nil .nil) (.node [v213,v2,v3,v4,v55,v5] .nil .nil)))) (.node [v69,v1,v2,v3,v4,v5] (.node [v22,v1,v2,v3,v182,v5] (.node [v123,v22,v1,v2,v3,v5] (.node [v171,v1,v2,v84,v4,v5] .nil .nil) (.node [v22,v1,v2,v3,v4,v5] .nil .nil)) (.node [v93,v69,v1,v2,v3,v4] (.node [v22,v1,v2,v3,v5] .nil .nil) (.node [v69,v1,v2,v3,v4] .nil .nil))) (.node [v51,v1,v62,v4,v5,v119] (.node [v245,v2,v14,v3,v4,v5] (.node [v69,v1,v2,v3,v4,v86] .nil .nil) (.node [v51,v43,v2,v3,v4,v5] .nil .nil)) (.node [v51,v1,v2,v3,v4,v36] (.node [v51,v1,v2,v3,v46,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := (.node [v1,v2,v14,v3,v4,v5] (.node [v56,v1,v2,v263,v4,v5] (.node [v650,v1,v2,v3,v4,v5] (.node [v651,v1,v2,v3,v4,v5] (.node [v51,v1,v2,v84,v4,v5] .nil .nil) (.node [v652,v1,v2,v3,v4,v5] .nil .nil)) (.node [v653,v1,v2,v3,v4,v5] (.node [v654,v1,v2,v3,v4,v5] .nil .nil) (.node [v56,v1,v2,v3,v4,v5] .nil .nil))) (.node [v16,v1,v3,v4,v5] (.node [v16,v1,v2,v3,v4,v5] (.node [v56,v1,v2,v4,v5] .nil .nil) (.node [v16,v1,v111,v3,v4,v5] .nil .nil)) (.node [v655,v2,v3,v4,v5,v118] (.node [v241,v2,v3,v55,v88,v5] .nil .nil) .nil))) (.node [v1,v2,v3,v4,v656,v5] (.node [v1,v2,v430,v4,v55,v5] (.node [v1,v2,v657,v3,v4,v5] (.node [v1,v2,v658,v3,v4,v5] .nil .nil) (.node [v1,v2,v180,v3,v55,v5] .nil .nil)) (.node [v1,v2,v3,v85,v55,v5] (.node [v1,v2,v3,v659,v4,v5] .nil .nil) (.node [v1,v2,v3,v85,v182,v5] .nil .nil))) (.node [v1,v2,v3,v55,v5,v164] (.node [v1,v2,v3,v4,v55,v53] (.node [v1,v2,v3,v4,v55,v5] .nil .nil) (.node [v1,v2,v3,v55,v223,v5] .nil .nil)) (.node [v2,v14,v3,v4,v5,v118] (.node [v2,v14,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v51,v1,v2,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v2,v3,v4,v75,v164] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v4,v660,v5] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v661] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v0,v74,v2,v3,v73,v5] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v662,v0,v1,v2,v3,v4,v5] (.node [v663,v0,v1,v2,v3,v4,v5] (.node [v664,v0,v1,v2,v3,v4,v5] (.node [v665,v0,v1,v2,v3,v4,v5] (.node [v666,v0,v1,v2,v3,v4,v5] (.node [v667,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v668,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v669,v0,v1,v2,v3,v4,v5] (.node [v670,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v671,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v672,v0,v1,v2,v3,v4,v5] (.node [v673,v0,v1,v2,v3,v4,v5] (.node [v674,v0,v1,v2,v3,v4,v5] (.node [v675,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v676,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v677,v0,v1,v2,v3,v4,v5] (.node [v678,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v679,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v680,v0,v1,v2,v3,v4,v5] (.node [v681,v0,v1,v2,v3,v4,v5] (.node [v682,v0,v1,v2,v3,v4,v5] (.node [v683,v0,v1,v2,v3,v4,v5] (.node [v684,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v685,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v686,v0,v1,v2,v3,v4,v5] (.node [v687,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v688,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v92,v102,v0,v1,v2,v3,v4] (.node [v689,v0,v1,v2,v3,v4,v5] (.node [v690,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v92,v90,v0,v1,v2,v3,v4] .nil .nil)) (.node [v92,v273,v1,v2,v3,v4,v5] (.node [v92,v117,v0,v1,v2,v3,v4] .nil .nil) (.node [v92,v0,v93,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v90,v0,v245,v2,v3,v4,v5] (.node [v691,v0,v1,v2,v3,v4,v5] (.node [v92,v93,v1,v2,v3,v4] (.node [v92,v0,v1,v2,v3,v4,v86] (.node [v92,v0,v1,v2,v3,v4,v5] (.node [v92,v0,v1,v208,v2,v3,v4] .nil .nil) .nil) (.node [v92,v0,v1,v2,v3,v4,v164] .nil .nil)) (.node [v692,v0,v1,v2,v3,v4,v5] (.node [v92,v93,v1,v2,v3,v4,v5] .nil .nil) (.node [v693,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v90,v98,v0,v1,v2,v3,v4] (.node [v694,v0,v1,v2,v3,v4,v5] (.node [v695,v0,v1,v2,v3,v4,v5] (.node [v696,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v697,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v90,v98,v0,v2,v3,v4,v5] (.node [v90,v98,v0,v2,v3,v4] .nil .nil) (.node [v90,v273,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v102,v104,v0,v1,v2,v3,v4] (.node [v698,v0,v1,v2,v3,v4,v5] (.node [v90,v0,v1,v2,v3,v4,v253] (.node [v90,v0,v1,v2,v3,v4,v5] (.node [v90,v0,v252,v2,v3,v4,v5] .nil .nil) .nil) (.node [v90,v0,v2,v3,v4,v5,v118] .nil .nil)) (.node [v102,v112,v0,v1,v2,v3,v4] (.node [v699,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v102,v117,v0,v1,v2,v3,v4] .nil .nil))) (.node [v102,v0,v1,v208,v3,v4,v5] (.node [v102,v104,v0,v1,v3,v4,v5] (.node [v102,v104,v0,v1,v3,v4] .nil .nil) (.node [v102,v273,v0,v1,v2,v3,v4] .nil .nil)) (.node [v102,v0,v1,v2,v3,v4,v5] (.node [v102,v0,v1,v2,v192,v3,v4] .nil .nil) (.node [v102,v0,v1,v2,v3,v4,v67] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v92,v0,v252,v1,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v114,v117,v0,v1,v2,v3] (.node [v112,v206,v0,v1,v2,v4,v5] (.node [v700,v0,v1,v2,v3,v4,v5] (.node [v15,v0,v1,v2,v3,v4,v5] (.node [v15,v0,v1,v2,v3,v4] (.node [v15,v0,v1,v2,v111,v3,v4] .nil .nil) .nil) (.node [v701,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v112,v113,v0,v1,v2,v4] (.node [v112,v113,v0,v1,v2,v3,v4] .nil .nil) (.node [v112,v113,v0,v1,v2,v4,v5] .nil .nil))) (.node [v112,v0,v1,v2,v4,v5,v119] (.node [v112,v0,v1,v2,v3,v4,v5] (.node [v112,v0,v1,v2,v192,v4,v5] (.node [v112,v0,v1,v208,v2,v3,v4] .nil .nil) .nil) (.node [v112,v0,v1,v2,v3,v4,v194] .nil .nil)) (.node [v114,v120,v0,v1,v2,v3,v5] (.node [v702,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v114,v143,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v114,v0,v1,v2,v3,v4,v164] (.node [v114,v0,v241,v1,v2,v3,v5] (.node [v114,v141,v0,v1,v2,v3,v5] (.node [v114,v117,v0,v1,v2,v3,v5] (.node [v114,v117,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v114,v0,v123,v1,v2,v3,v5] .nil .nil)) (.node [v114,v0,v1,v2,v3,v165,v5] (.node [v114,v0,v1,v2,v180,v3,v5] .nil .nil) (.node [v114,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v703,v0,v1,v2,v3,v4,v5] (.node [v114,v0,v1,v2,v3,v223,v5] (.node [v114,v0,v1,v2,v3,v182,v5] .nil .nil) (.node [v704,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v705,v0,v1,v2,v3,v4,v5] (.node [v706,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v707,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v708,v0,v1,v2,v3,v4,v5] (.node [v709,v0,v1,v2,v3,v4,v5] (.node [v12,v0,v1,v2,v3,v4,v119] (.node [v12,v0,v1,v2,v3,v4] (.node [v13,v0,v1,v2,v3,v4,v118] (.node [v13,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v12,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v710,v0,v1,v2,v3,v4,v5] (.node [v711,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v712,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v713,v0,v1,v2,v3,v4,v5] (.node [v714,v0,v1,v2,v3,v4,v5] (.node [v715,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v716,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v717,v0,v1,v2,v3,v4,v5] (.node [v718,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v719,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v122,v0,v241,v1,v2,v3,v5] (.node [v122,v120,v0,v1,v2,v3,v5] (.node [v720,v0,v1,v2,v3,v4,v5] (.node [v721,v0,v1,v2,v3,v4,v5] (.node [v722,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v723,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v122,v181,v1,v2,v3,v4,v5] (.node [v122,v243,v1,v2,v3,v4,v5] .nil .nil) (.node [v122,v0,v123,v1,v2,v3,v5] .nil .nil))) (.node [v122,v123,v1,v2,v3,v5] (.node [v122,v0,v1,v2,v3,v182,v5] (.node [v122,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v122,v123,v1,v2,v3,v4,v5] .nil .nil)) (.node [v724,v0,v1,v2,v3,v4,v5] (.node [v122,v1,v2,v3,v4,v5,v118] .nil .nil) (.node [v725,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v13,v0,v1,v2,v3,v4] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v102,v0,v1,v2,v3,v4,v164] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v726,v0,v1,v2,v3,v4,v5] (.node [v120,v121,v0,v2,v3,v4,v5] (.node [v727,v0,v1,v2,v3,v4,v5] (.node [v728,v0,v1,v2,v3,v4,v5] (.node [v729,v0,v1,v2,v3,v4,v5] (.node [v730,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v731,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v120,v141,v0,v1,v2,v3,v5] (.node [v120,v143,v0,v1,v2,v3,v5] .nil .nil) (.node [v120,v121,v0,v1,v2,v3,v5] .nil .nil))) (.node [v120,v0,v1,v2,v3,v4,v5] (.node [v120,v0,v241,v2,v3,v4,v5] (.node [v120,v181,v0,v1,v2,v3,v5] (.node [v120,v121,v0,v2,v3,v5] .nil .nil) .nil) (.node [v120,v0,v1,v2,v180,v3,v5] .nil .nil)) (.node [v120,v0,v1,v2,v3,v223,v5] (.node [v120,v0,v1,v2,v3,v88,v5] .nil .nil) (.node [v120,v0,v1,v2,v3,v5,v164] .nil .nil)))) (.node [v140,v0,v1,v2,v180,v3,v5] (.node [v140,v141,v0,v1,v2,v3,v5] (.node [v140,v143,v0,v1,v2,v3,v5] (.node [v732,v0,v1,v2,v3,v4,v5] (.node [v733,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v140,v184,v0,v1,v3,v4,v5] .nil .nil)) (.node [v140,v141,v0,v1,v3,v5] (.node [v140,v141,v0,v1,v3,v4,v5] .nil .nil) (.node [v140,v0,v1,v222,v3,v4,v5] .nil .nil))) (.node [v734,v0,v1,v2,v3,v4,v5] (.node [v140,v0,v1,v2,v3,v223,v5] (.node [v140,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v140,v0,v1,v3,v4,v5,v119] .nil .nil)) (.node [v735,v0,v1,v2,v3,v4,v5] (.node [v736,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v143,v146,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v117,v273,v0,v1,v2,v3,v4] (.node [v143,v0,v1,v2,v3,v5,v164] (.node [v143,v0,v1,v2,v180,v4,v5] (.node [v143,v0,v241,v1,v2,v3,v5] (.node [v143,v0,v123,v1,v2,v3,v5] (.node [v143,v146,v0,v1,v2,v5] .nil .nil) .nil) (.node [v143,v0,v1,v222,v2,v3,v5] .nil .nil)) (.node [v143,v0,v1,v2,v3,v182,v5] (.node [v143,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v143,v0,v1,v2,v3,v66,v5] .nil .nil))) (.node [v18,v0,v1,v2,v3,v4,v5] (.node [v737,v0,v1,v2,v3,v4,v5] (.node [v738,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v18,v0,v1,v2,v3,v156,v5] .nil .nil)) (.node [v117,v113,v0,v1,v2,v3,v4] (.node [v18,v0,v1,v2,v3,v5] .nil .nil) (.node [v117,v98,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v739,v0,v1,v2,v3,v4,v5] (.node [v117,v0,v1,v2,v3,v4,v194] (.node [v117,v0,v1,v2,v3,v4,v5] (.node [v117,v0,v1,v2,v3,v165,v4] (.node [v117,v0,v1,v208,v2,v3,v4] .nil .nil) .nil) (.node [v117,v0,v1,v2,v3,v4,v253] .nil .nil)) (.node [v740,v0,v1,v2,v3,v4,v5] (.node [v117,v0,v1,v2,v3,v5,v164] .nil .nil) (.node [v741,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v17,v0,v1,v2,v3,v5,v118] (.node [v17,v0,v1,v2,v3,v4,v5] (.node [v742,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v17,v0,v1,v2,v3,v5] .nil .nil)) (.node [v10,v0,v1,v2,v3,v4,v5] (.node [v743,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v10,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v143,v146,v0,v1,v2,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v168,v0,v171,v1,v2,v4,v5] (.node [v744,v0,v1,v2,v3,v4,v5] (.node [v745,v0,v1,v2,v3,v4,v5] (.node [v746,v0,v1,v2,v3,v4,v5] (.node [v747,v0,v1,v2,v3,v4,v5] (.node [v748,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v749,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v750,v0,v1,v2,v3,v4,v5] (.node [v751,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v752,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v168,v167,v0,v1,v2,v4,v5] (.node [v753,v0,v1,v2,v3,v4,v5] (.node [v754,v0,v1,v2,v3,v4,v5] (.node [v755,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v756,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v168,v206,v0,v1,v2,v4,v5] (.node [v168,v146,v0,v1,v2,v4,v5] .nil .nil) (.node [v168,v256,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v168,v171,v1,v2,v4,v5] (.node [v168,v0,v1,v2,v3,v78,v5] (.node [v168,v0,v1,v2,v3,v79,v5] (.node [v168,v0,v1,v2,v180,v4,v5] (.node [v168,v0,v155,v1,v2,v4,v5] .nil .nil) .nil) (.node [v168,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v168,v0,v1,v2,v4,v5,v119] (.node [v168,v0,v1,v2,v263,v4,v5] .nil .nil) (.node [v168,v171,v1,v2,v3,v4,v5] .nil .nil))) (.node [v757,v0,v1,v2,v3,v4,v5] (.node [v172,v0,v1,v2,v3,v4,v5] (.node [v758,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v759,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v167,v176,v0,v1,v2,v4,v5] (.node [v760,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v167,v176,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v21,v0,v1,v2,v4,v182,v5] (.node [v761,v0,v1,v2,v3,v4,v5] (.node [v167,v0,v1,v2,v156,v4,v5] (.node [v167,v0,v155,v2,v3,v4,v5] (.node [v167,v0,v245,v2,v3,v4,v5] (.node [v167,v256,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v167,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v762,v0,v1,v2,v3,v4,v5] (.node [v167,v0,v2,v3,v4,v5,v118] .nil .nil) (.node [v763,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v146,v0,v1,v2,v3,v4,v5] (.node [v146,v256,v0,v1,v2,v4,v5] (.node [v764,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v146,v0,v1,v2,v180,v3,v5] .nil .nil)) (.node [v765,v0,v1,v2,v3,v4,v5] (.node [v146,v0,v1,v2,v4,v66,v5] .nil .nil) (.node [v21,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v113,v0,v1,v2,v4,v5,v194] (.node [v113,v0,v1,v2,v192,v3,v4] (.node [v766,v0,v1,v2,v3,v4,v5] (.node [v767,v0,v1,v2,v3,v4,v5] (.node [v21,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v113,v0,v1,v2,v24,v3,v5] .nil .nil)) (.node [v113,v0,v1,v2,v3,v4,v164] (.node [v113,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v113,v0,v1,v2,v3,v9,v5] .nil .nil))) (.node [v184,v206,v0,v1,v3,v4,v5] (.node [v147,v0,v1,v2,v3,v4,v5] (.node [v768,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v184,v206,v0,v1,v2,v4,v5] .nil .nil)) (.node [v184,v0,v1,v62,v3,v4,v5] (.node [v184,v206,v0,v1,v4,v5] .nil .nil) (.node [v184,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v167,v176,v0,v2,v4,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v10,v0,v1,v2,v3,v5,v119] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v769,v0,v1,v2,v3,v4,v5] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v770,v0,v1,v2,v3,v4,v5] (.node [v771,v0,v1,v2,v3,v4,v5] (.node [v20,v0,v1,v2,v4,v5] (.node [v772,v0,v1,v2,v3,v4,v5] (.node [v773,v0,v1,v2,v3,v4,v5] (.node [v184,v0,v1,v3,v4,v223,v5] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v774,v0,v1,v2,v3,v4,v5] (.node [v20,v0,v1,v2,v4,v5,v118] .nil .nil) (.node [v775,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v29,v0,v1,v2,v180,v3,v4] (.node [v30,v0,v1,v180,v3,v4,v5] (.node [v30,v0,v1,v2,v3,v4,v5] (.node [v776,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v30,v0,v1,v3,v4,v5] .nil .nil)) (.node [v29,v0,v1,v2,v3,v4,v5] (.node [v29,v0,v1,v2,v3,v4] .nil .nil) (.node [v777,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v778,v0,v1,v2,v3,v4,v5] (.node [v779,v0,v1,v2,v3,v4,v5] (.node [v780,v0,v1,v2,v3,v4,v5] (.node [v781,v0,v1,v2,v3,v4,v5] (.node [v782,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v783,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v784,v0,v1,v2,v3,v4,v5] (.node [v785,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v786,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v25,v0,v1,v2,v3,v4,v5] (.node [v25,v243,v1,v2,v3,v4,v5] (.node [v787,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v25,v0,v245,v2,v3,v4,v5] .nil .nil)) (.node [v25,v1,v2,v3,v4,v5,v118] (.node [v25,v0,v2,v3,v4,v5,v118] .nil .nil) (.node [v25,v2,v3,v4,v5,v118] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v196,v197,v1,v3,v4,v5] (.node [v196,v200,v0,v1,v3,v4,v5] (.node [v788,v0,v1,v2,v3,v4,v5] (.node [v789,v0,v1,v2,v3,v4,v5] (.node [v790,v0,v1,v2,v3,v4,v5] (.node [v791,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v792,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v793,v0,v1,v2,v3,v4,v5] (.node [v794,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v795,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v196,v0,v1,v2,v3,v4,v5] (.node [v196,v0,v213,v1,v3,v4,v5] (.node [v196,v0,v197,v1,v3,v4,v5] (.node [v196,v110,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v196,v0,v80,v2,v3,v4,v5] .nil .nil)) (.node [v196,v0,v76,v2,v3,v4,v5] (.node [v196,v0,v1,v111,v3,v4,v5] .nil .nil) (.node [v196,v197,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v200,v201,v0,v2,v3,v4,v5] (.node [v796,v0,v1,v2,v3,v4,v5] (.node [v203,v0,v1,v2,v3,v4,v5] (.node [v797,v0,v1,v2,v3,v4,v5] (.node [v798,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v799,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v800,v0,v1,v2,v3,v4,v5] (.node [v801,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v200,v201,v0,v1,v3,v4,v5] .nil .nil))) (.node [v200,v0,v1,v2,v3,v4,v5] (.node [v200,v110,v0,v1,v3,v4,v5] (.node [v200,v201,v0,v3,v4,v5] .nil .nil) (.node [v200,v0,v213,v2,v3,v4,v5] .nil .nil)) (.node [v802,v0,v1,v2,v3,v4,v5] (.node [v200,v0,v1,v296,v3,v4,v5] .nil .nil) (.node [v803,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v804,v0,v1,v2,v3,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v104,v0,v1,v208,v2,v3,v4] (.node [v141,v0,v1,v2,v3,v4,v38] (.node [v141,v0,v241,v1,v2,v3,v5] (.node [v805,v0,v1,v2,v3,v4,v5] (.node [v806,v0,v1,v2,v3,v4,v5] (.node [v807,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v141,v0,v123,v1,v2,v3,v5] .nil .nil)) (.node [v141,v0,v1,v2,v42,v3,v4] (.node [v141,v0,v1,v222,v2,v3,v5] .nil .nil) (.node [v141,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v35,v0,v1,v2,v3,v4,v5] (.node [v141,v0,v1,v3,v4,v223,v5] (.node [v141,v0,v1,v2,v3,v5,v164] (.node [v141,v0,v1,v2,v3,v182,v5] .nil .nil) .nil) (.node [v35,v0,v1,v208,v2,v3,v5] .nil .nil)) (.node [v808,v0,v1,v2,v3,v4,v5] (.node [v35,v0,v1,v2,v3,v5] .nil .nil) (.node [v809,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v206,v0,v1,v2,v156,v4,v5] (.node [v206,v176,v0,v1,v2,v4,v5] (.node [v810,v0,v1,v2,v3,v4,v5] (.node [v104,v0,v1,v3,v4,v5,v67] (.node [v104,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v811,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v206,v0,v1,v62,v2,v4,v5] (.node [v206,v256,v0,v1,v2,v4,v5] .nil .nil) (.node [v206,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v812,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v1,v3,v4,v5,v119] (.node [v206,v0,v1,v2,v4,v5,v194] .nil .nil) (.node [v813,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v34,v0,v1,v3,v4,v5] (.node [v34,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v34,v0,v1,v3,v4,v5,v118] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v201,v121,v0,v2,v3,v4,v5] (.node [v814,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v3,v4,v5] (.node [v815,v0,v1,v2,v3,v4,v5] (.node [v816,v0,v1,v2,v3,v4,v5] (.node [v103,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v33,v0,v1,v208,v2,v4,v5] .nil .nil)) (.node [v817,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v4,v5] .nil .nil) (.node [v818,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v819,v0,v1,v2,v3,v4,v5] (.node [v820,v0,v1,v2,v3,v4,v5] (.node [v821,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v822,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v823,v0,v1,v2,v3,v4,v5] (.node [v824,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v201,v176,v0,v2,v3,v4,v5] .nil .nil)))) (.node [v201,v0,v2,v3,v4,v5,v118] (.node [v201,v0,v1,v63,v2,v3,v5] (.node [v201,v0,v155,v2,v3,v4,v5] (.node [v201,v0,v245,v2,v3,v4,v5] (.node [v201,v0,v213,v1,v3,v4,v5] .nil .nil) .nil) (.node [v201,v0,v241,v2,v3,v4,v5] .nil .nil)) (.node [v201,v0,v1,v2,v3,v60,v5] (.node [v201,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v201,v0,v2,v296,v3,v4,v5] .nil .nil))) (.node [v825,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v1,v2,v3,v4,v5] (.node [v826,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v827,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v110,v0,v197,v1,v3,v4,v5] (.node [v110,v256,v1,v2,v3,v4,v5] .nil .nil) (.node [v110,v0,v213,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v828,v0,v1,v2,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v829,v0,v1,v2,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v176,v0,v213,v2,v3,v4,v5] (.node [v830,v0,v1,v2,v3,v4,v5] (.node [v110,v1,v2,v111,v3,v4,v5] (.node [v110,v0,v1,v111,v3,v4,v5] (.node [v110,v0,v1,v2,v3,v82,v5] (.node [v110,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v110,v171,v1,v2,v3,v4,v5] .nil .nil)) (.node [v831,v0,v1,v2,v3,v4,v5] (.node [v110,v1,v111,v3,v4,v5] .nil .nil) (.node [v832,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v833,v0,v1,v2,v3,v4,v5] (.node [v204,v0,v1,v2,v3,v4,v5] (.node [v236,v0,v1,v2,v3,v4,v5] (.node [v834,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v835,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v836,v0,v1,v2,v3,v4,v5] (.node [v837,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v838,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v121,v0,v213,v2,v3,v4,v5] (.node [v839,v0,v1,v2,v3,v4,v5] (.node [v176,v0,v1,v2,v4,v5,v119] (.node [v176,v0,v1,v2,v3,v4,v5] (.node [v176,v0,v155,v1,v2,v4,v5] .nil .nil) .nil) (.node [v176,v0,v2,v3,v156,v4,v5] .nil .nil)) (.node [v840,v0,v1,v2,v3,v4,v5] (.node [v841,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v842,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v843,v0,v1,v2,v3,v4,v5] (.node [v121,v0,v1,v2,v3,v4,v5] (.node [v121,v0,v241,v1,v2,v3,v5] .nil .nil) (.node [v121,v0,v2,v3,v4,v88,v5] .nil .nil)) (.node [v40,v0,v2,v3,v4,v223,v5] (.node [v40,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v40,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v45,v0,v1,v2,v3,v4,v5] (.node [v134,v0,v1,v2,v3,v4,v5] (.node [v98,v0,v1,v2,v3,v4,v164] (.node [v98,v0,v252,v1,v2,v3,v4] (.node [v98,v0,v50,v1,v2,v3,v5] (.node [v844,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v98,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v98,v0,v2,v3,v4,v5,v253] (.node [v98,v0,v1,v2,v3,v52,v5] .nil .nil) (.node [v845,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v243,v245,v1,v2,v3,v4,v5] (.node [v243,v0,v1,v2,v3,v4,v5] (.node [v243,v0,v245,v2,v3,v4,v5] .nil .nil) (.node [v243,v0,v2,v3,v4,v5,v118] .nil .nil)) (.node [v243,v1,v2,v3,v4,v182,v5] (.node [v243,v245,v2,v3,v4,v5] .nil .nil) (.node [v846,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v47,v241,v1,v2,v3,v4,v5] (.node [v847,v0,v1,v2,v3,v4,v5] (.node [v848,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v2,v3,v4,v5,v119] (.node [v45,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v849,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v850,v0,v1,v2,v3,v4,v5] (.node [v851,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v47,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v54,v0,v1,v2,v3,v4,v5] (.node [v54,v0,v241,v1,v2,v3,v4] (.node [v47,v1,v2,v3,v4,v5] .nil .nil) (.node [v54,v0,v1,v2,v3,v4] .nil .nil)) (.node [v852,v0,v1,v2,v3,v4,v5] (.node [v853,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v854,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v855,v0,v1,v2,v3,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v856,v0,v1,v2,v3,v4,v5] (.node [v256,v0,v1,v2,v263,v4,v5] (.node [v256,v0,v57,v2,v3,v4,v5] (.node [v857,v0,v1,v2,v3,v4,v5] (.node [v858,v0,v1,v2,v3,v4,v5] (.node [v859,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v256,v0,v171,v1,v2,v4,v5] .nil .nil)) (.node [v256,v0,v1,v2,v180,v4,v5] (.node [v256,v0,v155,v1,v2,v4,v5] .nil .nil) (.node [v256,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v256,v1,v2,v263,v4,v5] (.node [v256,v197,v1,v2,v3,v4,v5] (.node [v256,v0,v2,v3,v81,v4,v5] (.node [v256,v0,v1,v2,v4,v5,v119] .nil .nil) .nil) (.node [v256,v1,v2,v3,v263,v4,v5] .nil .nil)) (.node [v179,v0,v1,v2,v3,v4,v5] (.node [v860,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v861,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v181,v0,v1,v2,v3,v4,v5] (.node [v270,v0,v1,v2,v3,v4,v5] (.node [v261,v0,v1,v2,v3,v4,v5] (.node [v862,v0,v1,v2,v3,v4,v5] (.node [v863,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v268,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v181,v0,v123,v1,v2,v3,v5] (.node [v864,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v181,v0,v241,v1,v2,v3,v5] .nil .nil))) (.node [v865,v0,v1,v2,v3,v4,v5] (.node [v181,v1,v2,v3,v4,v182,v5] (.node [v181,v0,v1,v2,v3,v182,v5] .nil .nil) (.node [v181,v1,v2,v3,v182,v5] .nil .nil)) (.node [v866,v0,v1,v2,v3,v4,v5] (.node [v867,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v274,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v100,v0,v1,v2,v3,v4,v5] (.node [v273,v0,v1,v208,v2,v3,v4] (.node [v273,v0,v68,v1,v2,v3,v5] (.node [v868,v0,v1,v2,v3,v4,v5] (.node [v275,v0,v1,v2,v3,v4,v5] (.node [v869,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v870,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v273,v0,v74,v2,v3,v4,v5] (.node [v273,v0,v93,v1,v2,v3,v4] .nil .nil) (.node [v273,v0,v252,v1,v2,v3,v4] .nil .nil))) (.node [v273,v0,v1,v2,v3,v73,v5] (.node [v273,v0,v1,v2,v3,v4,v86] (.node [v273,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v273,v0,v1,v2,v3,v4,v164] .nil .nil)) (.node [v273,v1,v2,v3,v4,v5,v86] (.node [v273,v0,v2,v3,v4,v5,v75] .nil .nil) (.node [v273,v1,v2,v3,v4,v86] .nil .nil)))) (.node [v44,v0,v1,v2,v3,v4,v5] (.node [v871,v0,v1,v2,v3,v4,v5] (.node [v281,v0,v1,v2,v3,v4,v5] (.node [v872,v0,v1,v2,v3,v4,v5] (.node [v272,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v873,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v874,v0,v1,v2,v3,v4,v5] (.node [v280,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v283,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v875,v1,v2,v3,v4,v5] (.node [v44,v1,v2,v3,v4,v5,v119] (.node [v44,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v876,v1,v2,v3,v4,v5] (.node [v0,v877,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v878,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v879,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v880,v0,v1,v2,v3,v4,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v110,v0,v1,v77,v2,v3,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v184,v0,v1,v2,v4,v5,v119] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v0,v61,v1,v2,v3,v4,v5] (.node [v0,v276,v1,v2,v3,v4,v5] (.node [v0,v71,v123,v1,v2,v3,v4] (.node [v0,v95,v1,v2,v3,v4,v5] (.node [v0,v881,v1,v2,v3,v4,v5] (.node [v0,v882,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v883,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v71,v1,v2,v3,v4,v5] (.node [v0,v71,v1,v2,v3,v4] .nil .nil) (.node [v0,v884,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v885,v1,v2,v3,v4,v5] (.node [v0,v170,v1,v2,v3,v4,v5] (.node [v0,v886,v1,v2,v3,v4,v5] (.node [v0,v131,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v887,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v169,v1,v2,v3,v4,v5] (.node [v0,v888,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v61,v213,v1,v2,v4,v5] .nil .nil)))) (.node [v0,v889,v1,v2,v3,v4,v5] (.node [v0,v890,v1,v2,v3,v4,v5] (.node [v0,v70,v1,v2,v3,v4,v5] (.node [v0,v70,v197,v1,v2,v4,v5] (.node [v0,v61,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v70,v1,v2,v4,v5] .nil .nil)) (.node [v0,v891,v1,v2,v3,v4,v5] (.node [v0,v892,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v893,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v894,v1,v2,v3,v4,v5] (.node [v0,v260,v1,v2,v3,v4,v5] (.node [v0,v895,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v199,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v896,v1,v2,v3,v4,v5] (.node [v0,v897,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v898,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v0,v899,v1,v2,v3,v4,v5] (.node [v0,v213,v241,v2,v3,v4,v5] (.node [v0,v900,v1,v2,v3,v4,v5] (.node [v0,v901,v1,v2,v3,v4,v5] (.node [v0,v197,v1,v2,v84,v4,v5] (.node [v0,v197,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v902,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v213,v245,v2,v3,v4,v5] (.node [v0,v903,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v213,v155,v2,v3,v4,v5] .nil .nil))) (.node [v0,v213,v2,v3,v4,v5,v118] (.node [v0,v213,v1,v296,v3,v4,v5] (.node [v0,v213,v1,v2,v65,v4,v5] (.node [v0,v213,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v213,v2,v296,v3,v4,v5] .nil .nil)) (.node [v0,v238,v1,v2,v3,v4,v5] (.node [v0,v213,v296,v3,v4,v5] .nil .nil) (.node [v0,v904,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v171,v1,v2,v3,v4,v5] (.node [v0,v207,v1,v2,v3,v4,v5] (.node [v0,v905,v1,v2,v3,v4,v5] (.node [v0,v906,v1,v2,v3,v4,v5] (.node [v0,v907,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v212,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v908,v1,v2,v3,v4,v5] (.node [v0,v909,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v910,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v911,v1,v2,v3,v4,v5] (.node [v0,v912,v1,v2,v3,v4,v5] (.node [v0,v913,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v914,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v123,v1,v2,v3,v4,v5] (.node [v0,v123,v1,v2,v180,v3,v5] .nil .nil) (.node [v0,v123,v1,v2,v3,v4,v64] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v0,v915,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v916,v1,v2,v3,v4,v5] (.node [v0,v245,v1,v2,v3,v4,v5] (.node [v0,v917,v1,v2,v3,v4,v5] (.node [v0,v68,v1,v2,v3,v5] (.node [v0,v68,v1,v2,v3,v4,v5] (.node [v0,v123,v1,v2,v3,v5,v164] .nil .nil) .nil) (.node [v0,v918,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v919,v1,v2,v3,v4,v5] (.node [v0,v93,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v920,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v921,v1,v2,v3,v4,v5] (.node [v0,v922,v1,v2,v3,v4,v5] (.node [v0,v245,v2,v3,v4,v5,v253] (.node [v0,v245,v2,v3,v156,v4,v5] .nil .nil) .nil) (.node [v0,v51,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v96,v1,v2,v3,v4,v5] (.node [v0,v923,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v924,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v925,v1,v2,v3,v4,v5] (.node [v0,v57,v1,v2,v3,v4,v5] (.node [v0,v926,v1,v2,v3,v4,v5] (.node [v0,v74,v2,v3,v4,v5] (.node [v0,v74,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v927,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v80,v1,v2,v3,v4,v5] (.node [v0,v57,v2,v3,v4,v5] .nil .nil) (.node [v0,v80,v2,v3,v4,v5] .nil .nil))) (.node [v0,v928,v1,v2,v3,v4,v5] (.node [v0,v929,v1,v2,v3,v4,v5] (.node [v0,v930,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v931,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v155,v1,v2,v156,v4,v5] (.node [v0,v155,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v155,v2,v3,v156,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v241,v2,v3,v4,v88,v5] (.node [v0,v932,v1,v2,v3,v4,v5] (.node [v0,v933,v1,v2,v3,v4,v5] (.node [v0,v934,v1,v2,v3,v4,v5] (.node [v0,v935,v1,v2,v3,v4,v5] (.node [v0,v936,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v937,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v938,v1,v2,v3,v4,v5] (.node [v0,v939,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v940,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v241,v1,v2,v3,v4,v53] (.node [v0,v241,v1,v2,v180,v3,v5] (.node [v0,v941,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v241,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v241,v1,v2,v3,v223,v5] (.node [v0,v241,v1,v2,v3,v88,v5] .nil .nil) (.node [v0,v241,v1,v2,v3,v5,v164] .nil .nil)))) (.node [v0,v244,v1,v2,v3,v4,v5] (.node [v0,v50,v1,v2,v3,v5] (.node [v0,v242,v1,v2,v3,v4,v5] (.node [v0,v132,v1,v2,v3,v4,v5] (.node [v0,v241,v2,v3,v88,v5] .nil .nil) .nil) (.node [v0,v50,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v942,v1,v2,v3,v4,v5] (.node [v0,v943,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v655,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v944,v1,v2,v3,v4,v5] (.node [v0,v39,v2,v3,v4,v223,v5] (.node [v0,v39,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v39,v2,v3,v4,v5] .nil .nil)) (.node [v0,v252,v1,v2,v3,v4,v253] (.node [v0,v252,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v252,v2,v3,v4,v5,v253] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v155,v2,v156,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v0,v123,v1,v2,v3,v223,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v1,v945,v2,v3,v4,v5] (.node [v0,v356,v1,v2,v3,v4,v5] (.node [v0,v946,v1,v2,v3,v4,v5] (.node [v0,v947,v1,v2,v3,v4,v5] (.node [v0,v948,v1,v2,v3,v4,v5] (.node [v0,v949,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v950,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v951,v1,v2,v3,v4,v5] (.node [v0,v952,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v953,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v954,v2,v3,v4,v5] (.node [v0,v43,v2,v3,v4,v5,v119] (.node [v0,v43,v2,v3,v4,v5] (.node [v0,v43,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v955,v2,v3,v4,v5] (.node [v0,v1,v956,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v957,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v958,v2,v3,v4,v5] (.node [v0,v1,v135,v2,v3,v4,v5] (.node [v0,v1,v99,v2,v3,v4,v5] (.node [v0,v1,v959,v2,v3,v4,v5] (.node [v0,v1,v340,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v960,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v961,v2,v3,v4,v5] (.node [v0,v1,v962,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v133,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v178,v2,v3,v4,v5] (.node [v0,v1,v963,v2,v3,v4,v5] (.node [v0,v1,v964,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v965,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v966,v2,v3,v4,v5] (.node [v0,v1,v967,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v968,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v1,v969,v2,v3,v4,v5] (.node [v0,v1,v970,v2,v3,v4,v5] (.node [v0,v1,v341,v2,v3,v4,v5] (.node [v0,v1,v63,v2,v3,v4,v5] (.node [v0,v1,v971,v2,v3,v4,v5] (.node [v0,v1,v77,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v63,v2,v3,v5] .nil .nil)) (.node [v0,v1,v972,v2,v3,v4,v5] (.node [v0,v1,v973,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v76,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v62,v2,v4,v5,v119] (.node [v0,v1,v974,v2,v3,v4,v5] (.node [v0,v1,v975,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v62,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v62,v4,v5,v119] (.node [v0,v1,v62,v3,v4,v5,v119] .nil .nil) (.node [v0,v1,v976,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v222,v2,v180,v3,v5] (.node [v0,v1,v977,v2,v3,v4,v5] (.node [v0,v1,v978,v2,v3,v4,v5] (.node [v0,v1,v979,v2,v3,v4,v5] (.node [v0,v1,v980,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v388,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v387,v2,v3,v4,v5] (.node [v0,v1,v981,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v982,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v222,v3,v223,v5] (.node [v0,v1,v222,v2,v3,v223,v5] (.node [v0,v1,v222,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v222,v3,v4,v223,v5] .nil .nil)) (.node [v0,v1,v983,v2,v3,v4,v5] (.node [v0,v1,v984,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v985,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v1,v77,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v986,v2,v3,v4,v5] (.node [v0,v1,v208,v2,v3,v4,v164] (.node [v0,v1,v987,v2,v3,v4,v5] (.node [v0,v1,v988,v2,v3,v4,v5] (.node [v0,v1,v389,v2,v3,v4,v5] (.node [v0,v1,v390,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v989,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v208,v2,v3,v4,v5] (.node [v0,v1,v208,v2,v192,v3,v4] .nil .nil) (.node [v0,v1,v208,v2,v3,v4,v67] .nil .nil))) (.node [v0,v1,v115,v2,v3,v4,v5] (.node [v0,v1,v208,v3,v4,v5,v67] (.node [v0,v1,v208,v2,v4,v5,v41] (.node [v0,v1,v208,v2,v3,v7,v5] .nil .nil) .nil) (.node [v0,v1,v208,v3,v4,v67] .nil .nil)) (.node [v0,v1,v214,v2,v3,v4,v5] (.node [v0,v1,v324,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v990,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v991,v3,v4,v5] (.node [v0,v1,v26,v2,v3,v4,v5] (.node [v0,v1,v397,v2,v3,v4,v5] (.node [v0,v1,v992,v2,v3,v4,v5] (.node [v0,v1,v993,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v396,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v26,v3,v4,v5,v118] (.node [v0,v1,v26,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v106,v3,v4,v5] (.node [v0,v1,v2,v994,v3,v4,v5] (.node [v0,v1,v2,v995,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v996,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v997,v3,v4,v5] (.node [v0,v1,v2,v998,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v105,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v999,v3,v4,v5] (.node [v0,v1,v2,v1000,v3,v4,v5] (.node [v0,v1,v2,v145,v3,v4,v5] (.node [v0,v1,v2,v1001,v3,v4,v5] (.node [v0,v1,v2,v42,v3,v4,v5] (.node [v0,v1,v2,v42,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v386,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1002,v3,v4,v5] (.node [v0,v1,v2,v1003,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v226,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1004,v3,v4,v5] (.node [v0,v1,v2,v1005,v3,v4,v5] (.node [v0,v1,v2,v1006,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v227,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1007,v3,v4,v5] (.node [v0,v1,v2,v1008,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1009,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1010,v3,v4,v5] (.node [v0,v1,v2,v1011,v3,v4,v5] (.node [v0,v1,v2,v1012,v3,v4,v5] (.node [v0,v1,v2,v308,v3,v4,v5] (.node [v0,v1,v2,v649,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1013,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1014,v3,v4,v5] (.node [v0,v1,v2,v1015,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1016,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v83,v3,v4] (.node [v0,v1,v2,v1017,v3,v4,v5] (.node [v0,v1,v2,v1018,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v83,v111,v3,v4] .nil .nil)) (.node [v0,v1,v2,v278,v3,v4,v5] (.node [v0,v1,v2,v83,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v392,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v2,v1019,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v1020,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v252,v2,v3,v4,v253] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v180,v3,v66,v5] (.node [v0,v1,v2,v1021,v3,v4,v5] (.node [v0,v1,v2,v1022,v3,v4,v5] (.node [v0,v1,v2,v1023,v3,v4,v5] (.node [v0,v1,v2,v111,v3,v4,v5] (.node [v0,v1,v2,v232,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1024,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v310,v3,v4,v5] (.node [v0,v1,v2,v1025,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1026,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1027,v3,v4,v5] (.node [v0,v1,v2,v311,v3,v4,v5] (.node [v0,v1,v2,v309,v3,v4,v5] (.node [v0,v1,v2,v1028,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v296,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v180,v3,v4,v32] (.node [v0,v1,v2,v180,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v180,v3,v182,v5] .nil .nil)))) (.node [v0,v1,v2,v1029,v3,v4,v5] (.node [v0,v1,v2,v183,v3,v4,v5] (.node [v0,v1,v2,v180,v66,v5] (.node [v0,v1,v2,v180,v4,v66,v5] (.node [v0,v1,v2,v180,v3,v5,v164] .nil .nil) .nil) (.node [v0,v1,v2,v144,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v24,v3,v5] (.node [v0,v1,v2,v24,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v185,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1030,v3,v4,v5] (.node [v0,v1,v2,v72,v4,v182,v5] (.node [v0,v1,v2,v72,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v72,v4,v5] .nil .nil)) (.node [v0,v1,v2,v616,v3,v4,v5] (.node [v0,v1,v2,v1031,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v192,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1032,v4,v5] (.node [v0,v1,v2,v1033,v3,v4,v5] (.node [v0,v1,v2,v1034,v3,v4,v5] (.node [v0,v1,v2,v1035,v3,v4,v5] (.node [v0,v1,v2,v192,v4,v194] (.node [v0,v1,v2,v192,v4,v5,v194] .nil .nil) .nil) (.node [v0,v1,v2,v1036,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1037,v3,v4,v5] (.node [v0,v1,v2,v1038,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1039,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v27,v4,v5] (.node [v0,v1,v2,v427,v3,v4,v5] (.node [v0,v1,v2,v1040,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v27,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v27,v4,v5,v118] .nil .nil) (.node [v0,v1,v2,v3,v1041,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v1042,v4,v5] (.node [v0,v1,v2,v3,v1043,v4,v5] (.node [v0,v1,v2,v3,v1044,v4,v5] (.node [v0,v1,v2,v3,v1045,v4,v5] (.node [v0,v1,v2,v3,v1046,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v421,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1047,v4,v5] (.node [v0,v1,v2,v3,v116,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v149,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1048,v4,v5] (.node [v0,v1,v2,v3,v148,v4,v5] (.node [v0,v1,v2,v3,v1049,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1050,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v239,v4,v5] (.node [v0,v1,v2,v3,v1051,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1052,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v192,v3,v4,v194] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v89,v156,v5] (.node [v0,v1,v2,v3,v1053,v4,v5] (.node [v0,v1,v2,v3,v1054,v4,v5] (.node [v0,v1,v2,v3,v420,v4,v5] (.node [v0,v1,v2,v3,v79,v5] (.node [v0,v1,v2,v3,v79,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1055,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1056,v4,v5] (.node [v0,v1,v2,v3,v84,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1057,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1058,v4,v5] (.node [v0,v1,v2,v3,v1059,v4,v5] (.node [v0,v1,v2,v3,v1060,v4,v5] (.node [v0,v1,v2,v3,v264,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1061,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v265,v4,v5] (.node [v0,v1,v2,v3,v262,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v263,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v65,v4,v5] (.node [v0,v1,v2,v3,v1062,v4,v5] (.node [v0,v1,v2,v3,v339,v4,v5] (.node [v0,v1,v2,v3,v89,v5] (.node [v0,v1,v2,v3,v89,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v422,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1063,v4,v5] (.node [v0,v1,v2,v3,v1064,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v81,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v165,v5,v164] (.node [v0,v1,v2,v3,v165,v4,v5] (.node [v0,v1,v2,v3,v156,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v165,v4,v164] .nil .nil)) (.node [v0,v1,v2,v3,v1065,v4,v5] (.node [v0,v1,v2,v3,v165,v164] .nil .nil) (.node [v0,v1,v2,v3,v468,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v78,v5] (.node [v0,v1,v2,v3,v46,v4,v5] (.node [v0,v1,v2,v3,v473,v4,v5] (.node [v0,v1,v2,v3,v463,v4,v5] (.node [v0,v1,v2,v3,v469,v4,v5] (.node [v0,v1,v2,v3,v1066,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1067,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v85,v5] (.node [v0,v1,v2,v3,v85,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v85,v5,v118] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1068,v5] (.node [v0,v1,v2,v3,v46,v5,v119] (.node [v0,v1,v2,v3,v46,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1069,v5] (.node [v0,v1,v2,v3,v4,v1070,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1071,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1072,v5] (.node [v0,v1,v2,v3,v4,v1073,v5] (.node [v0,v1,v2,v3,v4,v9,v5] (.node [v0,v1,v2,v3,v4,v548,v5] (.node [v0,v1,v2,v3,v4,v1074,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1075,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1076,v5] (.node [v0,v1,v2,v3,v4,v1077,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1078,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1079,v5] (.node [v0,v1,v2,v3,v4,v60,v5] (.node [v0,v1,v2,v3,v4,v1080,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v82,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v52,v5] (.node [v0,v1,v2,v3,v4,v560,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1081,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1082,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v1083,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1084,v5] (.node [v0,v1,v2,v3,v4,v1085,v5] (.node [v0,v1,v2,v3,v4,v182,v5] (.node [v0,v1,v2,v3,v4,v73,v5] (.node [v0,v1,v2,v3,v4,v1086,v5] (.node [v0,v1,v2,v3,v4,v567,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v55,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1087,v5] (.node [v0,v1,v2,v3,v4,v1088,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1089,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1090,v5] (.node [v0,v1,v2,v3,v4,v1091,v5] (.node [v0,v1,v2,v3,v4,v342,v5] (.node [v0,v1,v2,v3,v4,v1092,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1093,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v358,v5] (.node [v0,v1,v2,v3,v4,v1094,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v88,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1095,v5] (.node [v0,v1,v2,v3,v4,v223,v5] (.node [v0,v1,v2,v3,v4,v7,v5] (.node [v0,v1,v2,v3,v4,v1096,v5] (.node [v0,v1,v2,v3,v4,v575,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v31,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1097,v5] (.node [v0,v1,v2,v3,v4,v1098,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1099,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1100,v5] (.node [v0,v1,v2,v3,v4,v66,v5] (.node [v0,v1,v2,v3,v4,v423,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1101,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v87,v5] (.node [v0,v1,v2,v3,v4,v87] .nil .nil) (.node [v0,v1,v2,v3,v4,v87,v118] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1102] (.node [v0,v1,v2,v3,v4,v5,v1103] (.node [v0,v1,v2,v3,v4,v5,v1104] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v36,v119] (.node [v0,v1,v2,v3,v4,v36,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1105] (.node [v0,v1,v2,v3,v4,v5,v1106] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1107] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1108] (.node [v0,v1,v2,v3,v4,v5,v1109] (.node [v0,v1,v2,v3,v4,v5,v1110] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1111] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1112] (.node [v0,v1,v2,v3,v4,v5,v1113] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v38] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v86] (.node [v0,v1,v2,v3,v4,v5,v1114] (.node [v0,v1,v2,v3,v4,v5,v1115] (.node [v0,v1,v2,v3,v4,v5,v1116] (.node [v0,v1,v2,v3,v4,v5,v1117] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1118] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1119] (.node [v0,v1,v2,v3,v4,v5,v1120] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v277] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v64] (.node [v0,v1,v2,v3,v4,v5,v1121] (.node [v0,v1,v2,v3,v4,v5,v1122] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1123] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1124] (.node [v0,v1,v2,v3,v4,v5,v1125] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v53] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v36] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1126] (.node [v0,v1,v2,v3,v4,v5,v41] (.node [v0,v1,v2,v3,v4,v5,v67] (.node [v0,v1,v2,v3,v4,v5,v1127] (.node [v0,v1,v2,v3,v4,v5,v1128] (.node [v0,v1,v2,v3,v4,v5,v253] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v391] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1129] (.node [v0,v1,v2,v3,v4,v5,v1130] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v32] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1131] (.node [v0,v1,v2,v3,v4,v5,v164] (.node [v0,v1,v2,v3,v4,v5,v1132] (.node [v0,v1,v2,v3,v4,v5,v194] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1133] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v119] (.node [v0,v1,v2,v3,v4,v5,v118] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1134] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1135] (.node [v0,v1,v2,v3,v4,v5,v1136] (.node [v0,v1,v2,v3,v4,v5,v1137] (.node [v0,v1,v2,v3,v4,v5,v1138] (.node [v0,v1,v2,v3,v4,v5,v1139] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1140] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1141] (.node [v0,v1,v2,v3,v4,v5,v1142] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1143] .nil .nil))) (.node [v0,v1,v2,v3,v4,v53] (.node [v0,v1,v2,v3,v4,v38] (.node [v0,v1,v2,v3,v4,v5,v1144] .nil .nil) (.node [v0,v1,v2,v3,v4,v64] .nil .nil)) (.node [v0,v1,v2,v3,v4,v32] (.node [v0,v1,v2,v3,v4,v253,v164] .nil .nil) (.node [v0,v1,v2,v3,v4,v194,v164] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v3,v4,v223,v5,v119] (.node [v0,v1,v2,v3,v223,v5,v164] (.node [v0,v1,v2,v3,v73,v5] (.node [v0,v1,v2,v3,v82,v5] (.node [v0,v1,v2,v3,v60,v5] (.node [v0,v1,v2,v3,v9,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v52,v5] .nil .nil)) (.node [v0,v1,v2,v3,v182,v5,v164] (.node [v0,v1,v2,v3,v182,v223,v5] .nil .nil) (.node [v0,v1,v2,v3,v7,v5] .nil .nil))) (.node [v0,v1,v2,v4,v5,v41] (.node [v0,v1,v2,v65,v4,v5] (.node [v0,v1,v2,v84,v4,v5] .nil .nil) (.node [v0,v1,v2,v156,v4,v5,v119] .nil .nil)) (.node [v0,v1,v180,v3,v4,v31,v5] (.node [v0,v1,v2,v4,v5,v194,v119] .nil .nil) (.node [v0,v1,v3,v4,v31,v5] .nil .nil)))) (.node [v123,v1,v2,v3,v4,v182,v5] (.node [v0,v2,v3,v4,v5,v253,v118] (.node [v0,v2,v3,v156,v4,v5,v118] (.node [v0,v2,v3,v81,v4,v5] (.node [v0,v76,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v2,v3,v4,v5,v75] .nil .nil)) (.node [v197,v1,v2,v111,v3,v4,v5] (.node [v197,v171,v1,v2,v3,v4,v5] .nil .nil) (.node [v171,v1,v2,v3,v263,v4,v5] .nil .nil))) (.node [v51,v1,v2,v3,v4,v5,v119] (.node [v245,v1,v2,v3,v4,v5,v118] (.node [v93,v1,v2,v3,v4,v5,v86] .nil .nil) (.node [v51,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1,v2,v3,v4,v55,v5] (.node [v241,v1,v2,v3,v4,v55,v5] .nil .nil) (.node [v1,v2,v3,v4,v182,v5,v118] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v78,v5] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v75] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v424,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v2,v233,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v0,v94,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v25,v0,v1,v2,v3,v4,v5] (.node [v140,v0,v1,v2,v3,v4,v5] (.node [v112,v0,v1,v2,v3,v4,v5] (.node [v90,v0,v1,v2,v3,v4,v5] (.node [v92,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v102,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v122,v0,v1,v2,v3,v4,v5] (.node [v114,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v120,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v167,v0,v1,v2,v3,v4,v5] (.node [v117,v0,v1,v2,v3,v4,v5] (.node [v143,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v168,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v113,v0,v1,v2,v3,v4,v5] (.node [v146,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v184,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v176,v0,v1,v2,v3,v4,v5] (.node [v104,v0,v1,v2,v3,v4,v5] (.node [v200,v0,v1,v2,v3,v4,v5] (.node [v196,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v141,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v201,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v110,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v256,v0,v1,v2,v3,v4,v5] (.node [v98,v0,v1,v2,v3,v4,v5] (.node [v121,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v243,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v273,v0,v1,v2,v3,v4,v5] (.node [v181,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v192,v3,v4,v5] (.node [v0,v252,v1,v2,v3,v4,v5] (.node [v0,v93,v1,v2,v3,v4,v5] (.node [v0,v171,v1,v2,v3,v4,v5] (.node [v0,v213,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v123,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v155,v1,v2,v3,v4,v5] (.node [v0,v245,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v241,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v111,v3,v4,v5] (.node [v0,v1,v222,v2,v3,v4,v5] (.node [v0,v1,v62,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v208,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v180,v3,v4,v5] (.node [v0,v1,v2,v296,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v86] (.node [v0,v1,v2,v3,v4,v182,v5] (.node [v0,v1,v2,v3,v156,v4,v5] (.node [v0,v1,v2,v3,v263,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v165,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v223,v5] (.node [v0,v1,v2,v3,v4,v88,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v66,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v164] (.node [v0,v1,v2,v3,v4,v5,v67] (.node [v0,v1,v2,v3,v4,v5,v253] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v194] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v119] (.node [v0,v1,v2,v3,v4,v5,v118] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v197,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.or, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [6, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4007717600 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123296

open PEqualNP.Outside.L_meta_123296 in
theorem PEqualNP.Outside.L_meta_123296 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717600 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717600 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4007717600 * 2 ^ 32 + 4005601408) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

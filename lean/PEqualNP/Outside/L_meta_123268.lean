import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123268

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

def v0 : W := 0x63c67f1ce3fe3f23446d18a35a36
def v1 : W := 0xbc798fe33c63ff38710bc23861ad
def v2 : W := 0xc07ff1ffc07fc7c02ad0b7c03743
def v3 : W := 0xff81fe03ff83f8d681f601d682d8
def v4 : W := 0xfffe0003fffc00edfe00036dec00
def v5 : W := 0xfffffffc000000ffdfbf6c000000
def v6 : W := 0x1fffc0003ff12016fd89213bf
def v7 : W := 0xdfbff0ffdf9dc01b3566da9b3b9b
def v8 : W := 0x3c07fc700204093c03743
def v9 : W := 0xa3b98ee32381f8e36ebdaf636d75
def v10 : W := 0x43f871e0c3e007eef0fdc3eee375
def v11 : W := 0x3ffe0ffc3ffc3f16ab26b616b59b
def v12 : W := 0x3f81f1fc3f83c72dd4d0b4addb43
def v13 : W := 0x7ffe00007ff83b7ff602bb6ed8
def v14 : W := 0x43878fe0c39fffd58f0bc1558dad
def v15 : W := 0x9c387f1f1c023fceba6d1bceb636
def v16 : W := 0xfffff1fffffc00edfe90276dec00
def v17 : W := 0xffffffffff83f8d68bf625d682d8
def v18 : W := 0x7c067e1cfc1c38f85bdb75f856ee
def v19 : W := 0x9c47811f1c7dc7f5c59b1975d8ee
def v20 : W := 0x3ffffc700204093edff43
def v21 : W := 0x3e3ffff00204093e37f77
def v22 : W := 0x3df9dc0002040929b3b9b
def v23 : W := 0x3fc7fff00204093f877ef
def v24 : W := 0x1f0fc0001c0120166d892139b
def v25 : W := 0x3ffffff00204093d6b7db
def v26 : W := 0x3ffffff00204092bb7bbf
def v27 : W := 0x1ff1c0003ff1201ff189212fe
def v28 : W := 0xc07ff1fc000000c00a9024000000
def v29 : W := 0x7e01ffff83f8295e496dd682d8
def v30 : W := 0xff800003fffc00c4a000036dec00
def v31 : W := 0x7e01e0007c07297e09c2296d25
def v32 : W := 0x1fffffffc001221bf6f6dec00
def v33 : W := 0x1fffc0003ff1201f6b49213db
def v34 : W := 0x7e01fc007c07297409da297927
def v35 : W := 0x7ff1fc007fc7002ad0b6803743
def v36 : W := 0xfffe01fffffc00edfe096f6dec00
def v37 : W := 0x7ffffc0000003b5fbf6c000000
def v38 : W := 0x20400f0020623f20400900204024
def v39 : W := 0xc07ff1ffc07fc700204092803303
def v40 : W := 0xfffe0003fffc0029740002296800
def v41 : W := 0xfffff1ffffffc7c4aad0b7c4b743
def v42 : W := 0xffffffffff8000ffdfbf6d448000
def v43 : W := 0xff81fe03ff83f812016600920298
def v44 : W := 0x3f800e003f80383b552f483b48bc
def v45 : W := 0x3f800003fffc002df400036dec00
def v46 : W := 0x3f800e03c07fc73ff56fdbc03743
def v47 : W := 0x3f800e03ff83f816816601d682d8
def v48 : W := 0x3ffe0fffff83f8168b6625d682d8
def v49 : W := 0x63c67f1ce3fe3f02006410821212
def v50 : W := 0xfffff1fc000000edde9024000000
def v51 : W := 0xc07ffffc000000d20bbf6c000000
def v52 : W := 0x3f81f1fffffc002df490276dec00
def v53 : W := 0xfffffffc3f8000ffdfbf6c2dc800
def v54 : W := 0x4386701cc39c00c68af435c69652
def v55 : W := 0xfffffffc000000d68bb624000000
def v56 : W := 0xc07ff1fc000000e95e996c000000
def v57 : W := 0xbc798fe33c63ff10210282102189
def v58 : W := 0xfffe0003fffc00c4aa000344a400
def v59 : W := 0xfffffffc3f8038ffdfbf6c168098
def v60 : W := 0x9c3980e31c01c0d4ab92a754a5c9
def v61 : W := 0xbc79fffc0000003a51bf6c000000
def v62 : W := 0x4386701f3c63ffc7aeb4ae3861ad
def v63 : W := 0xff818e03ff83f8d4810201548088
def v64 : W := 0x43fe71fc000000efdebd6c000000
def v65 : W := 0xfffffffcc39c00ffdfbf6d458c00
def v66 : W := 0xff860003ff9c00c58e0001458c00
def v67 : W := 0x7f860000ff9c00edde00016dcc00
def v68 : W := 0xc001f003c003c0c000d001c00240
def v69 : W := 0xfffe01e3fffc07edfe09c36ded25
def v70 : W := 0xffffffff3c03f8ffdfbf6c100088
def v71 : W := 0x63c78fe0e3fffff5cf0bc175cdad
def v72 : W := 0xbf818e033f83f816812600168098
def v73 : W := 0xc3fff1fc000000c78eb42c000000
def v74 : W := 0xffffffff3f83f8d68bb624168098
def v75 : W := 0xff81fe003ffc3fd6a1b69216b59b
def v76 : W := 0x7c067e1f3c63fff87b9be63861ad
def v77 : W := 0xffff81e3ffffc7edfe00836ded01
def v78 : W := 0xfffffffc3c0038ffdfbf6c3840ac
def v79 : W := 0xff87fe1fff9ff8d68bf635d696da
def v80 : W := 0xc07ff1ff0001c0c00a9025400040
def v81 : W := 0xffffffffffffffd6abf6b7d6b7db
def v82 : W := 0xc07ff1fcc07c00c00a9024000000
def v83 : W := 0xfffff1ffffffc7edfed0b7edff43
def v84 : W := 0xbc798fe0fc1c3838514b51f856ee
def v85 : W := 0xc07ff1ff0003c0c00a9024000000
def v86 : W := 0xfffff1fffffc00e5ce902565c800
def v87 : W := 0xfffff1fcfffc00edde90242dc800
def v88 : W := 0xfffff1fcff9c00edde90256dcc00
def v89 : W := 0xfffe00003f83c7edde4090addb43
def v90 : W := 0xfffff1ffff9c00c58e9025458c00
def v91 : W := 0xfff9ffe3ff83f8d681f601d682d8
def v92 : W := 0xffb9fee3ff83f8d68bf625d682d8
def v93 : W := 0xffffffff3f81f8d68bb6255680d8
def v94 : W := 0xffffffffc07fc7ffffffffc03743
def v95 : W := 0xfffff1ffff8000c48a9025448000
def v96 : W := 0xfffffe03fffff8fffff603ffeed8
def v97 : W := 0xfffe711ffffc00edfe00036dec00
def v98 : W := 0xfffe701ffffc00edfe90276dec00
def v99 : W := 0xffffffffff83f8d48b9225548088
def v100 : W := 0xfffff003fffc00edfe90036dec00
def v101 : W := 0xfffffe03ff83f8d68bf601d682d8
def v102 : W := 0xfffffffce3fc00ffdfbf6c214800
def v103 : W := 0x63fe7ffc0000002b5e2d6c000000
def v104 : W := 0xffff8fe3ffffff39750bc23969ad
def v105 : W := 0xfc7fffff3c63ff38710bc23861ad
def v106 : W := 0x63c67f1f2381f823642d8b636d75
def v107 : W := 0x7fc67f1cfffe3f2fd46d18afda36
def v108 : W := 0x7fc60000fffc002dd400002dc800
def v109 : W := 0x9c398fe31c03ff18310bc21821ad
def v110 : W := 0xe3fffffce3fe3f23446d18a35a36
def v111 : W := 0xa3b98ee0e3fe3fe34efd3ca35a36
def v112 : W := 0x9c3980e0e3fe3fdc9bd274a35a36
def v113 : W := 0xffc60003fffc00e5c4000165c800
def v114 : W := 0xffffffff1c01c0ffdfbf6d5480c8
def v115 : W := 0xdc7ff1fc000000dc9b9264000000
def v116 : W := 0xbf818e033f81f8d681b6015680d8
def v117 : W := 0xe3fffffc000000e34ebd2c000000
def v118 : W := 0xffff80e3fffdc0edfe90a76ded41
def v119 : W := 0xfffffffc238038ffdfbf6c234834
def v120 : W := 0xffc7ff1fffffffd681f611d692da
def v121 : W := 0xdfbff0fc0000001b152648000000
def v122 : W := 0xdfbe0003df9c0009340002092800
def v123 : W := 0xdfbe0003df9c00cdbe00034dac00
def v124 : W := 0xdfbff0fc000000df9fb66c000000
def v125 : W := 0xfffffffc0000003b552f48000000
def v126 : W := 0xe3fffffce3fe3fe34efd3ca35a36
def v127 : W := 0xe07ffffc20623fe04a9924204024
def v128 : W := 0xffffffffffffff3b756fdabb7bbf
def v129 : W := 0xfffe0f03fffe3fedfe09036dec24
def v130 : W := 0xfffffffc20623fffdfbf6c204024
def v131 : W := 0xfc7fffff3c63fff87b9be63861ad
def v132 : W := 0xffc67f1ffffe3fe7c46d19e7da36
def v133 : W := 0xfffe7f1ffffe3feffe6d1beffe36
def v134 : W := 0x9c39fffc000000de9bbf6c000000
def v135 : W := 0xfc7ffffc000000f85b9b64000000
def v136 : W := 0x33c63ff002000823861ad
def v137 : W := 0x4386701c000000c78eb42c000000
def v138 : W := 0xe3fe3f00004010a35a36
def v139 : W := 0x63c67f1fffffff23646d9abb7bbf
def v140 : W := 0xc07c0700204093c03743
def v141 : W := 0x7fc700204092803743
def v142 : W := 0x7c0700200092003503
def v143 : W := 0xff81fe003f8038d681b600168098
def v144 : W := 0x3c700004090801343
def v145 : W := 0xfffe00003f8000edde00002dc800
def v146 : W := 0xc01c0000004011c01642
def v147 : W := 0xbc798fe03c003838510b403840ac
def v148 : W := 0xc07e0700204092803703
def v149 : W := 0xc07e0700004010801202
def v150 : W := 0x63c67f1fe3ffff23646d9be37f77
def v151 : W := 0xe3fe3f00204092ab7b37
def v152 : W := 0x9c3980e31c01c0dc9b92655480c8
def v153 : W := 0x9c3980e0000000dc9b9264000000
def v154 : W := 0xe3fe3f00204092a37f37
def v155 : W := 0x30063c700200082002101
def v156 : W := 0xbc798fe3fc7fff38714bd3f877ef
def v157 : W := 0x30003c700204093c03743
def v158 : W := 0x30001c000200083402541
def v159 : W := 0x63c67f1c23803823442d08234834
def v160 : W := 0x30063c700204092803343
def v161 : W := 0x3c07fc700204092803303
def v162 : W := 0x33c63ff00204092b873ef
def v163 : W := 0x4386701cc39c00c78eb42d458c00
def v164 : W := 0xbc798fe3ffffff38714bd2bb7bbf
def v165 : W := 0x3c01dc000204093c03743
def v166 : W := 0x3c003c000004001c00240
def v167 : W := 0xff81fe03ffffffd6a1f693d6b7db
def v168 : W := 0x33c63ff00204092ba73bf
def v169 : W := 0x3c07c0000200003402400
def v170 : W := 0xfffe0003ffffc7edfe4093edff43
def v171 : W := 0x1fe000003f81201f6009202d8
def v172 : W := 0x7e0000007c00297e0002296c00
def v173 : W := 0x18fe00003ff10010bc01001ad
def v174 : W := 0x43860000c39c00c58e0001458c00
def v175 : W := 0x7f1c00023f02006d18821236
def v176 : W := 0x9c3800031c0000ccba00034ca400
def v177 : W := 0x1f1fc0003c70000d0b4801343
def v178 : W := 0x3f8000003f80002dd400002dc800
def v179 : W := 0x1fe000003ff1201f6909213db
def v180 : W := 0x4386701cc39c0003046418831a12
def v181 : W := 0x9c3980e31c01c0183102c2182189
def v182 : W := 0x3f800e000000003fd52f48000000
def v183 : W := 0x7e01fc007c07002a00b6003503
def v184 : W := 0x3f800e003f803816812600168098
def v185 : W := 0x7801e0006007287009c2286125
def v186 : W := 0x43807000c38000c680f401c68250
def v187 : W := 0x3c000e003c003838510b403840ac
def v188 : W := 0x4006701cc01c00c00ad035c01642
def v189 : W := 0x23800e0023803823442d08234834
def v190 : W := 0x803980e30001c0c02a90a7402541
def v191 : W := 0x3f800e003f80383fd52f48168098
def v192 : W := 0x3f800e003f80003fd52f482dc800
def v193 : W := 0x3f800e003c00383fd52f483840ac
def v194 : W := 0x3f800e002380383fd52f48234834
def v195 : W := 0x4046711cc07e0700004010801202
def v196 : W := 0xe3ffffffe3ffffe36efdbfe37f77
def v197 : W := 0xbc7800033c600028700002286000
def v198 : W := 0xffff8fe3fffffffdff0bc37dedad
def v199 : W := 0x63c60000e3fc0021440000214800
def v200 : W := 0x63807e00e3823802006400820210
def v201 : W := 0xffc7ff1ffffffff7c5ff19f7dafe
def v202 : W := 0x807981e30063c700200082002101
def v203 : W := 0xfc7ffffffc7ffff87bdbf7f877ef
def v204 : W := 0xbc018e033c03f810010200100088
def v205 : W := 0xfff9ffe3ffe3fffef1ffc3fee3fd
def v206 : W := 0xc07e0003c07c00c02a0003402400
def v207 : W := 0xc07ff1fc0003c7c00ad0b4801343
def v208 : W := 0x46011c007c0721440918215826
def v209 : W := 0x9c0180031c01c0d48192015480c8
def v210 : W := 0xc07ff1ffc07c00c02a9027402400
def v211 : W := 0xc07ff1ff0001c0c02a90a7402541
def v212 : W := 0xc07ff1fcc07e07c00ad034801202
def v213 : W := 0xc07ff1fcc01c00c00ad035c01642
def v214 : W := 0xc07ff1ffc003c0c00ad025c00240
def v215 : W := 0xc07ff1ff0063c7c02a90a6002101
def v216 : W := 0xff800003ff8000c4800001448000
def v217 : W := 0xff800003fffc00c4a0000344a400
def v218 : W := 0xff81fe033f83f8d681b600168098
def v219 : W := 0xff81fe033f81f8d681b6015680d8
def v220 : W := 0xfffe0000fffc00edde00002dc800
def v221 : W := 0xfffe0000ff9c00edde00016dcc00
def v222 : W := 0xff81fe03ff9ff8d681f611d696da
def v223 : W := 0xfffe0003ffffc7edfe00836ded01
def v224 : W := 0xfffe0003fffdc0edfe00836ded41
def v225 : W := 0xc07ff1ffe3ffffc02ad0b7e37f77
def v226 : W := 0xff81fe03ffffffd681f611d692da
def v227 : W := 0xc07ff1ffffffffc02ad0b7d6b7db
def v228 : W := 0xc07ff1ffffffc7c02ad0b7edff43
def v229 : W := 0xc07ff1fffc7fffc02ad0b7f877ef
def v230 : W := 0x3fc7fc700204093e87743
def v231 : W := 0x3c3ffc700204093c6b753
def v232 : W := 0x3c07fff00204093c23777
def v233 : W := 0x3c07fc700204093e87767
def v234 : W := 0x3c07fc700204093e17f67
def v235 : W := 0x3c07fc7c02ad0b7c03743
def v236 : W := 0x3c07fc700204093e97f43
def v237 : W := 0x3c3ffc700204093c33f53
def v238 : W := 0x3c07fff00204093d237db
def v239 : W := 0x3c07fff00204093d037ef
def v240 : W := 0x3c3ffc700204093c5bf43
def v241 : W := 0x3e3ffc700204093e17f43
def v242 : W := 0x3dc7fc700204093d837cb
def v243 : W := 0x3dc7fc700204093d4b7cb
def v244 : W := 0x3dc7fc700204093ccb743
def v245 : W := 0x3e07fff00204093e07767
def v246 : W := 0x3e3ffff00204093c23753
def v247 : W := 0x3e3ffff00204092a37b37
def v248 : W := 0x3ff83f800004001d682d8
def v249 : W := 0x7e01fc000000295e096c000000
def v250 : W := 0x3fc7fff00204093d037cb
def v251 : W := 0x3fc7fff00204092b873af
def v252 : W := 0x3fffc00002000036dec00
def v253 : W := 0x1fffc0000001201bf6c000000
def v254 : W := 0xc07ff1fc007c07c02a90b6003503
def v255 : W := 0x3ffffff00204093efff77
def v256 : W := 0x3ffffc700204093c4b743
def v257 : W := 0x63c7fffce3ffff33456fd8b35bbf
def v258 : W := 0x3ffffff00204093fffbff
def v259 : W := 0x3ffffff00204093fdffef
def v260 : W := 0x3ffffff00204093fb7fff
def v261 : W := 0x3ffffff00204093f7ffff
def v262 : W := 0x3ffffff00204093fef7ff
def v263 : W := 0x3ffffff00204093ffffdb
def v264 : W := 0x3ffffff00204093ffffbf
def v265 : W := 0x63c7ff1ce3ffff3345ff18b35afe
def v266 : W := 0x7f1c00023f12016f189212be
def v267 : W := 0x9c3980e31c01c0ccba90a74ca541
def v268 : W := 0x7f1c00023f12016f589212be
def v269 : W := 0x7e01fc007c00297e096e296c00
def v270 : W := 0x1f1fc00000000009024000000
def v271 : W := 0xbc79ffff3c63ff3a716fdaba73bf
def v272 : W := 0x63c60000e3fc00e5ce000165cc00
def v273 : W := 0xff800003ff8000edd400016dc800
def v274 : W := 0xc07fffffc07fffd22bf6b7d237db
def v275 : W := 0x1f1ffc07fc70020d0b7c03743
def v276 : W := 0x1fe1c0003f81201f6349212da
def v277 : W := 0xff81ffffff83ffd681f6b5d693db
def v278 : W := 0xff81ff1fff83ffd681ff19d692fe
def v279 : W := 0x1fe000003ff1201f6109212fe
def v280 : W := 0x1fe1c0003f81201f6189212da
def v281 : W := 0x1ff1c0003ff1201f6109212da
def v282 : W := 0x1ff1c0003ff12016f189212be
def v283 : W := 0x1fffc0003ff1201ffbc9213ff
def v284 : W := 0x63c60003fffc00216400036dec00
def v285 : W := 0x1fffc0003ff1201ff7c9212fe
def v286 : W := 0xfffffffffffc00ffffbf6f6dec00
def v287 : W := 0x1fffc0003ff1201fffc9213ff
def v288 : W := 0x1fffc0003ff1201fffc9213bf
def v289 : W := 0x1fffc0003ff1201fff49213ff
def v290 : W := 0x1fffc0003ff1201ffd89213ff
def v291 : W := 0x1fffc0003ff1201fffc9213db
def v292 : W := 0xfffe0000000000edde0000000000
def v293 : W := 0x63fe7ffce3fe3f2b746ddaab7b37
def v294 : W := 0x400103c07fc700204093c03743
def v295 : W := 0x39fffc0000001a1bbf6c000000
def v296 : W := 0x7801e0006007297409c2296925
def v297 : W := 0xbc7f8fe33c7fff397f0bc2396dad
def v298 : W := 0xbc7f8fff3c7fff39750bda3979af
def v299 : W := 0x79fffc0000003a51bf6c000000
def v300 : W := 0x798fe00063ff38710bc23861ad
def v301 : W := 0x7801e0006007297409ca296925
def v302 : W := 0x7e01e0007c07297409c2296925
def v303 : W := 0xff800003ff83f8c4804001d682d8
def v304 : W := 0x7e01fc000000000a0024000000
def v305 : W := 0x9c018003ff83f8d481d201d682d8
def v306 : W := 0xbc018e03ff83f810014201d682d8
def v307 : W := 0xff800e03ff8038d6812601568098
def v308 : W := 0x43860003fffc00c5ae00036dec00
def v309 : W := 0x7ff1fc000000000a9024000000
def v310 : W := 0x7e01ffc07fc7002a40b7c03743
def v311 : W := 0x7e01fc007c07297e09da297d27
def v312 : W := 0x7e01fc007c07297e09be297d27
def v313 : W := 0x7e01fc007c07297e09fe297927
def v314 : W := 0x7e01fc007c07297e09f6297d27
def v315 : W := 0x7e01fc007c07297e09ee296d25
def v316 : W := 0x7e01fc007c07297e09fe297d27
def v317 : W := 0xffffffffff83f8ffdfff6dd682d8
def v318 : W := 0xff81fe00000000d681b600000000
def v319 : W := 0x7e7ffc0000002b5e2d6c000000
def v320 : W := 0x7e71fc0000002b5ebd6c000000
def v321 : W := 0x7ff1fc000000295e996c000000
def v322 : W := 0x7ff1ffc07fc7002ad0b7c03743
def v323 : W := 0x7ffffc000000120bbf6c000000
def v324 : W := 0x20400f033c63ff206009823861ad
def v325 : W := 0x20400f00e3fe3f20404910a35a36
def v326 : W := 0x7fc67f1cfffe3f3b556f58bb5abe
def v327 : W := 0x20418fe02063ff30410bc03041ad
def v328 : W := 0x20407f1c20623f22406d18a25236
def v329 : W := 0x20400f03e07fff20604993e07767
def v330 : W := 0x23800e03e3ffff23646d9be37f77
def v331 : W := 0x23800e00e3fe3f23446d18a35a36
def v332 : W := 0x803980e0000000c00a9024000000
def v333 : W := 0x3c000e033c63ff38710bc23861ad
def v334 : W := 0xbff98fe33fe3ff3b752fca3b69bd
def v335 : W := 0x4006701c000000c00a9024000000
def v336 : W := 0x3c000e03fc7fff38714bd3f877ef
def v337 : W := 0x8039f1ff0003c7c02ad0b7c03743
def v338 : W := 0x3f800000fffc002dd400002dc800
def v339 : W := 0x3f800000ff9c002dd400016dcc00
def v340 : W := 0x3f800003fffc0004a000036dec00
def v341 : W := 0x3f800003ffffc72df44093edff43
def v342 : W := 0x407e71fcc07e07002a40b6803703
def v343 : W := 0x407e71fcc07c07c02ad0b7c03743
def v344 : W := 0xc07ff1fc000000c48a9024000000
def v345 : W := 0x3f800e003f803837c52f0837c8bc
def v346 : W := 0x3f800e003f80383fd52f4837c8bc
def v347 : W := 0xfffffffc3f8038ffdfbf6c3b48bc
def v348 : W := 0x3f800e003f80383dd50b403dc8ac
def v349 : W := 0x3f800e003f80383fd52f483fc8bc
def v350 : W := 0x3f800e003f80383fd52f483dc8ac
def v351 : W := 0x3f800e003f80383fd52f483b48bc
def v352 : W := 0x3f800e033f81f8168126015680d8
def v353 : W := 0x3f81fe03ff83f81681f601d682d8
def v354 : W := 0x3f800e03ffffff16a16693d6b7db
def v355 : W := 0x3f800e03ffffff3b756fdabb7bbf
def v356 : W := 0x40060003c07fc7c02a4093c03743
def v357 : W := 0x3ffe0003fffc002dfe00036dec00
def v358 : W := 0x3ffffffc0000003fdfbf6c000000
def v359 : W := 0x40460003c07fc700204093c03743
def v360 : W := 0xc3fff1ffc3ffc7c6aaf4b7c6b753
def v361 : W := 0x4006701fc07fc7c02ad0b7c03743
def v362 : W := 0x4046711c00000000000000000000
def v363 : W := 0x3f800e033f83f816812600168098
def v364 : W := 0x8079f1ff0063c70020d0b6803343
def v365 : W := 0x407e71fc000000295e096c000000
def v366 : W := 0x4046711cc07e0721444918a15a26
def v367 : W := 0xe3ffffffe3ffffc22af4b7c23753
def v368 : W := 0xe3ffffffe3ffff23646d9aa37b37
def v369 : W := 0x407e71fc000000000a0024000000
def v370 : W := 0x4047f1fcc07fc70000d0b4801343
def v371 : W := 0x4046711fc07fc700204093c03743
def v372 : W := 0x407ff1fcc07fc7c02ad0b7c03743
def v373 : W := 0x407e71fc000000e95e996c000000
def v374 : W := 0x407e71fc000000c00a9024000000
def v375 : W := 0x407ff1fcc07fc7002ad0b6803743
def v376 : W := 0x80798fe30063ff10210bc21021ad
def v377 : W := 0xbc018e033c63ff102102823861ad
def v378 : W := 0x43860003c3ffc7c5ae4093c5bf43
def v379 : W := 0x4386701cc39c00c78ef43dc69652
def v380 : W := 0x4386701cc39c00c78ef435c79e52
def v381 : W := 0x4386701cc39c00c78ef43dc79a52
def v382 : W := 0x43fe71fc000000c78eb42c000000
def v383 : W := 0x43867f1ce3fe3f03046d18a35a36
def v384 : W := 0xbc798fe000000038510b40000000
def v385 : W := 0xffffffff3c63ffffffbfee3861ad
def v386 : W := 0x43c67f1cc3fe3f23446d18a35a36
def v387 : W := 0x43c67f1cc3fe3f03046d18831a36
def v388 : W := 0x43be70fc000000cf9eb46c000000
def v389 : W := 0x43fe71fc0000002b5e2d6c000000
def v390 : W := 0x43fffffc000000ffdfbf6c000000
def v391 : W := 0x5f860000df9c00cd9e00014d8c00
def v392 : W := 0xffc7ff1fffffff33456f18b35abe
def v393 : W := 0x63867e1ce3fe3f23446d18a35a36
def v394 : W := 0x63867e1ce3fe3f03046418a35a36
def v395 : W := 0x4386701cc39c00c78ef43dc79e52
def v396 : W := 0x63c67f1c00000023442d08000000
def v397 : W := 0x63fe7ffce3fe3f2b5e6d7ca35a36
def v398 : W := 0x63c60003e3ffc721644093e17f43
def v399 : W := 0xfffe7f1ffffe3f2b746d1aab7a36
def v400 : W := 0x63c60000e3fe3f21444010a35a36
def v401 : W := 0x63c6701ce3fc0023446418a35a12
def v402 : W := 0x63c60f00e3fe3f21440900214824
def v403 : W := 0x63c67f1c20623f23442d08204024
def v404 : W := 0xfffffffce3fe3fffdfff7ca35a36
def v405 : W := 0xfffffffce3fe3f3b556f58a35a36
def v406 : W := 0x63c67f1ce3fc3f23446d18a35a36
def v407 : W := 0x63c67f1ce3fc0023442d08214800
def v408 : W := 0x63c67f1ce3fe3f02006d18821236
def v409 : W := 0x63c67f1ce3fe3f02006410a35a36
def v410 : W := 0x63c67f1ce3fe3f23446410a35a12
def v411 : W := 0x63c67f1ce3fe3f22406d10a25236
def v412 : W := 0x63c67f1ce3fe3f21444910a15a26
def v413 : W := 0x63c67f1ce3fe3f03046418831a12
def v414 : W := 0x63c67f1ce3fe3f23442d08214824
def v415 : W := 0x63c78fe0e3ffff31450bc03149ad
def v416 : W := 0x63c67f1f3c63ff23642d8a3861ad
def v417 : W := 0x63c67f1ce3fe3f23446d18821212
def v418 : W := 0x63fe7ffc000000234e2d2c000000
def v419 : W := 0x7f860003fffc00edfe00036dec00
def v420 : W := 0x7f807e03ff83f8d681f601d682d8
def v421 : W := 0x63fffffc0000003b5fbf6c000000
def v422 : W := 0x63fe7ffc000000efdebd6c000000
def v423 : W := 0x7f807e03ff83f816816601d682d8
def v424 : W := 0x8079fffc0000001201bf6c000000
def v425 : W := 0x7f860000ff9c00c58e0001458c00
def v426 : W := 0x7f860000ff9c002dd400002dc800
def v427 : W := 0xfffffffcff9c00ffdfbf6d6dcc00
def v428 : W := 0x7ffe0000fffc002dfe00022dec00
def v429 : W := 0x8039fffc000000d20bbf6c000000
def v430 : W := 0x7fc60000fffc0029540000294800
def v431 : W := 0x7fc60000fffc0025c4000025c800
def v432 : W := 0x7fc60003fffc002df400036dec00
def v433 : W := 0x7fc60000fffc00edde00016dcc00
def v434 : W := 0xfffffffcfffc00ffdfbf6c2dc800
def v435 : W := 0x80018003c07fc7c020d093c03743
def v436 : W := 0x7ffe7ffc000000ffdfbf6c000000
def v437 : W := 0x7ffe7ffc0000003fdf2f6c000000
def v438 : W := 0x7ffe0000fffc00edfe00036dec00
def v439 : W := 0x80018003c07fc700204093c03743
def v440 : W := 0x8039f1fc000000c00a9024000000
def v441 : W := 0x803980e3c07fc7c02ad0b7c03743
def v442 : W := 0x63fe7ffc0000002b542d48000000
def v443 : W := 0x807f81ff007dc7c02a90b7403543
def v444 : W := 0x807981e000000000000000000000
def v445 : W := 0xfc7ffffffc7fffd02bd2b7d037cb
def v446 : W := 0xfc7ffffffc7fff38714bd2b873af
def v447 : W := 0x8079f1fc00000000009024000000
def v448 : W := 0x807981e3c07fc700204093c03743
def v449 : W := 0x9c3800031c000008300002082000
def v450 : W := 0x807ff1ff007fc7c02ad0b7c03743
def v451 : W := 0x807ff1ff007fc7002ad0b6803743
def v452 : W := 0x807f81ff007fc7002a00b6003503
def v453 : W := 0x9c018003dc7fc7d4a1d293d4b7cb
def v454 : W := 0x9c39f0fc000000de9bb66c000000
def v455 : W := 0x9c398fe33c63ff18310bc23861ad
def v456 : W := 0x9c39fffc0000001a11bf6c000000
def v457 : W := 0x9c39f1fc000000dc9b9264000000
def v458 : W := 0x9c7ffffc000000ffdfbf6c000000
def v459 : W := 0x9c798fe31c63ff38710bc23861ad
def v460 : W := 0x9c798fe31c63ff18310bc21821ad
def v461 : W := 0xbff98fe33fe3ff3ef12fc23ee1bd
def v462 : W := 0xbc398ee33c63ff183102c23861ad
def v463 : W := 0xfff9ffe3ffe3ffd6a1f683d6a3d9
def v464 : W := 0xfff9ffe3ffe3ff3a716fc2ba63bd
def v465 : W := 0xbc018e03fc7fff10214293d037cb
def v466 : W := 0xbc398fe33c03ff18310bc21821ad
def v467 : W := 0xbc398ee33c63ff38710bc23861ad
def v468 : W := 0xbc398fe33c03ff38710bc23861ad
def v469 : W := 0xbc780f033c623f28700902286024
def v470 : W := 0xbc7801e33c6007287009c2286125
def v471 : W := 0xbc7981e33c63c728700082286101
def v472 : W := 0xbc787f1f3c623f2a706d1aaa7236
def v473 : W := 0xbc79ffff3c63ff3a71bfee3861ad
def v474 : W := 0xbc798fe0e3fe3f38514b50a35a36
def v475 : W := 0xbc798fe020623f38510b40204024
def v476 : W := 0xffffffff3c63ff3b752fca3861ad
def v477 : W := 0xbc798fe33c03ff38510bc01001ad
def v478 : W := 0xbc798fe33c03f838510b40100088
def v479 : W := 0xbc798fe31c03ff38710bc21821ad
def v480 : W := 0xbc798fe33c63ff10210bc21021ad
def v481 : W := 0xbc798fe33c63ff102102823861ad
def v482 : W := 0xbc798fe33c63ff30610b823061ad
def v483 : W := 0xbc798fe33c63ff28700982286125
def v484 : W := 0xbc798fe33c63ff183102c2182189
def v485 : W := 0xbc798fe33c63ff38510b403040ac
def v486 : W := 0xfff98fe3ffe3fffcf10bc37ce1ad
def v487 : W := 0xbf81fe033f83f81681f6009682d8
def v488 : W := 0xbf818e033f83f812012600120098
def v489 : W := 0xbc7ffffc0000003b5fbf6c000000
def v490 : W := 0xbc79fffc0000003a512f48000000
def v491 : W := 0xbc79fffc00000038519b64000000
def v492 : W := 0xbc798fe33c63ff38710bc2102189
def v493 : W := 0xbc79fffc000000fedbbf6c000000
def v494 : W := 0xbf818e033f81f816812600168098
def v495 : W := 0xffffffff3f81f8ffdfbf6d5680d8
def v496 : W := 0xbf818e033f83f8d681b6015680d8
def v497 : W := 0xbf818e033f83f814810200148088
def v498 : W := 0xffffffff3f83f8ffdfbf6c168098
def v499 : W := 0xbf818e03ff83f8d681f601d682d8
def v500 : W := 0xbf818e03ff83f816816601d682d8
def v501 : W := 0xbff80003fffc002df400036dec00
def v502 : W := 0xbfb80003fffc00edfe00036dec00
def v503 : W := 0xbf81fe033f83f8d681f601d682d8
def v504 : W := 0xbfb9fffc000000ffdfbf6c000000
def v505 : W := 0xc0000003c07fc7c0204093c03743
def v506 : W := 0xbff9fffc0000003fd5bf6c000000
def v507 : W := 0xc001f000000000c0009000000000
def v508 : W := 0xc007f01fc01fc0c00ad035c01642
def v509 : W := 0xc001f003c07fc7c020d093c03743
def v510 : W := 0xc047f11fc07fc7c000d011c01242
def v511 : W := 0xc03ff0fc000000c00a9024000000
def v512 : W := 0xc07e0000000000c00a0000000000
def v513 : W := 0xc07f81e3c07fc7c02a0083402501
def v514 : W := 0xc07f80e3c07dc0c02a90a7402541
def v515 : W := 0xc07e0003c07fc7c02a4093c03743
def v516 : W := 0xc07ff1fc00000000000000000000
def v517 : W := 0xff800003fffc00edf400036dec00
def v518 : W := 0xff800e03ff83f8d6816601d682d8
def v519 : W := 0xffff81e3fffc00edfe00036dec00
def v520 : W := 0xfffe01fffffc00edfe00276dec00
def v521 : W := 0xffff80e3fffc00edfe90276dec00
def v522 : W := 0xff87fe1fff83f8d68bf625d682d8
def v523 : W := 0xff81ffffff83f8d681f625d682d8
def v524 : W := 0xffc7ff1fff83f8d681f601d682d8
def v525 : W := 0xbc798fe33c63ff38710282386189
def v526 : W := 0xc07ff1fc000000c10e902c000000
def v527 : W := 0xc3fff1ffc07fc7c7aef4bfc03743
def v528 : W := 0xc07fffffc07fc7d22bffffc03743
def v529 : W := 0xc07ff1ffc07fc7e97ed9ffc03743
def v530 : W := 0xdc7ff1ffdc7fc7ccbad0b7ccb743
def v531 : W := 0xdc7ff1ffc07fc7dcbbd2f7c03743
def v532 : W := 0xe3ffffffc07fc7e36efdbfc03743
def v533 : W := 0xfffff1ffc07fc7edfed0b7c03743
def v534 : W := 0xfc7fffffc07fc7f87bdbf7c03743
def v535 : W := 0xffffffffc07fc7d6abf6b7c03743
def v536 : W := 0xc07ff1fc000000c00a9025400440
def v537 : W := 0xc07ff1fc000000c00a996c000000
def v538 : W := 0xc07ff1fc000000e14e992c000000
def v539 : W := 0xc07ff1fc000000c81a9064000000
def v540 : W := 0xc07ff1fc000000c20ab42c000000
def v541 : W := 0xc07ff1fc000000d00b9264000000
def v542 : W := 0xc07ff1fc000000e95e9024000000
def v543 : W := 0xc07ff1fc000000e85a9964000000
def v544 : W := 0xfffff1fffffc00edfe996f6dec00
def v545 : W := 0xc07ff1fcc07fc7c00ad0b4801343
def v546 : W := 0xc07ff1fcc01c00c00a9025400400
def v547 : W := 0xc07ff1fc007fc7c02ad0b6803743
def v548 : W := 0xc07ff1fc006207c00a9024000000
def v549 : W := 0xc07ff1ff007dc7c02a90b7403543
def v550 : W := 0xc07ff1ff007fc7c02a90b6003503
def v551 : W := 0xc07ffffc000000fb5fbf6c000000
def v552 : W := 0xc07ff1ffc07fc7c00ad035c01242
def v553 : W := 0xc07ff1ffc07dc7c02ad0b7c03743
def v554 : W := 0xc07ff1ffc07fc70020d0b6803343
def v555 : W := 0xc07ff1ffc07fc700204093c03743
def v556 : W := 0xc07ff1ffc07fc7002a40b6803703
def v557 : W := 0xc07ffffc000000c20abd2c000000
def v558 : W := 0xc07ff1ffc07fc7c02a90a7402501
def v559 : W := 0xc07ff1ffc07fc7c02a4093c03703
def v560 : W := 0xc07ff1ffc07fc7c020d093c03343
def v561 : W := 0xc07ff1ffc07fc7c02ad0b6803303
def v562 : W := 0xc07ffffc000000d20bb624000000
def v563 : W := 0xc07ffffc000000d00b9b64000000
def v564 : W := 0xdc7ff1fc000000cc9a9024000000
def v565 : W := 0xc3fff1fc000000c58e9024000000
def v566 : W := 0xc3fff1fc000000c30eb42c000000
def v567 : W := 0xc3bff0fc000000c78eb42c000000
def v568 : W := 0xc3fff1fc000000c68ab424000000
def v569 : W := 0xc3fffffc000000d78fbf6c000000
def v570 : W := 0xc3fff1fcc39c00c58e9025458c00
def v571 : W := 0xc3fff1fc000000efdebd6c000000
def v572 : W := 0xdc3ff0fc000000dc9b9264000000
def v573 : W := 0xdc7ff1ff1c01c0d48b92255480c8
def v574 : W := 0xdc7ff1fc000000d81b9264000000
def v575 : W := 0xdc7ff1fc000000d48b9224000000
def v576 : W := 0xdc7ff1fc000000fddf9b6c000000
def v577 : W := 0xdf860003df9c00c58e0001458c00
def v578 : W := 0xdc7ffffc000000de9bbf6c000000
def v579 : W := 0xc07ff1ffc00000c00a9025400000
def v580 : W := 0xfc7ff1fc000000e85a9024000000
def v581 : W := 0xe3fff1fc000000e14e9024000000
def v582 : W := 0xdffe0003dffc00edfe00036dec00
def v583 : W := 0xdfbe0003fffc00cdbe00036dec00
def v584 : W := 0xdffe0003dffc00cdbe00034dac00
def v585 : W := 0xdfbffffc000000df9fbf6c000000
def v586 : W := 0xe07ffffc000000e04a9924000000
def v587 : W := 0xdffff1fc000000ffdfbf6c000000
def v588 : W := 0xdffff1fc000000df9fb66c000000
def v589 : W := 0xe3fffffc000000e7cebd2c000000
def v590 : W := 0xe3fffffc000000c20ab424000000
def v591 : W := 0xe3fffffc00000023442d08000000
def v592 : W := 0xe3fff1fce3fc00e14e9024214800
def v593 : W := 0xe3fffffc238038e34ebd2c234834
def v594 : W := 0xe3fffffc000000f34fbf6c000000
def v595 : W := 0xe3fffffc000000eb5ebd6c000000
def v596 : W := 0xfc7ffffc000000fa5bbf6c000000
def v597 : W := 0xfc7ffffc000000d00b9224000000
def v598 : W := 0xfc7ffffc00000038510b40000000
def v599 : W := 0xfc7ffffc000000f95f9b6c000000
def v600 : W := 0xfc7fffff3c03f8d00b9224100088
def v601 : W := 0xfc7ffffc3c0038f85b9b643840ac
def v602 : W := 0xfc7ffffc000000fcdb9b64000000
def v603 : W := 0xff87fe03ff9ff8d78ff601d78ed8
def v604 : W := 0xff81fe03fffff8d6a1f603ffeed8
def v605 : W := 0xffc7fe03fffff8f7c5f601f7cad8
def v606 : W := 0xfffffe03fffff8d6abf603d6a6d8
def v607 : W := 0xffff8e03fffff8fdff02037dec88
def v608 : W := 0xff800003ffffc7c4a04093c4b743
def v609 : W := 0xff800003fffc00c480000165c800
def v610 : W := 0xff818e03ff81f8d681b6015680d8
def v611 : W := 0xff807e03ff83f8c6806401d682d8
def v612 : W := 0xff818e03ff83f810010200100088
def v613 : W := 0xff818e03ff83f8d48192015480c8
def v614 : W := 0xff818e03ff83f8d4814201d682d8
def v615 : W := 0xffffffffff83f8ffdfbf6d548088
def v616 : W := 0xff818e03ff83f8d6812601568098
def v617 : W := 0xff81fe031c01c0d681b6015480c8
def v618 : W := 0xff81fe033c03f8d681b600100088
def v619 : W := 0xff81fe03ff83f8c680f401c68250
def v620 : W := 0xff81fe03ff81f8d681f601d682d8
def v621 : W := 0xff81fe03ff8000d681b601448000
def v622 : W := 0xff81fe03ff83f81201f6009202d8
def v623 : W := 0xff81fe03ff83f812016601d682d8
def v624 : W := 0xff81fe03ff83f816816600968298
def v625 : W := 0xff81fe03ff83f8d681f600920298
def v626 : W := 0xff81fe03ff83f8d6816601d68298
def v627 : W := 0xff81fe03ff83f8d481d201d482c8
def v628 : W := 0xff81fe03ff83f8d201f601d202d8
def v629 : W := 0xff81fe03ff83f8d681b601548088
def v630 : W := 0xff860003ff9c00c5840001458800
def v631 : W := 0xff860003ff9c00c48a0001448400
def v632 : W := 0xffffffffff9c00ffdfbf6d458c00
def v633 : W := 0xff800003ff9c00c4800001458c00
def v634 : W := 0xfffe0000e3fc00edde0000214800
def v635 : W := 0xfffffffffffc00ffdfbf6d65c800
def v636 : W := 0xffbffefc000000df9fb66c000000
def v637 : W := 0xffb9fffc000000de9bbf6c000000
def v638 : W := 0xffb80003fffc00ccba00036dec00
def v639 : W := 0xff860003fffc00c5ae00036dec00
def v640 : W := 0xffbe0003ff9c00edfe00036dec00
def v641 : W := 0xffbe0003ff9c00cdbe00034dac00
def v642 : W := 0xffc60003fffc00c4800001448000
def v643 : W := 0xffc60003fffc0021440000214800
def v644 : W := 0xffbffefc000000ffdfbf6c000000
def v645 : W := 0xfff9fffc000000fed1bf6c000000
def v646 : W := 0xffc60003fffc00edd400016dc800
def v647 : W := 0xffc60003fffc00e5e400036dec00
def v648 : W := 0xffc60003fffc00e5ce000165cc00
def v649 : W := 0xfff80003fffc00ecf000036dec00
def v650 : W := 0xfffe0000c39c00edde0001458c00
def v651 : W := 0xfffe0003fffc002df400022de800
def v652 : W := 0xfffe0003ff9c00edde0001458c00
def v653 : W := 0xfffe0003df9c00edfe00034dac00
def v654 : W := 0xfffe0003ff8000edde0001448000
def v655 : W := 0xfffe0003fffc00297400036dec00
def v656 : W := 0xfffe0003fffc00297e0002296c00
def v657 : W := 0xfffe0003fffc00ccba00034ca400
def v658 : W := 0xfffe0003fffc00c4aa00036dec00
def v659 : W := 0xfffe0003fffc00c5ae000345ac00
def v660 : W := 0xfffe0003fffc00ecfa00036ce400
def v661 : W := 0xfffe0003fffc00e97e0003696c00
def v662 : W := 0xfffe0003fffc00e5ee000365ec00
def v663 : W := 0xfffe0003fffc00edde000165c800
def v664 : W := 0xfffffffc000000efdebd2c000000
def v665 : W := 0xfffff1fc3f8000edde90242dc800
def v666 : W := 0xfffff1fc000000c48a9024000000
def v667 : W := 0xfffe71fc000000efdebd6c000000
def v668 : W := 0xfffe0003fffc00edfe000344a400
def v669 : W := 0xfffe0003fffc00edfe0002296800
def v670 : W := 0xfffff0fc000000ffdfb66c000000
def v671 : W := 0xfffe7ffc000000efde2d6c000000
def v672 : W := 0xfffff1fc000000efdeb42c000000
def v673 : W := 0xfffff1fc000000edde996c000000
def v674 : W := 0xfffff1fc000000fddf9264000000
def v675 : W := 0xfffffffc0000003fd52f48000000
def v676 : W := 0xfffffffc0000003b55bf6c000000
def v677 : W := 0xfffffffc0000003b5f2f6c000000
def v678 : W := 0xfffffffc000000d78fb62c000000
def v679 : W := 0xfffffffc000000d68bbf6c000000
def v680 : W := 0xfffffffc000000de9bb664000000
def v681 : W := 0xfffffffc000000ffdfbf6c284024
def v682 : W := 0xfffffffc000000ffd5bf48000000
def v683 : W := 0xfffffffc000000fddf9b64000000
def v684 : W := 0xfffffffc000000fb5fbf6c000000
def v685 : W := 0xfffffffc000000f7cfbf2c000000
def v686 : W := 0xfffffffc000000fedbbf64000000
def v687 : W := 0xfffffffc000000ffdfb624000000
def v688 : W := 0xfffffffc000000ffdf2f48000000
def v689 : W := 0xfffffffc000000ffdfbf6c214824
def v690 : W := 0xfffffffc000038ffdfbf6c020034
def v691 : W := 0xfffffffc000000ffdfbf6d448040
def v692 : W := 0xfffffffc000000ffdfbf6d400440
def v693 : W := 0xfffffffc000000ffdfbf6c294800
def v694 : W := 0xfffffffc000000ffdfbf6d448400
def v695 : W := 0xfffffffc0001c0ffdfbf6c1000c8
def v696 : W := 0xfffffffc000038ffdfbf6c120098
def v697 : W := 0xfffffffc000038ffdfbf6c1000ac
def v698 : W := 0xfffffffc00023fffdfbf6c000024
def v699 : W := 0xfffe0003fffc00edf400036de800
def v700 : W := 0xfffffffc200038ffdfbf6c204024
def v701 : W := 0xfffffffc038000ffdfbf6c058800
def v702 : W := 0xfffffffc006207ffdfbf6c000000
def v703 : W := 0xfffffffc006007ffdfbf6c204024
def v704 : W := 0xfffffffc001c00ffdfbf6c010c00
def v705 : W := 0xfffffffc038000ffdfbf6c030810
def v706 : W := 0xfffffffc007c00ffdfbf6c214800
def v707 : W := 0xfffffffc1c0000ffdfbf6c148088
def v708 : W := 0xfffffffc1c0000ffdfbf6c0c8000
def v709 : W := 0xfffffffc038000ffdfbf6c068010
def v710 : W := 0xfffffffc1c0000ffdfbf6c180088
def v711 : W := 0xfffffffc238038ffdfbf6c020010
def v712 : W := 0xfffffffc206000ffdfbf6c204000
def v713 : W := 0xfffffffc200238ffdfbf6c000000
def v714 : W := 0xfffffffc238000ffdfbf6c214800
def v715 : W := 0xfffffffc3c0000ffdfbf6c284000
def v716 : W := 0xfffffffc23e23fffdfbf6c234834
def v717 : W := 0xfffffffc3c0038ffdfbf6c100088
def v718 : W := 0xfffffffc3f8038ffdfbf6c3dc8ac
def v719 : W := 0xfffffffc3f8038d68bb624168098
def v720 : W := 0xfffffffc3f8000ffdfbf6c048000
def v721 : W := 0xfffffffc3c623fffdfbf6c3840ac
def v722 : W := 0xfffffffc3f80383b552f483b48bc
def v723 : W := 0xfffffffc3f8038ffdfbf6c37c8bc
def v724 : W := 0xfffffffc3f8038ffdfbf6c2fc834
def v725 : W := 0xfffffffcc38000ffdfbf6d448000
def v726 : W := 0xfffffffcc01c00ffdfbf6d400400
def v727 : W := 0xfffffffc3f8038ffdfbf6c3fc898
def v728 : W := 0xfffffffc3f8038ffdfbf6c3ec0bc
def v729 : W := 0xfffffffcc07c00ffdfbf6c000000
def v730 : W := 0xfffffffce38000ffdfbf6c000000
def v731 : W := 0xfffffffcc39c00ffdfbf6c010800
def v732 : W := 0xffffffffff81c0ffdfbf6d5480c8
def v733 : W := 0xffffffff0003c0ffdfbf6c000000
def v734 : W := 0xfffffffce3fe3fffdfbf6c214824
def v735 : W := 0xfffffffce3fc38ffdfbf6c234834
def v736 : W := 0xffffffff0001c0ffdfbf6d400040
def v737 : W := 0xffffffff1c01c0ffdfbf6c100088
def v738 : W := 0xffffffff1c0000ffdfbf6d448000
def v739 : W := 0xffffffff3c0000ffdfbf6c000000
def v740 : W := 0xffffffff3c63ffffdfbf6c3040ac
def v741 : W := 0xffffffff3c03f8ffdfbf6d5480c8
def v742 : W := 0xffffffff3c03f8ffdfbf6c3840ac
def v743 : W := 0xffffffffff8000ffdfbf6d6dc800
def v744 : W := 0xffffffffc00000ffdfbf6d400000
def v745 : W := 0xffffffffff8038ffdfbf6d568098
def v746 : W := 0xfffe0003fffc07edfe00836ded25
def v747 : W := 0xfffe0003fffc00edfe09436dec24
def v748 : W := 0xfffe0003fffc00edfe090b6dec24
def v749 : W := 0xfffe0003fffc00edfe90276dec00
def v750 : W := 0xfffe0003fffc00edfe90036dec40
def v751 : W := 0xfffe0003fffc00edfe094b6dec00
def v752 : W := 0xfffe0003fffc00edfe90276dec40
def v753 : W := 0xfffe00e3fffc00edfe00676dec00
def v754 : W := 0xfffe0003fffe3fedfe00036dec24
def v755 : W := 0xfffe001ffffc00edfe002f6dec00
def v756 : W := 0xfffe0103fffc07edfe09036dec24
def v757 : W := 0xfffe00e3fffc00edfe00c36ded01
def v758 : W := 0xfffe00e3fffc00edfe00a76ded01
def v759 : W := 0xfffe0103fffe07edfe00036dec00
def v760 : W := 0xfffffffce3fc00ffdfbf6d65cc00
def v761 : W := 0xfffffffc0003f8ffdfbf6c100088
def v762 : W := 0xfffe01e3fffc07edfe00836ded01
def v763 : W := 0xfffe01e3fffc00edfe09436dec00
def v764 : W := 0xfffe01fc000000edde096c000000
def v765 : W := 0xfffe0e03fffe38edfe00036dec00
def v766 : W := 0xfffe0e03fffc38edfe09036dec24
def v767 : W := 0xfffe01fffffc07edfe09ef6ded25
def v768 : W := 0xfffe0f03fffc00edfe09036dec00
def v769 : W := 0xffff8003fffdc0edfe90036dec40
def v770 : W := 0xfffe0fe3fffe3fedfe09c36ded25
def v771 : W := 0xffff80e3fffdc0edfe00836ded01
def v772 : W := 0xffff8003ffffc0edfe00036dec00
def v773 : W := 0xffff81e3ffffc7edfe90a76ded41
def v774 : W := 0xffff81e3ffffc7edfe09c36ded25
def v775 : W := 0xffff8fe3ffffffedfe09836ded25
def v776 : W := 0xfffff1fffffdc0edfe90a76ded41
def v777 : W := 0xfffff1ffffffc7edfe90a76ded01
def v778 : W := 0xff81fe03ff83f8d68bf625d682d8
def v779 : W := 0xff81fe03ff83f8d68bf601d686d8
def v780 : W := 0xff81fe03ff83f8d68bf625d686d8
def v781 : W := 0xff87fe1fff9ff8d681f611d692da
def v782 : W := 0xff81ff1fff83ffd681f611d692da
def v783 : W := 0xff81fe1fff83f8d681f62dd682d8
def v784 : W := 0xff81fe1fff83f8d681f619d692da
def v785 : W := 0xff81fee3ff83f8d681f665d682d8
def v786 : W := 0xff81fe1fff83f8d681f635d692da
def v787 : W := 0xff87fe03ff9ff8d68bf601d686d8
def v788 : W := 0xffc7fe03fffff8d681f601d682d8
def v789 : W := 0xffc1ff03ffe3ffd681f601d682d8
def v790 : W := 0xffc7ff1fffffffd68bf635d696da
def v791 : W := 0xffffffffff9ff8d68bf635d696da
def v792 : W := 0xffffffffffffffd68bf635d692da
def v793 : W := 0xc07ff1ffc3ffc7c02ad0b7c6b753
def v794 : W := 0xc07ff1ffc07fc7c4aad0b7c03743
def v795 : W := 0xc07ff1ffc07fc7c4aad0b7c4b743
def v796 : W := 0xc07ff1ffffffc7c02ad0b7c4b743
def v797 : W := 0xc07ff1ffe3ffffc02ad0b7c23753
def v798 : W := 0xc07ff1ffdc7fc7c02ad0b7ccb743
def v799 : W := 0xc3fff1ffc3ffc7c4aad0b7c4b743
def v800 : W := 0xbff98fe33fe3ff39750bc23969ad
def v801 : W := 0xfc7ff1fffc7fc7c02ad0b7c03743
def v802 : W := 0xe3fff1ffe3ffc7c02ad0b7c03743
def v803 : W := 0xe07fffffe07fffc02ad0b7c03743
def v804 : W := 0xff81f003ff83c0c480d001c48240
def v805 : W := 0xfffff1ffc07fc7c4aad0b7c03743
def v806 : W := 0xbc798fe33c63ff39750bca3969ad
def v807 : W := 0xbc798fe33c63ff39750bc23969ad
def v808 : W := 0xbc798fe33c63ff39750bca3861ad
def v809 : W := 0xbc7f8fe33c7fff39750bc23969ad
def v810 : W := 0xbc798fe3ffffff38710bc23969ad
def v811 : W := 0xbc798fe33c7fff38710bc2396dad
def v812 : W := 0xbc7f8fff3c63ff39750bca3861ad
def v813 : W := 0xfc7f8fe3fc7fff38710bc23861ad
def v814 : W := 0xfff98fe3ffe3ff38710bc23861ad
def v815 : W := 0xffff8fe33c63ff39750bc23861ad
def v816 : W := 0x63c67f1ce3fe3f2b546d18ab5a36
def v817 : W := 0x63c67f1ce3fe3f2b546d58a35a36
def v818 : W := 0xffb9fee3ff83f8d6abf6a7d6a7d9
def v819 : W := 0x7fc67f1cfffe3f2b546d18ab5a36
def v820 : W := 0x63fe7ffce3fe3f2b546d58a35a36
def v821 : W := 0xdc7ff1ffdc7fc7d4abd2b7d4b7cb
def v822 : W := 0x9c3980e31c01c0dcbb92e75ca5c9
def v823 : W := 0x9c3980e31c01c0dcbb92e754a5c9
def v824 : W := 0x9c3980e31c01c0dcbb92a75ca5c9
def v825 : W := 0x9c3980e31c01c0dcbb92e75ca589
def v826 : W := 0xe3c7ff1fe3ffff23446d18a35a36
def v827 : W := 0xfffe7f1ce3fe3f2b546d18a35a36
def v828 : W := 0xffc67f1ffffe3f23446d18a35a36
def v829 : W := 0x63c67f1ce3fe3f2b546d58ab5a36
def v830 : W := 0xdc7ff1ffdc7fc7c4aad0b7c4b743
def v831 : W := 0xfffe011ffffc00edfe090b6dec00
def v832 : W := 0xff860003ff9c00edde00016dcc00
def v833 : W := 0xc48a0001448400
def v834 : W := 0x28500940284024
def v835 : W := 0x0
def v836 : W := 0x21440908214824
def v837 : W := 0xc00a9025400440
def v838 : W := 0x29540948000000
def v839 : W := 0x29540000294800
def v840 : W := 0xc4809001448040
def v841 : W := 0x3f8000040009202d8
def v842 : W := 0x23f00004010821236
def v843 : W := 0xc48a9024000000
def v844 : W := 0x7c0000200002296c00
def v845 : W := 0x600700200082286125
def v846 : W := 0x3ff000000801001ad
def v847 : W := 0x7c0700000010215826
def v848 : W := 0x3f8000000000002dc800
def v849 : W := 0x23803800000000234834
def v850 : W := 0x20623f00000000204024
def v851 : W := 0x3c0038000000003840ac
def v852 : W := 0x3f803800000000168098
def v853 : W := 0xe3fc0000000000214800
def v854 : W := 0xc39c0000004010831a12
def v855 : W := 0xc39c0000000001458c00
def v856 : W := 0xc3800000004001c68250
def v857 : W := 0xe3823800004000820210
def v858 : W := 0x33c03f800000000100088
def v859 : W := 0x31c01c0000000015480c8
def v860 : W := 0x31c0000002000034ca400
def v861 : W := 0x31c01c000200082182189
def v862 : W := 0x33c600000200002286000
def v863 : W := 0x3ff800000000001448000
def v864 : W := 0x3ffffff00004011f7dafe
def v865 : W := 0x3ffe3ff00204083fee3fd
def v866 : W := 0x3fffe3f00204013effe36
def v867 : W := 0x3fffff800204003ffeed8
def v868 : W := 0x1fc0000000000096c000000
def v869 : W := 0x3ffffff002000837dedad
def v870 : W := 0x11c00000700000918001026
def v871 : W := 0x1e0000007000009c0000125
def v872 : W := 0xe0000003812012600120098
def v873 : W := 0xe0000003802002d08020034
def v874 : W := 0xe0000000012012f48000000
def v875 : W := 0x1fc000007000000b4001103
def v876 : W := 0xe0000003810010b401000ac
def v877 : W := 0x701c0000000000d034801242
def v878 : W := 0x70000000000200f400820250
def v879 : W := 0xf0000023f00000900000024
def v880 : W := 0x701c00000002006418821212
def v881 : W := 0x180e00001c0000090a4000141
def v882 : W := 0x7f1c00000002002d08000000
def v883 : W := 0x7e0000023802006400820210
def v884 : W := 0x711c00020700004010801202
def v885 : W := 0x180000001c0100192001000c8
def v886 : W := 0x7f1ce3fe3f02006d18a35a36
def v887 : W := 0x180e000000010019264000000
def v888 : W := 0x18e000003f810010200100088
def v889 : W := 0x181e00003c700000080000101
def v890 : W := 0x180e00001c0100102c0100189
def v891 : W := 0x18fe000000010010b40000000
def v892 : W := 0x18fe33c63ff10210bc23861ad
def v893 : W := 0x1f0000003c00000d000800240
def v894 : W := 0x701c0000000200b42c000000
def v895 : W := 0x1fe000000001201b600000000
def v896 : W := 0x1fe03ff83f81201f601d682d8
def v897 : W := 0x1ffe00003ff1201ffc09203fd
def v898 : W := 0x40010000600720400900204024
def v899 : W := 0x1fffc0003ff0200fdbc821377
def v900 : W := 0x1fffc0003f81201ff6c9202d8
def v901 : W := 0x1fffc0003c71201fffc801343
def v902 : W := 0x1fffc0003ff1001dbf49013ef
def v903 : W := 0x1fffc0003ff1201bfec1001ad
def v904 : W := 0x6001c001c0001040018011802
def v905 : W := 0x6001c000000010e002c000000
def v906 : W := 0x60000001c00010e0000010c00
def v907 : W := 0x6001c001c00000a0034001402
def v908 : W := 0x3800e0000000081a0064000000
def v909 : W := 0x3800e0000000002a00a6002501
def v910 : W := 0x380000000000083a0002082400
def v911 : W := 0x3800e0000000083000c2082101
def v912 : W := 0x46011c00000021440908000000
def v913 : W := 0x460000007c0021440000214800
def v914 : W := 0x40010000620700000000000000
def v915 : W := 0x46011c007c0700000010001002
def v916 : W := 0x467f1c007e3f23446d18a35a36
def v917 : W := 0x46011ce3fe3f21444918a35a36
def v918 : W := 0x7801e000000028500940000000
def v919 : W := 0x78000000600028700002286000
def v920 : W := 0x7801e000600700200082002101
def v921 : W := 0x1fffc00023f1201ff7c821236
def v922 : W := 0x7801e33c63ff287009c23861ad
def v923 : W := 0x7e0000007c00002a0002002400
def v924 : W := 0x7e0000000000295e0000000000
def v925 : W := 0x7e0003fffc00297e00036dec00
def v926 : W := 0x7e011c007c07297e091a297c26
def v927 : W := 0x7e01fc007c07216e09be217d27
def v928 : W := 0x7e01fc007c07295e097c215826
def v929 : W := 0x7e01fc007c07287a09f6287527
def v930 : W := 0x7e01fc007c07297e09fe003503
def v931 : W := 0x7e01fc007c07297e00b6297d03
def v932 : W := 0x1c0000001c00000c9000000c8000
def v933 : W := 0x380000000000007842408000000
def v934 : W := 0x380000003800006802400068010
def v935 : W := 0x380000003800005840000058800
def v936 : W := 0x380000003800003042408030810
def v937 : W := 0x1c0000000000001c910240000000
def v938 : W := 0x2040000020600020400000204000
def v939 : W := 0x20000e0020003820400900204024
def v940 : W := 0x1c0000001c000018110240180088
def v941 : W := 0x1c0000001c000014810200148088
def v942 : W := 0x20000e0020023800000000000000
def v943 : W := 0x20400f0000000020400900000000
def v944 : W := 0x7e01fc006007297e09ee286125
def v945 : W := 0x2380000023800021440000214800
def v946 : W := 0x20460f1c207e3f21440918215826
def v947 : W := 0x20780fe020623f287009c2286125
def v948 : W := 0x23800e0023803802002400020010
def v949 : W := 0x23800e0000000023442d08000000
def v950 : W := 0x3c000e0000000038510b40000000
def v951 : W := 0x23c60f1c23fc3f23442d18235836
def v952 : W := 0x23c00f0023e23f23442d08234834
def v953 : W := 0x23807f1c23823f23446d18a35a36
def v954 : W := 0x3c0000003c000028500000284000
def v955 : W := 0x3c000e003c003810010200100088
def v956 : W := 0x3c018fe03c03ff38510bc03841ad
def v957 : W := 0x3f8000000000002dd40000000000
def v958 : W := 0x3c780fe03c603f38710bc23861ad
def v959 : W := 0x3c400f003c623f38510b403840ac
def v960 : W := 0x3f8000003f800004800000048000
def v961 : W := 0x3f800e0000000016812600000000
def v962 : W := 0x3f800e003f80382fd42d082fc834
def v963 : W := 0x3f800e003f80383fd526003fc898
def v964 : W := 0x3f800e003f80383ed12f403ec0bc
def v965 : W := 0x3ffe0ffc0000003fdf2f6c000000
def v966 : W := 0x3f81fffc0000003fd5bf6c000000
def v967 : W := 0x3f81fe003f83f81681f6009682d8
def v968 : W := 0x3ffe00003ffc002dfe00022dec00
def v969 : W := 0x40060000c01c00c00a0001400400
def v970 : W := 0x40007000c0020000004000800200
def v971 : W := 0x40007000c00000c000d001c00240
def v972 : W := 0x4006701cc01c0000004010801202
def v973 : W := 0x40467f1cc07e3f02006d18821236
def v974 : W := 0x40460000c07c0000000000000000
def v975 : W := 0x4007f1fcc01fc7c00ad0b5c01743
def v976 : W := 0x4046711ce3fe3f00004010a35a36
def v977 : W := 0x4046711cc07e07c00ad035c01642
def v978 : W := 0x43807000000000c680b400000000
def v979 : W := 0x43800000c38000c4800001448000
def v980 : W := 0x43807000c3800002006400820210
def v981 : W := 0x43860000c39c0001040000010800
def v982 : W := 0x4381fe00c383f8d681f601d682d8
def v983 : W := 0x43807003ff83f8c680f401d682d8
def v984 : W := 0x43860000000000c58e0000000000
def v985 : W := 0x43867000c39c00c78ef401c78e50
def v986 : W := 0x4386701c00000003042408000000
def v987 : W := 0x4386701cc38000c78ef42dc68250
def v988 : W := 0x4386701cc01c00c78ef43dc01642
def v989 : W := 0x4386701cc39c00c784f419c79a52
def v990 : W := 0x4386701cc39c00c30ef43dc31e52
def v991 : W := 0x4386701cc39c00c58ed035c59e42
def v992 : W := 0x43867f1cc39e3f03046d18831a36
def v993 : W := 0x4386701cc39c00c78ef43c831a12
def v994 : W := 0x4386701cc39c00c78e6419c79e12
def v995 : W := 0x4386701ce3fe3f03046418a35a36
def v996 : W := 0x43c6711cc3fc0723446d18a35a36
def v997 : W := 0x4387fffc000000d78fbf6c000000
def v998 : W := 0x43c6711cc3fe0703046418831a12
def v999 : W := 0x6381fe00e383f81201f6009202d8
def v1000 : W := 0x63800000e3800000000000000000
def v1001 : W := 0x60467f1ce07e3f20404910a05226
def v1002 : W := 0x63807e0000000002002400000000
def v1003 : W := 0x63807e00e3823823446d08a34a34
def v1004 : W := 0x63807e03ff83f802006401d682d8
def v1005 : W := 0x63807e00e3fe3f02006410a35a36
def v1006 : W := 0x63807e00e38238c680f401c68250
def v1007 : W := 0x63807f1ce3823f02006d18821236
def v1008 : W := 0x63c07f00e3e23f22406d00a24234
def v1009 : W := 0x63867e1ce39e3803046418831a12
def v1010 : W := 0x63867e1ce39c3823446d18a35a36
def v1011 : W := 0x63c6000000000021440000000000
def v1012 : W := 0x43fe0000c3fc00edfe00036dec00
def v1013 : W := 0x63c60e00e3fc3823442d08234834
def v1014 : W := 0x63c6011ce3fc0721440918215826
def v1015 : W := 0x63c67e00e3fe3823446400a34a10
def v1016 : W := 0x63c6711ce3fe0721444010a15a02
def v1017 : W := 0x63c67f1c007c0723442d18215826
def v1018 : W := 0x63c67f1c00023f23446d18821236
def v1019 : W := 0x63c67f1c000000e7cebd2c000000
def v1020 : W := 0x63c67f1ce3fe3fe7c4fd19e7da76
def v1021 : W := 0x63c67f1ce3823823446d08820210
def v1022 : W := 0x63c67f1cc39c0023446d18831a12
def v1023 : W := 0x63c67f1cc07e0723446d18801202
def v1024 : W := 0x63c67f1ce3fe3fe34efd3de35e76
def v1025 : W := 0x63c67f1fffffff23446d19f7dafe
def v1026 : W := 0x63c67f1ce3fe3fe7cefd3ca35a36
def v1027 : W := 0x63c67f1ce3fe3fe7ce6d19e7de36
def v1028 : W := 0x63c67f1ffffe3f23646d1beffe36
def v1029 : W := 0x63c7fffc0000003345bf6c000000
def v1030 : W := 0x63c7fffce3fe3f3345ff7ca35a36
def v1031 : W := 0x7fc67f1ce3fe3f3fd56f58a35a36
def v1032 : W := 0x7f807e00ff8038d681f601d682d8
def v1033 : W := 0x63fe7f1ce3fe3f2b7e6d1aab7e36
def v1034 : W := 0x63fe0000e3fc00297e0002296c00
def v1035 : W := 0x63fe7ffce3fe3f236e6dbea37f37
def v1036 : W := 0x7f867e1c000000ffdfbf6c000000
def v1037 : W := 0x7f807e00ff823816816600968298
def v1038 : W := 0x7fc67f1c0000003fd52f48000000
def v1039 : W := 0x800180030003c000000000000000
def v1040 : W := 0x7fc67f1cfffe3f37c56f18b7dabe
def v1041 : W := 0x800180030001c0c0009001400040
def v1042 : W := 0x80380003000000c02a0003402400
def v1043 : W := 0x803980e30001c000200082002101
def v1044 : W := 0x8078000300600000200002002000
def v1045 : W := 0x63c7fffce3ffff2344fdbca35b77
def v1046 : W := 0x807981e33c63ff002000823861ad
def v1047 : W := 0x807981e30063c7c02a90a7402541
def v1048 : W := 0x807981e30063c7287009c2286125
def v1049 : W := 0x9c018000000000d4819200000000
def v1050 : W := 0x9c0000031c0000c4800001448000
def v1051 : W := 0x9c0180031c01c010010200100088
def v1052 : W := 0x9c3980e000000018110240000000
def v1053 : W := 0x9c380000000000cc9a0000000000
def v1054 : W := 0x9c01fe031c03f8d681f601d682d8
def v1055 : W := 0x9c380003fffc00ccba00036dec00
def v1056 : W := 0x9c3980031c01c0dcbb92035ca4c8
def v1057 : W := 0x9c3980e30001c0dcbb92e7402541
def v1058 : W := 0x9c3980e31c0000dcbb92674ca400
def v1059 : W := 0x9c3980e31c01c0dcb192c35ca1c9
def v1060 : W := 0x9c3980e31c01c0d83b92e75825c9
def v1061 : W := 0x9c3980e33c63ff183102c23861ad
def v1062 : W := 0x9c3980e31c01c0dcbb92e6182189
def v1063 : W := 0x9c3980e31c01c0dcbb02c35ca589
def v1064 : W := 0x9c7e00031c7c00edfe00036dec00
def v1065 : W := 0x9c7981e31c61c738710bc23861ad
def v1066 : W := 0x9c7981e31c63c7183102c2182189
def v1067 : W := 0xbc0000033c000000000000000000
def v1068 : W := 0xa0798fe32063ff20600982206125
def v1069 : W := 0x9c7f81fc000000fddf9b6c000000
def v1070 : W := 0xbc018e0000000010010200000000
def v1071 : W := 0xbc018e033c03f838510b403840ac
def v1072 : W := 0xbc018e033c03f8d48192015480c8
def v1073 : W := 0xbc398ee33c03f8183102c2182189
def v1074 : W := 0xbc01fe033c03f81201f6009202d8
def v1075 : W := 0xbc018fe33c03ff10010bc01001ad
def v1076 : W := 0xbc398ee33c01f838710bc23861ad
def v1077 : W := 0xbc78000000000028500000000000
def v1078 : W := 0xbc418f033c63ff30410b003040ac
def v1079 : W := 0xbc798fe00003ff38510bc01001ad
def v1080 : W := 0xbc7980e33c61c0387102c2386189
def v1081 : W := 0xbc7800033c63ff287000823861ad
def v1082 : W := 0xbc7800033c6000ecfa00036ce400
def v1083 : W := 0xbc780e033c603838710b423860ac
def v1084 : W := 0xbc780003fffc00287000036dec00
def v1085 : W := 0xbc798e033c63f838710202386088
def v1086 : W := 0xbc798fe0000000fcdb9b64000000
def v1087 : W := 0xbc798fe31c01c038710bc2182189
def v1088 : W := 0xbc798fe000600738710bc2286125
def v1089 : W := 0xbc798fe30063c738710bc2002101
def v1090 : W := 0xbc798fe33c600038710b42286000
def v1091 : W := 0xbc798fe33c63fffcfb9be63861ad
def v1092 : W := 0xbc798fe33c63fffcf19bc37ce1ed
def v1093 : W := 0xbc798fe33c63fff87b9be77865ed
def v1094 : W := 0xbc798fe33c63fffcfb0bc37ce5ad
def v1095 : W := 0xbc798fe3ffffff38710bc37dedad
def v1096 : W := 0xbc798fe3ffe3ff38714bc3fee3fd
def v1097 : W := 0xbff98fe33c63ff3ff52fca3861ad
def v1098 : W := 0xbc7f8fff3c7fff387b0bf63875af
def v1099 : W := 0xbc79ffff3c63ff3871dbf6b873ef
def v1100 : W := 0xbc7f8ffc000000395f0b6c000000
def v1101 : W := 0xbc7e00033c7c00297e0002296c00
def v1102 : W := 0xbc7f8fff3c63ff397f0bee3861ad
def v1103 : W := 0xbff800033fe0002df400022de800
def v1104 : W := 0xbfb98ee0000000ffdfbf6c000000
def v1105 : W := 0xbfb800033f8000edfe00036dec00
def v1106 : W := 0xbff98fe00000003fd52f48000000
def v1107 : W := 0xbff98fe33fe3ff3df50bc23de9ad
def v1108 : W := 0xc0000003c00000c0000001400000
def v1109 : W := 0xc001fe03c003f8d201f601d202d8
def v1110 : W := 0xc001f003ff83f8c000d001d682d8
def v1111 : W := 0xc001f1ffc003c7c000d0b5c01343
def v1112 : W := 0xc039f0e3c003c0c02ad0a7c02741
def v1113 : W := 0xc03ff0ffc01dc0c02ad0b7c03743
def v1114 : W := 0xbc79ffe33c63ff3a71ffc2ba63fd
def v1115 : W := 0xc07e0003c07c00e97e0003696c00
def v1116 : W := 0xc079f1e3c063c7c020d083c02341
def v1117 : W := 0xc07e711fc07e07c02a4013c03602
def v1118 : W := 0xc07e01ffc07c07c02a00b7403503
def v1119 : W := 0xc07e0003fffc00c02a00036dec00
def v1120 : W := 0xc07e701fc07c00c02ad037c03642
def v1121 : W := 0xc07ff003c07fc0c02ad003c02640
def v1122 : W := 0xc07ff1ffc07fc7e97ed0b7e97f43
def v1123 : W := 0xc07ff1ffc07fc7e87ad9f7e87767
def v1124 : W := 0xc07ff1ffc07fc7e16ed9bfe17f67
def v1125 : W := 0xc07fffffc07fffc22afdbfc23777
def v1126 : W := 0xc07fffffc07fffd02bdbf7d037ef
def v1127 : W := 0xdc7e0003dc7c00ccba00034ca400
def v1128 : W := 0xc3fe0003c3fc00c5ae000345ac00
def v1129 : W := 0xc381f003c383c0c680f401c68250
def v1130 : W := 0xc3fff1ffc3ffc7c5aed0b7c5bf43
def v1131 : W := 0xc3fff1ffc3ffc7c32ef4bfc33f53
def v1132 : W := 0xdc01f003dc03c0d481d201d482c8
def v1133 : W := 0xdf81f003df81c0d681f601d682d8
def v1134 : W := 0xdc7ff1ffdc7fc7d83bd2f7d837cb
def v1135 : W := 0xe3fe0003e3fc00e16e0003616c00
def v1136 : W := 0xe381fe03e383f8c200f401c20250
def v1137 : W := 0xe07fffffe07fffe06ad9b7e07767
def v1138 : W := 0xe3c7ff1fe3ffffe344fd19e35a76
def v1139 : W := 0xe3fff1ffe3ffc7e16ed0b7e17f43
def v1140 : W := 0xe3fe7f1fe3fe3fe36e6d1be37e36
def v1141 : W := 0xfc7e0003fc7c00e87a0003686400
def v1142 : W := 0xfc79ffe3fc63fff871dbc3f863ed
def v1143 : W := 0xfc01fe03fc03f8d001d201d002c8
def v1144 : W := 0xfc7f8fe3fc7ffff87b0bc37865ad
def v1145 : W := 0xff800000000000c4800000000000
def v1146 : W := 0xff807e03ff8238c6806401c68210
def v1147 : W := 0xff807003ff8000c680f401c68250
def v1148 : W := 0xff818003ff81c0d48192015480c8
def v1149 : W := 0xff81fe00000000ffd5bf48000000
def v1150 : W := 0xff81fe000003f8d681f6009202d8
def v1151 : W := 0xff81fe00e38238d681f600820210
def v1152 : W := 0xff81fe00c38000d681f601c68250
def v1153 : W := 0xfc7ff1fffc7fc7e87ad0b7e87743
def v1154 : W := 0xff81fe03ff83f8ffd5ff49d682d8
def v1155 : W := 0xff81fe03c003c0d681f601c00240
def v1156 : W := 0xff81fe03ff83f8fed1ff41fec2fc
def v1157 : W := 0xff81fe03ff83f8f7c5ff09f7cafc
def v1158 : W := 0xff81fe03ff83f8ffd5f601ffcad8
def v1159 : W := 0xff81fe03ffffffd681f611f7dafe
def v1160 : W := 0xff81fe03ffe3ffd6a1f683fee3fd
def v1161 : W := 0xff81ffffff83f8d681ff6dd682d8
def v1162 : W := 0xff81fffc000000d681bf6c000000
def v1163 : W := 0xff81ffe3ff83ffd681ffc1d683fd
def v1164 : W := 0xff87fe1c000000d78fb62c000000
def v1165 : W := 0xff87fe1fff83f8d78ff62dd682d8
def v1166 : W := 0xffb9fe03ff83f8debbf603dea6d8
def v1167 : W := 0xffb80003ff8000ccba00034ca400
def v1168 : W := 0xff87fe1fff9ff8d785f619d79ada
def v1169 : W := 0xffb9fee0000000de9bb664000000
def v1170 : W := 0xffc1ff03ffe3fff6c1ff01f6c2fc
def v1171 : W := 0xffb9fee3ff83f8deb1f6c3dea3d9
def v1172 : W := 0xffb9fee3ff83f8de9bf665d682d8
def v1173 : W := 0xfff9ffe33c63fffef1bfc23861ad
def v1174 : W := 0xffc7ff1fff83f8f7c5ff09d682d8
def v1175 : W := 0xffc7ff1ce3fe3ff7c5ff18a35a36
def v1176 : W := 0xfff9fe03ffe3f8fef1f603fee2d8
def v1177 : W := 0xfff80003ffe000ecf000036ce000
def v1178 : W := 0xfff9ffe0000000fed1bf40000000
def v1179 : W := 0xfff9ffe3ff83f8fed1ff41d682d8
def v1180 : W := 0xfffe0000007c00edfe0002296c00
def v1181 : W := 0xfffe0003c07c00edfe0003402400
def v1182 : W := 0xfffe00031c0000edfe00034ca400
def v1183 : W := 0xfffe00033c6000edfe0002286000
def v1184 : W := 0xfffe0003fffe3fedfe4013effe36
def v1185 : W := 0xfffe0003ffffffedfe00837dedad
def v1186 : W := 0xfffe0003fffff8edfe4003ffeed8
def v1187 : W := 0xfffe011ffffc07edfe091b6dfc26
def v1188 : W := 0xffc7ff1c000000f7c5bf08000000
def v1189 : W := 0xfffe7003fffc00effef403efee50
def v1190 : W := 0xfffe0e03fffc00ffff2f4b6dec00
def v1191 : W := 0xfffe01fffffc07edfe00b76dfd03
def v1192 : W := 0xfffe0e00000000ffdf2f48000000
def v1193 : W := 0xfffe0e03fffc38ffff26037fec98
def v1194 : W := 0xfffe0e03fffc38fdff0b437decac
def v1195 : W := 0xfffe0e03fffc38effe2d0b6fec34
def v1196 : W := 0xfffe711ffffe07edfe4013edfe02
def v1197 : W := 0xfffe701ffffc00effe641beffe12
def v1198 : W := 0xfffe701ffffc00edfed037edfe42
def v1199 : W := 0xfffe701c000000efdeb42c000000
def v1200 : W := 0xfffe701ffffc00effeb42f6dec00
def v1201 : W := 0xfffe7f1ce3fe3fefde6d18a35a36
def v1202 : W := 0xfffe7f1c000000efde2d08000000
def v1203 : W := 0xfffe7e03fffe38effe6403efee10
def v1204 : W := 0xfffe7f1ffffc00effe2d0b6dec00
def v1205 : W := 0xffff8fe33c63fffdff0bc23861ad
def v1206 : W := 0xffff80e0000000fddf9264000000
def v1207 : W := 0xffff8003fffdc0fdff92037decc8
def v1208 : W := 0xffff80e3fffc00fdff92676dec00
def v1209 : W := 0xffff80e3fffdc0fdff02c37ded89
def v1210 : W := 0xffff8fe0000000fddf0b40000000
def v1211 : W := 0xffff8fe3fffc00fdff0b436dec00
def v1212 : W := 0xfffff003ffffc0edfed003edee40
def v1213 : W := 0xfffffffc0003ffffdfbfec1001ad
def v1214 : W := 0xfffffe03ff83f8ffdff601d682d8
def v1215 : W := 0xfffffe00000000ffdfb600000000
def v1216 : W := 0xfffffe03fffc00ffffb6036dec00
def v1217 : W := 0xffffffe3ffffffffffffc3ffeffd
def v1218 : W := 0xffffff1fffffffffffff1bfffefe
def v1219 : W := 0xfffffffc0003c7ffdffffc801343
def v1220 : W := 0xfffffffc00023fffdfff7c821236
def v1221 : W := 0xfffffffc0003f8ffdfff6c9202d8
def v1222 : W := 0xfffffffcc01c00ffdfff7dc01642
def v1223 : W := 0xfffffffc007c07ffdfbf7c215826
def v1224 : W := 0xfffffffc007c00ffffbf6e296c00
def v1225 : W := 0xfffffffc006007ffffbfee286125
def v1226 : W := 0xfffffffc007c07ffffbffe003503
def v1227 : W := 0xfffffffce38238ffdfff6c820210
def v1228 : W := 0xfffffffcc38000ffdfff6dc68250
def v1229 : W := 0xfffffffcc07e07ffdfff7c801202
def v1230 : W := 0xfffffffcc39c00ffdfff7c831a12
def v1231 : W := 0xfffffffffffe3fffffff7feffe36
def v1232 : W := 0xffffffffc07c00ffffbf6f402400
def v1233 : W := 0xffffffff1c0000ffffbf6f4ca400
def v1234 : W := 0xffffffff0063c7ffffbfee002101
def v1235 : W := 0xffffffff1c01c0ffffbfee182189
def v1236 : W := 0xffffffff3c6000ffffbf6e286000
def v1237 : W := 0xffffffffc003c0ffdfff6dc00240
def v1238 : W := 0xffffffffe3ffffffffffffe37f77
def v1239 : W := 0xfffffffffc7ffffffffffff877ef
def v1240 : W := 0xffffffffffe3ffffffffeffee3fd
def v1241 : W := 0xffffffffffffffffdfff7df7dafe
def v1242 : W := 0xffffffffffffffeffefdbfefff77
def v1243 : W := 0xfffffffffffff8ffffff6fffeed8
def v1244 : W := 0xffffffffffffc7ffffffffedff43
def v1245 : W := 0xfffffffffffffffdffdbf7fdffef
def v1246 : W := 0xfffffffffffffffb7ffffffb7fff
def v1247 : W := 0xfffffffffffffff7efffbff7ffff
def v1248 : W := 0xfffffffffffffffefbfff7fef7ff
def v1249 : W := 0xfffffffffffffffffffffebb7bbf
def v1250 : W := 0xffffffffffffffffffbfef7dedad
def v1251 : W := 0xffffffffffffffffff6fdbffffbf
def v1252 : W := 0xfffffffffffffffff5ffdbfffbff
def v1253 : W := 0xfffffffffffffffffff6b7ffffdb
def v1254 : W := 0xffffffffffffffffffffffd6b7db
def v1255 : W := 0xffffffff0001c0ffffbfef402541

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (4007717088 * 2 ^ 32 + 4003514496) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_4ll : BinaryTree (List W) := (.node [v6,v2,v7,v3,v5] (.node [v8,v9,v1,v3,v4] (.node [v8,v10,v0,v2,v4] (.node [v8,v11,v0,v1,v4] (.node [v8,v12,v0,v1,v3] (.node [v8,v13,v0,v1,v2] .nil .nil) .nil) (.node [v8,v14,v0,v2,v3] .nil .nil)) (.node [v8,v15,v1,v2,v3] (.node [v8,v0,v1,v16,v17] (.node [v8,v0,v18,v3,v4] .nil .nil) .nil) (.node [v8,v19,v1,v2,v4] .nil .nil))) (.node [v20,v12,v0,v1,v3] (.node [v21,v9,v1,v3,v4] (.node [v22,v2,v7,v3,v4] (.node [v8,v2,v7,v3,v4] .nil .nil) .nil) (.node [v23,v0,v18,v3,v4] .nil .nil)) (.node [v24,v2,v7,v3,v5] (.node [v25,v11,v0,v1,v4] (.node [v26,v2,v7,v3,v4] .nil .nil) .nil) (.node [v27,v19,v1,v2,v5] .nil .nil)))) (.node [v13,v0,v1,v28,v2] (.node [v29,v0,v1,v2,v30] (.node [v31,v14,v0,v2,v5] (.node [v32,v0,v1,v2,v3] (.node [v33,v11,v0,v1,v5] .nil .nil) .nil) (.node [v34,v2,v7,v4,v5] .nil .nil)) (.node [v35,v13,v0,v1,v5] (.node [v29,v0,v1,v2,v36] (.node [v29,v0,v1,v2,v4] .nil .nil) .nil) (.node [v13,v37,v0,v1,v2] .nil .nil))) (.node [v38,v39,v3,v40,v5] (.node [v13,v0,v1,v41,v5] (.node [v13,v0,v1,v2,v42] (.node [v13,v0,v1,v2,v5] .nil .nil) .nil) (.node [v38,v39,v43,v4,v5] .nil .nil)) (.node [v44,v7,v3,v4,v5] (.node [v45,v46,v0,v1,v3] .nil .nil) (.node [v46,v47,v0,v1,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := (.node [v48,v0,v1,v2,v4] (.node [v11,v49,v1,v4,v5] (.node [v12,v0,v1,v3,v50] (.node [v12,v0,v1,v28,v3] (.node [v46,v0,v1,v4,v17] (.node [v46,v0,v1,v3,v16] .nil .nil) .nil) (.node [v12,v0,v1,v51,v3] .nil .nil)) (.node [v52,v0,v1,v2,v3] (.node [v12,v0,v1,v3,v53] (.node [v12,v0,v1,v3,v5] .nil .nil) .nil) (.node [v11,v54,v0,v4,v5] .nil .nil))) (.node [v11,v0,v1,v4,v55] (.node [v11,v0,v1,v56,v4] (.node [v11,v0,v1,v28,v4] (.node [v11,v0,v57,v4,v5] .nil .nil) .nil) (.node [v11,v0,v1,v58,v5] .nil .nil)) (.node [v11,v0,v1,v4,v59] (.node [v11,v0,v1,v4,v5] .nil .nil) (.node [v11,v60,v1,v4,v5] .nil .nil)))) (.node [v10,v0,v2,v4,v5] (.node [v14,v0,v2,v3,v5] (.node [v14,v0,v28,v2,v3] (.node [v14,v0,v61,v2,v3] (.node [v62,v0,v2,v3,v4] .nil .nil) .nil) (.node [v14,v0,v2,v63,v5] .nil .nil)) (.node [v10,v0,v28,v2,v4] (.node [v10,v64,v0,v2,v4] (.node [v14,v0,v2,v3,v65] .nil .nil) .nil) (.node [v10,v0,v2,v66,v5] .nil .nil))) (.node [v0,v18,v67,v3,v5] (.node [v49,v57,v68,v4,v5] (.node [v10,v0,v2,v69,v5] (.node [v10,v0,v2,v4,v70] .nil .nil) .nil) (.node [v0,v71,v2,v3,v5] .nil .nil)) (.node [v0,v18,v28,v3,v4] (.node [v0,v18,v72,v4,v5] .nil .nil) (.node [v0,v18,v73,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by decide +kernel
def tree_4l : BinaryTree (List W) := .node [v46,v0,v1,v3,v4] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rl : BinaryTree (List W) := (.node [v0,v1,v2,v4,v74] (.node [v0,v1,v2,v75,v4] (.node [v0,v76,v2,v3,v4] (.node [v0,v18,v3,v77,v5] (.node [v0,v18,v3,v4,v78] (.node [v0,v18,v3,v4,v5] .nil .nil) .nil) (.node [v0,v18,v79,v4,v5] .nil .nil)) (.node [v0,v1,v80,v4,v81] (.node [v0,v1,v82,v3,v83] (.node [v0,v84,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v85,v4,v81] .nil .nil))) (.node [v0,v1,v2,v3,v86] (.node [v0,v1,v2,v3,v87] (.node [v0,v1,v2,v3,v88] (.node [v0,v1,v2,v3,v89] .nil .nil) .nil) (.node [v0,v1,v2,v3,v90] .nil .nil)) (.node [v0,v1,v2,v91,v16] (.node [v0,v1,v2,v92,v16] .nil .nil) (.node [v0,v1,v2,v4,v93] .nil .nil)))) (.node [v0,v1,v16,v94,v17] (.node [v0,v1,v2,v95,v96] (.node [v0,v1,v2,v97,v17] (.node [v0,v1,v2,v98,v17] (.node [v0,v1,v2,v4,v99] .nil .nil) .nil) (.node [v0,v1,v2,v100,v17] .nil .nil)) (.node [v0,v1,v3,v41,v65] (.node [v0,v1,v2,v16,v17] (.node [v0,v1,v2,v16,v101] .nil .nil) .nil) (.node [v0,v1,v3,v41,v102] .nil .nil))) (.node [v103,v19,v1,v2,v4] (.node [v0,v3,v104,v41,v5] (.node [v0,v2,v105,v4,v17] (.node [v0,v1,v41,v96,v42] .nil .nil) .nil) (.node [v106,v1,v2,v3,v4] .nil .nil)) (.node [v107,v2,v3,v104,v5] (.node [v108,v9,v1,v3,v5] .nil .nil) (.node [v15,v109,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := (.node [v1,v2,v110,v3,v16] (.node [v111,v1,v2,v3,v4] (.node [v112,v1,v2,v3,v4] (.node [v15,v1,v2,v3,v102] (.node [v15,v1,v2,v3,v5] (.node [v15,v1,v28,v2,v3] .nil .nil) .nil) (.node [v15,v2,v3,v104,v5] .nil .nil)) (.node [v19,v1,v2,v4,v5] (.node [v19,v1,v2,v113,v5] (.node [v19,v1,v28,v2,v4] .nil .nil) .nil) (.node [v19,v1,v2,v4,v114] .nil .nil))) (.node [v9,v1,v3,v4,v5] (.node [v9,v1,v115,v3,v4] (.node [v9,v1,v28,v3,v4] (.node [v9,v1,v116,v4,v5] .nil .nil) .nil) (.node [v9,v1,v117,v3,v4] .nil .nil)) (.node [v9,v1,v3,v118,v5] (.node [v9,v1,v3,v4,v119] .nil .nil) (.node [v9,v1,v120,v4,v5] .nil .nil)))) (.node [v2,v7,v3,v4,v5] (.node [v2,v121,v7,v3,v4] (.node [v2,v122,v7,v3,v5] (.node [v39,v7,v3,v4,v5] (.node [v28,v2,v7,v3,v4] .nil .nil) .nil) (.node [v2,v123,v7,v3,v5] .nil .nil)) (.node [v2,v7,v3,v40,v5] (.node [v2,v7,v43,v4,v5] (.node [v2,v124,v7,v3,v4] .nil .nil) .nil) (.node [v2,v7,v3,v4,v125] .nil .nil))) (.node [v2,v126,v105,v3,v4] (.node [v2,v127,v3,v4,v128] (.node [v2,v7,v3,v129,v5] (.node [v2,v7,v3,v4,v130] .nil .nil) .nil) (.node [v2,v110,v131,v3,v4] .nil .nil)) (.node [v2,v3,v129,v130,v128] (.node [v2,v3,v132,v104,v5] .nil .nil) (.node [v2,v3,v133,v104,v102] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by decide +kernel
def tree_4r : BinaryTree (List W) := .node [v15,v134,v1,v2,v3] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v0,v18,v135,v3,v4] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lllll : BinaryTree (List W) := (.node [v136,v137,v0,v2,v3,v4] (.node [v138,v139,v1,v2,v3,v4] (.node [v140,v0,v1,v2,v3,v4] (.node [v141,v35,v0,v1,v3,v4] (.node [v142,v0,v1,v2,v143,v4] (.node [v144,v0,v1,v2,v3,v145] .nil .nil) .nil) (.node [v146,v0,v147,v2,v3,v4] (.node [v141,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v138,v0,v1,v2,v4,v17] (.node [v148,v0,v1,v2,v3,v4] (.node [v149,v150,v1,v2,v3,v4] .nil .nil) .nil) (.node [v138,v150,v1,v2,v3,v4] .nil .nil))) (.node [v151,v0,v1,v2,v3,v4] (.node [v138,v152,v1,v2,v3,v4] (.node [v138,v112,v1,v2,v3,v4] (.node [v138,v153,v1,v2,v3,v4] .nil .nil) .nil) (.node [v154,v0,v1,v2,v3,v4] .nil .nil)) (.node [v155,v0,v156,v2,v3,v4] (.node [v157,v0,v1,v2,v3,v4] (.node [v158,v159,v1,v2,v3,v4] .nil .nil) .nil) (.node [v160,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v161,v0,v1,v39,v3,v4] (.node [v162,v0,v1,v2,v3,v4] (.node [v136,v0,v1,v2,v3,v16] (.node [v136,v62,v0,v2,v3,v4] (.node [v136,v163,v0,v2,v3,v4] .nil .nil) .nil) (.node [v136,v0,v164,v2,v3,v4] (.node [v136,v0,v156,v2,v3,v4] .nil .nil) .nil)) (.node [v165,v0,v1,v2,v3,v4] (.node [v166,v0,v1,v2,v167,v4] (.node [v168,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v169,v0,v1,v2,v3,v170] .nil .nil))) (.node [v8,v171,v172,v0,v1,v2] (.node [v8,v173,v174,v0,v2,v3] (.node [v8,v175,v176,v1,v2,v3] (.node [v161,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v8,v177,v178,v0,v1,v3] .nil .nil)) (.node [v8,v6,v0,v1,v2,v3] (.node [v8,v27,v0,v1,v2,v3] (.node [v8,v179,v0,v1,v2,v3] .nil .nil) .nil) (.node [v8,v33,v0,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := (.node [v8,v180,v181,v2,v3,v4] (.node [v8,v182,v0,v1,v3,v4] (.node [v8,v38,v2,v3,v4,v128] (.node [v8,v183,v184,v0,v1,v4] (.node [v8,v31,v0,v1,v2,v4] (.node [v8,v185,v186,v0,v2,v4] .nil .nil) .nil) (.node [v8,v35,v0,v1,v3,v4] (.node [v8,v34,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v8,v45,v0,v1,v28,v3] (.node [v8,v187,v188,v0,v3,v4] (.node [v8,v189,v190,v1,v3,v4] .nil .nil) .nil) (.node [v8,v45,v0,v1,v2,v3] .nil .nil))) (.node [v8,v191,v0,v1,v3,v4] (.node [v8,v192,v0,v1,v3,v4] (.node [v8,v193,v0,v1,v3,v4] (.node [v8,v194,v0,v1,v3,v4] .nil .nil) .nil) (.node [v8,v44,v0,v1,v3,v4] .nil .nil)) (.node [v8,v47,v0,v1,v2,v4] (.node [v8,v47,v0,v1,v28,v4] (.node [v8,v46,v0,v1,v3,v4] .nil .nil) .nil) (.node [v8,v195,v1,v196,v3,v4] .nil .nil)))) (.node [v8,v0,v197,v2,v3,v198] (.node [v8,v0,v67,v1,v2,v3] (.node [v8,v199,v1,v2,v3,v133] (.node [v8,v200,v1,v2,v201,v4] (.node [v8,v54,v0,v2,v3,v4] .nil .nil) .nil) (.node [v8,v49,v1,v2,v3,v4] .nil .nil)) (.node [v8,v0,v109,v2,v3,v4] (.node [v8,v0,v202,v203,v3,v4] (.node [v8,v0,v108,v1,v2,v3] .nil .nil) .nil) (.node [v8,v0,v204,v2,v205,v4] .nil .nil))) (.node [v8,v0,v1,v206,v3,v83] (.node [v8,v0,v1,v72,v2,v4] (.node [v8,v0,v1,v116,v2,v4] (.node [v8,v0,v57,v2,v3,v4] .nil .nil) .nil) (.node [v8,v0,v1,v68,v4,v81] .nil .nil)) (.node [v8,v0,v1,v28,v4,v17] (.node [v8,v0,v1,v28,v3,v16] (.node [v8,v0,v1,v28,v3,v4] .nil .nil) .nil) (.node [v8,v0,v1,v207,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v8,v208,v209,v1,v2,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrl : BinaryTree (List W) := (.node [v8,v0,v1,v2,v3,v58] (.node [v8,v0,v1,v2,v30,v3] (.node [v8,v0,v1,v210,v3,v4] (.node [v8,v0,v1,v211,v3,v4] (.node [v8,v0,v1,v212,v3,v4] (.node [v8,v0,v1,v213,v3,v4] .nil .nil) .nil) (.node [v8,v0,v1,v214,v3,v4] (.node [v8,v0,v1,v215,v3,v4] .nil .nil) .nil)) (.node [v8,v0,v1,v2,v216,v96] (.node [v8,v0,v1,v2,v123,v3] (.node [v8,v0,v1,v39,v3,v4] .nil .nil) .nil) (.node [v8,v0,v1,v2,v217,v3] .nil .nil))) (.node [v8,v0,v1,v2,v3,v66] (.node [v8,v0,v1,v2,v218,v4] (.node [v8,v0,v1,v2,v219,v4] (.node [v8,v0,v1,v2,v63,v4] .nil .nil) .nil) (.node [v8,v0,v1,v2,v43,v4] .nil .nil)) (.node [v8,v0,v1,v2,v3,v220] (.node [v8,v0,v1,v2,v3,v221] (.node [v8,v0,v1,v2,v3,v113] .nil .nil) .nil) (.node [v8,v0,v1,v2,v3,v40] .nil .nil)))) (.node [v8,v0,v1,v2,v222,v4] (.node [v8,v0,v1,v2,v3,v36] (.node [v8,v0,v1,v2,v3,v223] (.node [v8,v0,v1,v2,v3,v224] (.node [v8,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v8,v0,v1,v2,v3,v69] .nil .nil)) (.node [v8,v0,v1,v2,v3,v77] (.node [v8,v0,v1,v2,v3,v118] (.node [v8,v0,v1,v2,v3,v129] .nil .nil) .nil) (.node [v8,v0,v1,v2,v3,v16] .nil .nil))) (.node [v8,v0,v1,v225,v3,v4] (.node [v8,v0,v1,v2,v120,v4] (.node [v8,v0,v1,v2,v79,v4] (.node [v8,v0,v1,v2,v226,v4] .nil .nil) .nil) (.node [v8,v0,v1,v2,v4,v17] .nil .nil)) (.node [v8,v0,v1,v227,v3,v4] (.node [v8,v0,v1,v228,v3,v4] (.node [v8,v0,v1,v229,v3,v4] .nil .nil) .nil) (.node [v8,v0,v1,v3,v4,v41] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := (.node [v230,v0,v1,v2,v3,v4] (.node [v231,v0,v1,v2,v3,v4] (.node [v232,v0,v1,v2,v3,v4] (.node [v233,v0,v1,v2,v3,v4] (.node [v234,v0,v1,v2,v3,v4] (.node [v8,v60,v1,v2,v3,v4] .nil .nil) .nil) (.node [v235,v0,v1,v2,v3,v4] (.node [v236,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v237,v0,v1,v2,v3,v4] (.node [v238,v0,v1,v2,v3,v4] (.node [v239,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v240,v0,v1,v2,v3,v4] .nil .nil))) (.node [v241,v0,v1,v2,v3,v4] (.node [v242,v0,v1,v2,v3,v4] (.node [v243,v0,v1,v2,v3,v4] (.node [v244,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v245,v0,v1,v2,v3,v4] .nil .nil)) (.node [v21,v195,v1,v196,v3,v4] (.node [v246,v0,v1,v2,v3,v4] (.node [v247,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v21,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v248,v0,v1,v2,v167,v4] (.node [v248,v249,v0,v1,v2,v30] (.node [v23,v0,v202,v203,v3,v4] (.node [v250,v0,v1,v2,v3,v4] (.node [v251,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v0,v1,v2,v3,v4] .nil .nil)) (.node [v248,v29,v0,v1,v2,v4] (.node [v248,v249,v0,v1,v2,v36] (.node [v248,v249,v0,v1,v2,v4] .nil .nil) .nil) (.node [v248,v0,v1,v56,v2,v4] .nil .nil))) (.node [v252,v37,v0,v1,v2,v3] (.node [v252,v253,v0,v1,v2,v3] (.node [v248,v0,v1,v2,v4,v17] (.node [v248,v0,v1,v2,v4,v55] .nil .nil) .nil) (.node [v252,v32,v0,v1,v2,v3] .nil .nil)) (.node [v252,v0,v1,v2,v3,v50] (.node [v252,v0,v1,v2,v3,v170] (.node [v252,v0,v1,v2,v51,v3] .nil .nil) .nil) (.node [v252,v0,v1,v2,v3,v16] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v8,v0,v2,v3,v4,v104] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v8,v0,v1,v254,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrll : BinaryTree (List W) := (.node [v255,v0,v1,v2,v3,v4] (.node [v26,v0,v1,v2,v3,v40] (.node [v26,v34,v0,v1,v2,v4] (.node [v20,v0,v1,v206,v3,v83] (.node [v256,v0,v1,v3,v4,v41] (.node [v256,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v26,v6,v0,v1,v2,v3] (.node [v20,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v26,v0,v1,v39,v3,v4] (.node [v26,v44,v0,v1,v3,v4] (.node [v26,v38,v2,v3,v4,v128] .nil .nil) .nil) (.node [v26,v0,v1,v2,v43,v4] .nil .nil))) (.node [v25,v0,v57,v2,v3,v4] (.node [v25,v54,v0,v2,v3,v4] (.node [v25,v33,v0,v1,v2,v3] (.node [v26,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v25,v49,v1,v2,v3,v4] .nil .nil)) (.node [v25,v0,v1,v2,v3,v4] (.node [v25,v0,v1,v2,v3,v58] (.node [v25,v0,v1,v68,v4,v81] .nil .nil) .nil) (.node [v25,v60,v1,v2,v3,v4] .nil .nil)))) (.node [v175,v257,v1,v2,v3,v5] (.node [v258,v0,v1,v2,v3,v4] (.node [v259,v0,v1,v2,v3,v4] (.node [v260,v0,v1,v2,v3,v4] (.node [v261,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v262,v0,v1,v2,v3,v4] .nil .nil)) (.node [v175,v0,v1,v3,v41,v5] (.node [v263,v0,v1,v2,v3,v4] (.node [v264,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v175,v265,v1,v2,v3,v5] .nil .nil))) (.node [v266,v0,v1,v2,v3,v5] (.node [v175,v15,v1,v2,v3,v5] (.node [v175,v176,v1,v2,v3,v5] (.node [v175,v176,v1,v28,v2,v3] .nil .nil) .nil) (.node [v175,v267,v1,v2,v3,v5] .nil .nil)) (.node [v173,v174,v0,v28,v2,v3] (.node [v173,v174,v0,v61,v2,v3] (.node [v268,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v173,v174,v0,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := (.node [v171,v269,v0,v1,v2,v5] (.node [v177,v178,v0,v1,v3,v53] (.node [v270,v45,v0,v1,v2,v3] (.node [v173,v0,v271,v2,v3,v5] (.node [v173,v272,v0,v2,v3,v5] (.node [v173,v14,v0,v2,v3,v5] .nil .nil) .nil) (.node [v173,v0,v2,v3,v104,v5] (.node [v173,v0,v2,v3,v40,v5] .nil .nil) .nil)) (.node [v177,v178,v0,v1,v51,v3] (.node [v177,v178,v0,v1,v28,v3] (.node [v270,v0,v1,v2,v4,v17] .nil .nil) .nil) (.node [v177,v178,v0,v1,v3,v5] .nil .nil))) (.node [v177,v0,v1,v3,v41,v5] (.node [v177,v0,v1,v273,v3,v5] (.node [v177,v0,v1,v274,v3,v5] (.node [v177,v12,v0,v1,v3,v5] .nil .nil) .nil) (.node [v177,v0,v1,v3,v58,v5] .nil .nil)) (.node [v171,v172,v0,v1,v2,v5] (.node [v171,v172,v0,v1,v28,v2] (.node [v275,v0,v1,v28,v3,v4] .nil .nil) .nil) (.node [v171,v31,v0,v1,v2,v5] .nil .nil)))) (.node [v276,v0,v1,v2,v3,v5] (.node [v171,v0,v1,v2,v277,v5] (.node [v171,v0,v1,v2,v3,v102] (.node [v171,v0,v1,v2,v3,v65] (.node [v171,v13,v0,v1,v2,v5] .nil .nil) .nil) (.node [v171,v0,v1,v2,v278,v5] .nil .nil)) (.node [v179,v0,v1,v2,v3,v5] (.node [v279,v0,v1,v2,v3,v5] (.node [v171,v0,v2,v3,v104,v5] .nil .nil) .nil) (.node [v280,v0,v1,v2,v3,v5] .nil .nil))) (.node [v27,v200,v1,v2,v201,v5] (.node [v281,v0,v1,v2,v3,v5] (.node [v282,v0,v1,v2,v3,v5] (.node [v276,v0,v1,v2,v79,v5] .nil .nil) .nil) (.node [v281,v0,v1,v2,v120,v5] .nil .nil)) (.node [v253,v32,v0,v1,v2,v3] (.node [v27,v0,v1,v2,v3,v5] (.node [v27,v0,v1,v28,v2,v3] .nil .nil) .nil) (.node [v253,v45,v0,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v173,v174,v0,v2,v3,v65] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrl : BinaryTree (List W) := (.node [v283,v0,v1,v2,v3,v5] (.node [v6,v0,v1,v2,v3,v5] (.node [v6,v44,v0,v1,v3,v5] (.node [v253,v0,v1,v2,v4,v17] (.node [v253,v0,v1,v2,v30,v3] (.node [v253,v284,v0,v1,v2,v3] .nil .nil) .nil) (.node [v6,v38,v2,v3,v5,v128] (.node [v6,v34,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v6,v0,v1,v2,v43,v5] (.node [v6,v0,v1,v39,v3,v5] (.node [v6,v0,v1,v28,v2,v3] .nil .nil) .nil) (.node [v6,v0,v1,v2,v3,v125] .nil .nil))) (.node [v33,v0,v1,v28,v2,v3] (.node [v33,v0,v57,v2,v3,v5] (.node [v33,v49,v1,v2,v3,v5] (.node [v33,v54,v0,v2,v3,v5] .nil .nil) .nil) (.node [v33,v0,v1,v68,v5,v81] .nil .nil)) (.node [v33,v60,v1,v2,v3,v5] (.node [v33,v0,v1,v2,v3,v5] (.node [v33,v0,v1,v2,v3,v55] .nil .nil) .nil) (.node [v285,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v32,v0,v1,v2,v3,v286] (.node [v287,v0,v1,v2,v3,v5] (.node [v288,v0,v1,v2,v3,v5] (.node [v289,v0,v1,v2,v3,v5] (.node [v290,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v291,v0,v1,v2,v3,v5] .nil .nil)) (.node [v32,v0,v1,v2,v3,v4] (.node [v32,v0,v1,v2,v3,v292] (.node [v32,v0,v1,v2,v3] .nil .nil) .nil) (.node [v32,v0,v1,v2,v3,v5] .nil .nil))) (.node [v208,v293,v1,v2,v4,v5] (.node [v294,v0,v1,v2,v3,v4] (.node [v295,v0,v1,v2,v3,v4] (.node [v295,v0,v1,v2,v3,v113] .nil .nil) .nil) (.node [v208,v103,v209,v1,v2,v4] .nil .nil)) (.node [v208,v209,v1,v2,v4,v114] (.node [v208,v209,v1,v2,v4,v5] (.node [v208,v209,v1,v28,v2,v4] .nil .nil) .nil) (.node [v208,v19,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := (.node [v31,v0,v1,v28,v2,v4] (.node [v296,v0,v1,v2,v4,v5] (.node [v185,v49,v1,v2,v4,v5] (.node [v185,v186,v0,v2,v69,v5] (.node [v185,v186,v0,v2,v4,v5] (.node [v185,v186,v0,v2,v66,v5] .nil .nil) .nil) (.node [v185,v10,v0,v2,v4,v5] (.node [v185,v54,v0,v2,v4,v5] .nil .nil) .nil)) (.node [v185,v0,v297,v2,v4,v5] (.node [v185,v0,v1,v4,v41,v5] (.node [v185,v0,v1,v2,v58,v5] .nil .nil) .nil) (.node [v185,v0,v298,v2,v4,v5] .nil .nil))) (.node [v172,v13,v0,v1,v2,v5] (.node [v299,v0,v1,v2,v3,v66] (.node [v300,v174,v0,v2,v3,v5] (.node [v301,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v299,v0,v1,v2,v3,v4] .nil .nil)) (.node [v302,v0,v2,v4,v104,v5] (.node [v302,v0,v1,v2,v4,v5] (.node [v172,v0,v1,v2,v69,v5] .nil .nil) .nil) (.node [v31,v0,v197,v2,v198,v5] .nil .nil)))) (.node [v249,v0,v1,v2,v303,v4] (.node [v304,v0,v1,v2,v3,v16] (.node [v31,v0,v1,v2,v69,v5] (.node [v31,v0,v1,v2,v4,v5] (.node [v31,v0,v1,v2,v216,v5] .nil .nil) .nil) (.node [v304,v47,v0,v1,v2,v4] .nil .nil)) (.node [v249,v0,v305,v1,v2,v4] (.node [v249,v47,v0,v1,v2,v4] (.node [v249,v29,v0,v1,v2,v4] .nil .nil) .nil) (.node [v249,v0,v306,v1,v2,v4] .nil .nil))) (.node [v183,v184,v0,v1,v4,v59] (.node [v183,v184,v0,v1,v56,v4] (.node [v183,v184,v0,v1,v28,v4] (.node [v249,v0,v1,v2,v3,v16] .nil .nil) .nil) (.node [v183,v184,v0,v1,v4,v5] .nil .nil)) (.node [v34,v38,v2,v4,v5,v128] (.node [v183,v0,v1,v307,v4,v5] (.node [v183,v11,v0,v1,v4,v5] .nil .nil) .nil) (.node [v34,v44,v0,v1,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v185,v186,v0,v28,v2,v4] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v253,v308,v0,v1,v2,v3] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v252,v0,v1,v3,v41,v5] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrlll : BinaryTree (List W) := (.node [v309,v0,v1,v2,v3,v4] (.node [v310,v0,v1,v28,v3,v4] (.node [v311,v0,v1,v2,v4,v5] (.node [v34,v0,v1,v2,v4,v125] (.node [v34,v0,v1,v2,v40,v5] (.node [v34,v0,v1,v39,v4,v5] .nil .nil) .nil) (.node [v312,v0,v1,v2,v4,v5] (.node [v34,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v313,v0,v1,v2,v4,v5] (.node [v314,v0,v1,v2,v4,v5] (.node [v315,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v316,v0,v1,v2,v4,v5] .nil .nil))) (.node [v29,v0,v1,v2,v4,v317] (.node [v29,v0,v1,v2,v4] (.node [v29,v0,v1,v2,v3,v4] (.node [v29,v0,v1,v2,v318,v4] .nil .nil) .nil) (.node [v29,v0,v1,v2,v4,v5] .nil .nil)) (.node [v319,v0,v1,v2,v3,v4] (.node [v320,v0,v1,v2,v3,v4] (.node [v320,v0,v1,v2,v63,v4] .nil .nil) .nil) (.node [v309,v35,v0,v1,v3,v4] .nil .nil)))) (.node [v13,v0,v1,v2,v96,v5] (.node [v35,v0,v1,v3,v4,v42] (.node [v35,v0,v1,v28,v3,v4] (.node [v35,v37,v0,v1,v3,v4] (.node [v321,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v35,v0,v1,v3,v4,v5] (.node [v35,v0,v1,v216,v96,v5] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v3,v5] (.node [v13,v0,v1,v2,v216,v5] (.node [v322,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v4,v5] .nil .nil))) (.node [v37,v0,v1,v2,v3,v4] (.node [v37,v0,v1,v2,v216,v96] (.node [v323,v0,v1,v2,v3,v4] (.node [v13,v0,v1,v2,v5] .nil .nil) .nil) (.node [v37,v0,v1,v2,v30,v3] .nil .nil)) (.node [v38,v44,v3,v4,v5,v128] (.node [v37,v0,v1,v3,v4,v41] (.node [v37,v0,v1,v2,v3,v286] .nil .nil) .nil) (.node [v38,v28,v2,v3,v4,v128] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := (.node [v189,v190,v1,v3,v118,v5] (.node [v324,v137,v0,v2,v3,v4] (.node [v38,v2,v3,v4,v125,v128] (.node [v38,v2,v7,v3,v4,v5] (.node [v38,v2,v124,v3,v4,v128] (.node [v38,v2,v123,v3,v5,v128] .nil .nil) .nil) (.node [v38,v2,v3,v40,v5,v128] (.node [v38,v2,v43,v4,v5,v128] .nil .nil) .nil)) (.node [v38,v2,v3,v129,v5,v128] (.node [v38,v2,v3,v4,v130,v128] (.node [v38,v2,v3,v4,v5,v128] .nil .nil) .nil) (.node [v325,v153,v1,v2,v3,v4] .nil .nil))) (.node [v189,v326,v1,v3,v4,v5] (.node [v327,v174,v0,v2,v3,v5] (.node [v328,v176,v1,v2,v3,v5] (.node [v329,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v189,v108,v190,v1,v3,v5] .nil .nil)) (.node [v189,v190,v1,v3,v4,v5] (.node [v189,v190,v1,v115,v3,v4] (.node [v189,v190,v1,v28,v3,v4] .nil .nil) .nil) (.node [v189,v190,v1,v3,v4,v119] .nil .nil)))) (.node [v187,v188,v0,v3,v4,v78] (.node [v330,v0,v1,v2,v3,v4] (.node [v331,v332,v1,v2,v3,v4] (.node [v331,v0,v1,v2,v4,v17] (.node [v189,v9,v1,v3,v4,v5] .nil .nil) .nil) (.node [v331,v153,v1,v2,v3,v4] .nil .nil)) (.node [v187,v188,v0,v73,v3,v4] (.node [v187,v188,v0,v28,v3,v4] (.node [v187,v188,v0,v72,v4,v5] .nil .nil) .nil) (.node [v187,v188,v0,v3,v4,v5] .nil .nil))) (.node [v333,v137,v0,v2,v3,v4] (.node [v187,v0,v334,v3,v4,v5] (.node [v187,v0,v18,v3,v4,v5] (.node [v187,v188,v0,v79,v4,v5] .nil .nil) .nil) (.node [v333,v335,v0,v2,v3,v4] .nil .nil)) (.node [v178,v12,v0,v1,v3,v5] (.node [v336,v0,v1,v2,v3,v4] (.node [v333,v0,v1,v2,v3,v16] .nil .nil) .nil) (.node [v178,v0,v337,v1,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v38,v39,v3,v4,v5,v128] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrl : BinaryTree (List W) := (.node [v184,v11,v0,v1,v4,v5] (.node [v45,v0,v1,v28,v2,v3] (.node [v338,v0,v1,v2,v3,v5] (.node [v178,v0,v1,v2,v3,v102] (.node [v178,v0,v1,v2,v3,v65] (.node [v178,v0,v1,v207,v3,v5] .nil .nil) .nil) (.node [v339,v0,v1,v2,v3,v5] (.node [v178,v0,v2,v3,v104,v5] .nil .nil) .nil)) (.node [v45,v47,v0,v1,v28,v2] (.node [v340,v0,v1,v2,v3,v5] (.node [v340,v0,v1,v56,v2,v3] .nil .nil) .nil) (.node [v45,v47,v0,v1,v2,v5] .nil .nil))) (.node [v45,v0,v1,v2,v3,v5] (.node [v45,v0,v1,v2,v51,v3] (.node [v45,v0,v1,v28,v3,v94] (.node [v45,v0,v1,v28,v2,v17] .nil .nil) .nil) (.node [v45,v0,v1,v2,v3,v16] .nil .nil)) (.node [v341,v0,v1,v2,v3,v4] (.node [v45,v0,v1,v2,v5,v17] (.node [v45,v0,v1,v2,v3,v286] .nil .nil) .nil) (.node [v182,v46,v0,v1,v3,v4] .nil .nil)))) (.node [v44,v0,v1,v3,v40,v5] (.node [v184,v0,v1,v2,v4,v70] (.node [v184,v0,v1,v254,v4,v5] (.node [v184,v342,v0,v1,v4,v5] (.node [v184,v343,v0,v1,v4,v5] .nil .nil) .nil) (.node [v184,v0,v1,v2,v4,v114] .nil .nil)) (.node [v44,v0,v1,v344,v3,v4] (.node [v44,v0,v1,v28,v3,v4] (.node [v345,v0,v1,v28,v3,v4] .nil .nil) .nil) (.node [v44,v0,v1,v43,v4,v5] .nil .nil))) (.node [v346,v0,v1,v3,v4,v5] (.node [v44,v0,v1,v3,v4,v347] (.node [v44,v0,v1,v3,v4,v5] (.node [v44,v0,v1,v3,v4,v125] .nil .nil) .nil) (.node [v348,v0,v1,v28,v3,v4] .nil .nil)) (.node [v349,v0,v1,v3,v4,v5] (.node [v350,v0,v1,v3,v4,v5] (.node [v351,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v352,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := (.node [v353,v0,v1,v28,v2,v4] (.node [v47,v0,v1,v2,v4,v17] (.node [v47,v0,v1,v28,v2,v4] (.node [v46,v0,v1,v3,v4] (.node [v46,v0,v1,v2,v3,v4] (.node [v46,v0,v1,v28,v3,v4] .nil .nil) .nil) (.node [v46,v0,v1,v3,v4,v94] (.node [v46,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v47,v0,v1,v56,v2,v4] (.node [v47,v0,v1,v28,v4,v94] (.node [v47,v0,v1,v28,v2,v16] .nil .nil) .nil) (.node [v47,v0,v1,v2,v4,v5] .nil .nil))) (.node [v12,v0,v1,v206,v3,v5] (.node [v354,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v16,v5] (.node [v47,v0,v1,v2,v4,v317] .nil .nil) .nil) (.node [v355,v0,v1,v2,v3,v4] .nil .nil)) (.node [v12,v0,v1,v3,v83,v5] (.node [v12,v0,v1,v3,v4,v5] (.node [v12,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v12,v0,v1,v3,v5] .nil .nil)))) (.node [v356,v0,v1,v2,v3,v4] (.node [v11,v0,v1,v2,v4,v5] (.node [v357,v0,v1,v2,v3,v5] (.node [v357,v0,v1,v28,v2,v3] (.node [v353,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v11,v0,v1,v68,v4,v5] .nil .nil)) (.node [v11,v0,v1,v4,v5,v81] (.node [v11,v0,v1,v4,v5] (.node [v11,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v358,v0,v1,v2,v3,v4] .nil .nil))) (.node [v359,v0,v1,v2,v3,v4] (.node [v188,v0,v360,v3,v4,v5] (.node [v188,v0,v18,v3,v4,v5] (.node [v335,v0,v1,v2,v4,v17] .nil .nil) .nil) (.node [v361,v0,v1,v28,v3,v4] .nil .nil)) (.node [v195,v9,v1,v3,v4,v5] (.node [v362,v1,v2,v126,v3,v4] (.node [v362,v0,v1,v2,v4,v17] .nil .nil) .nil) (.node [v195,v1,v116,v196,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v363,v0,v1,v2,v4,v5] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v178,v0,v364,v1,v3,v5] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrll : BinaryTree (List W) := (.node [v174,v0,v1,v3,v41,v5] (.node [v365,v0,v1,v2,v3,v4] (.node [v366,v209,v1,v2,v4,v5] (.node [v195,v1,v367,v3,v4,v5] (.node [v195,v1,v368,v3,v4,v5] (.node [v195,v1,v117,v196,v3,v4] .nil .nil) .nil) (.node [v195,v1,v196,v120,v4,v5] (.node [v195,v1,v196,v3,v4,v5] .nil .nil) .nil)) (.node [v369,v0,v1,v2,v3,v4] (.node [v370,v0,v1,v28,v3,v4] (.node [v371,v0,v1,v28,v3,v4] .nil .nil) .nil) (.node [v365,v0,v1,v116,v2,v4] .nil .nil))) (.node [v372,v0,v1,v3,v4,v5] (.node [v373,v0,v1,v2,v3,v4] (.node [v373,v0,v1,v72,v2,v4] (.node [v374,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v375,v0,v1,v3,v4,v5] .nil .nil)) (.node [v174,v14,v0,v2,v3,v5] (.node [v186,v0,v2,v79,v4,v5] (.node [v186,v10,v0,v2,v4,v5] .nil .nil) .nil) (.node [v174,v0,v376,v2,v3,v5] .nil .nil)))) (.node [v54,v0,v68,v4,v5,v81] (.node [v180,v181,v28,v2,v3,v4] (.node [v137,v0,v377,v2,v3,v4] (.node [v137,v62,v0,v2,v3,v4] (.node [v378,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v137,v0,v1,v2,v4,v17] .nil .nil)) (.node [v54,v49,v2,v3,v4,v5] (.node [v180,v2,v7,v3,v4,v5] (.node [v180,v181,v2,v3,v4,v5] .nil .nil) .nil) (.node [v54,v0,v204,v2,v4,v5] .nil .nil))) (.node [v54,v0,v2,v79,v4,v5] (.node [v54,v0,v2,v3,v4,v55] (.node [v54,v0,v2,v3,v58,v5] (.node [v54,v0,v28,v2,v3,v4] .nil .nil) .nil) (.node [v54,v0,v2,v3,v4,v5] .nil .nil)) (.node [v379,v0,v2,v3,v4,v5] (.node [v380,v0,v2,v3,v4,v5] (.node [v54,v60,v2,v3,v4,v5] .nil .nil) .nil) (.node [v381,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := (.node [v382,v0,v1,v2,v3,v4] (.node [v14,v0,v2,v3,v5] (.node [v383,v1,v2,v3,v4,v5] (.node [v62,v0,v2,v3,v4] (.node [v62,v0,v1,v2,v3,v4] (.node [v62,v0,v384,v2,v3,v4] .nil .nil) .nil) (.node [v62,v0,v2,v3,v4,v385] (.node [v62,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v14,v0,v2,v3,v4,v5] (.node [v14,v0,v1,v2,v3,v5] (.node [v14,v0,v197,v2,v3,v5] .nil .nil) .nil) (.node [v14,v0,v2,v3,v198,v5] .nil .nil))) (.node [v10,v0,v1,v2,v4,v5] (.node [v386,v1,v2,v3,v4,v5] (.node [v387,v1,v2,v3,v4,v5] (.node [v388,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v204,v2,v4,v5] .nil .nil)) (.node [v10,v0,v2,v4,v5] (.node [v10,v0,v2,v205,v4,v5] (.node [v10,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v389,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v200,v1,v2,v201,v4,v5] (.node [v200,v19,v1,v2,v4,v5] (.node [v390,v0,v1,v2,v3,v4] (.node [v64,v0,v1,v2,v3,v4] (.node [v64,v0,v204,v2,v205,v4] .nil .nil) .nil) (.node [v391,v0,v1,v2,v3,v5] .nil .nil)) (.node [v200,v1,v2,v392,v4,v5] (.node [v200,v1,v2,v113,v201,v5] (.node [v200,v1,v28,v2,v201,v4] .nil .nil) .nil) (.node [v200,v1,v2,v120,v4,v5] .nil .nil))) (.node [v199,v107,v1,v2,v3,v5] (.node [v393,v1,v2,v3,v4,v5] (.node [v393,v1,v28,v2,v3,v4] (.node [v394,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v199,v0,v1,v3,v41,v5] .nil .nil)) (.node [v199,v134,v1,v2,v3,v133] (.node [v199,v109,v2,v3,v133,v5] (.node [v199,v15,v1,v2,v3,v5] .nil .nil) .nil) (.node [v199,v1,v28,v2,v3,v133] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v395,v0,v2,v3,v4,v5] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrl : BinaryTree (List W) := (.node [v49,v204,v1,v2,v4,v5] (.node [v396,v397,v1,v2,v3,v4] (.node [v398,v0,v1,v2,v3,v4] (.node [v199,v1,v2,v3,v133,v102] (.node [v199,v1,v2,v3,v133,v5] (.node [v199,v1,v2,v3,v399,v5] .nil .nil) .nil) (.node [v400,v153,v1,v2,v3,v4] (.node [v199,v2,v3,v133,v104,v5] .nil .nil) .nil)) (.node [v401,v181,v2,v3,v4,v5] (.node [v402,v2,v3,v4,v5,v128] (.node [v402,v1,v2,v3,v133,v5] .nil .nil) .nil) (.node [v396,v0,v1,v2,v4,v17] .nil .nil))) (.node [v403,v1,v2,v3,v4,v404] (.node [v396,v1,v2,v3,v4,v405] (.node [v396,v1,v2,v126,v3,v4] (.node [v396,v112,v1,v2,v3,v4] .nil .nil) .nil) (.node [v396,v1,v2,v3,v4,v404] .nil .nil)) (.node [v406,v1,v2,v3,v4,v5] (.node [v407,v1,v2,v3,v4,v404] (.node [v159,v1,v2,v3,v4,v404] .nil .nil) .nil) (.node [v49,v209,v1,v2,v4,v5] .nil .nil)))) (.node [v408,v1,v2,v3,v4,v5] (.node [v49,v1,v2,v3,v4,v55] (.node [v49,v1,v28,v2,v3,v4] (.node [v49,v1,v68,v4,v5,v81] (.node [v49,v57,v2,v3,v4,v5] .nil .nil) .nil) (.node [v49,v1,v2,v3,v58,v5] .nil .nil)) (.node [v49,v1,v2,v201,v4,v5] (.node [v49,v1,v2,v120,v4,v5] (.node [v49,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v409,v1,v2,v3,v4,v5] .nil .nil))) (.node [v410,v1,v2,v3,v4,v5] (.node [v411,v1,v2,v3,v4,v5] (.node [v412,v1,v2,v3,v4,v5] (.node [v413,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v414,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v415,v1,v2,v3,v5] (.node [v0,v416,v1,v2,v3,v4] (.node [v417,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v418,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := (.node [v0,v419,v1,v2,v3,v5] (.node [v0,v420,v1,v28,v2,v4] (.node [v0,v18,v2,v3,v4,v5] (.node [v0,v421,v1,v2,v3,v4] (.node [v0,v422,v1,v2,v3,v4] (.node [v0,v103,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v18,v1,v3,v4,v5] (.node [v0,v18,v202,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v423,v1,v28,v2,v4] (.node [v0,v18,v3,v4,v5] (.node [v0,v18,v203,v3,v4,v5] .nil .nil) .nil) (.node [v0,v423,v1,v2,v4,v5] .nil .nil))) (.node [v0,v67,v424,v1,v2,v3] (.node [v0,v425,v1,v2,v3,v5] (.node [v0,v426,v1,v2,v3,v5] (.node [v0,v420,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v67,v202,v203,v3,v5] .nil .nil)) (.node [v0,v67,v1,v2,v3,v427] (.node [v0,v67,v1,v2,v3,v5] (.node [v0,v67,v1,v28,v2,v3] .nil .nil) .nil) (.node [v0,v419,v1,v28,v2,v3] .nil .nil)))) (.node [v0,v428,v1,v2,v3,v5] (.node [v0,v108,v1,v2,v3,v5] (.node [v0,v108,v429,v1,v2,v3] (.node [v0,v430,v1,v2,v3,v5] (.node [v0,v431,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v108,v1,v28,v2,v3] .nil .nil)) (.node [v0,v432,v1,v28,v2,v3] (.node [v0,v433,v1,v2,v3,v5] (.node [v0,v108,v1,v2,v3,v434] .nil .nil) .nil) (.node [v0,v432,v1,v2,v3,v5] .nil .nil))) (.node [v0,v435,v1,v2,v3,v4] (.node [v0,v436,v1,v2,v3,v4] (.node [v0,v437,v1,v2,v3,v4] (.node [v0,v438,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v439,v1,v2,v3,v4] .nil .nil)) (.node [v0,v440,v1,v2,v3,v4] (.node [v0,v441,v1,v28,v3,v4] (.node [v0,v332,v1,v2,v3,v16] .nil .nil) .nil) (.node [v0,v429,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v0,v442,v1,v2,v3,v4] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v199,v1,v2,v3,v132,v5] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v195,v1,v28,v196,v3,v4] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v34,v0,v1,v28,v2,v4] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rllll : BinaryTree (List W) := (.node [v0,v181,v2,v3,v129,v5] (.node [v0,v443,v1,v28,v3,v4] (.node [v0,v202,v203,v3,v4,v5] (.node [v0,v202,v135,v203,v3,v4] (.node [v0,v202,v28,v203,v3,v4] (.node [v0,v444,v2,v131,v3,v4] .nil .nil) .nil) (.node [v0,v202,v445,v3,v4,v5] (.node [v0,v202,v446,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v447,v1,v2,v3,v4] (.node [v0,v448,v1,v28,v3,v4] (.node [v0,v202,v203,v3,v77,v5] .nil .nil) .nil) (.node [v0,v424,v1,v2,v3,v4] .nil .nil))) (.node [v0,v449,v2,v3,v198,v5] (.node [v0,v450,v1,v3,v4,v5] (.node [v0,v451,v1,v3,v4,v5] (.node [v0,v452,v1,v28,v3,v4] .nil .nil) .nil) (.node [v0,v453,v1,v2,v3,v4] .nil .nil)) (.node [v0,v153,v1,v2,v3,v16] (.node [v0,v15,v1,v2,v3,v5] (.node [v0,v176,v2,v3,v104,v5] .nil .nil) .nil) (.node [v0,v112,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v19,v1,v2,v4,v5] (.node [v0,v454,v1,v2,v3,v4] (.node [v0,v109,v2,v3,v4,v5] (.node [v0,v109,v28,v2,v3,v4] (.node [v0,v109,v134,v2,v3,v4] .nil .nil) .nil) (.node [v0,v455,v2,v3,v4,v5] (.node [v0,v109,v2,v3,v4,v102] .nil .nil) .nil)) (.node [v0,v134,v1,v2,v3,v4] (.node [v0,v456,v1,v2,v3,v4] (.node [v0,v457,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v134,v2,v3,v4,v104] .nil .nil))) (.node [v0,v204,v1,v2,v58,v5] (.node [v0,v458,v1,v2,v3,v4] (.node [v0,v459,v2,v3,v4,v5] (.node [v0,v460,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v9,v1,v3,v4,v5] .nil .nil)) (.node [v0,v204,v28,v2,v205,v4] (.node [v0,v204,v461,v2,v4,v5] (.node [v0,v204,v1,v4,v41,v5] .nil .nil) .nil) (.node [v0,v204,v2,v79,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := (.node [v0,v384,v2,v131,v3,v4] (.node [v0,v197,v28,v2,v3,v198] (.node [v0,v462,v2,v3,v4,v5] (.node [v0,v204,v2,v205,v4,v5] (.node [v0,v204,v2,v463,v4,v5] (.node [v0,v204,v2,v464,v4,v5] .nil .nil) .nil) (.node [v0,v465,v1,v2,v3,v4] (.node [v0,v204,v2,v205,v4,v70] .nil .nil) .nil)) (.node [v0,v466,v2,v3,v4,v5] (.node [v0,v467,v2,v3,v4,v5] (.node [v0,v467,v28,v2,v3,v4] .nil .nil) .nil) (.node [v0,v468,v2,v3,v4,v5] .nil .nil))) (.node [v0,v469,v2,v3,v198,v5] (.node [v0,v197,v2,v3,v198,v5] (.node [v0,v197,v2,v3,v104,v5] (.node [v0,v197,v2,v63,v198,v5] .nil .nil) .nil) (.node [v0,v470,v2,v3,v198,v5] .nil .nil)) (.node [v0,v384,v1,v2,v3,v16] (.node [v0,v471,v2,v3,v198,v5] (.node [v0,v472,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v384,v473,v2,v3,v4] .nil .nil)))) (.node [v0,v57,v28,v2,v3,v4] (.node [v0,v474,v1,v2,v3,v4] (.node [v0,v475,v2,v3,v4,v385] (.node [v0,v384,v2,v3,v4,v385] (.node [v0,v384,v2,v3,v4,v476] .nil .nil) .nil) (.node [v0,v147,v2,v3,v4,v385] .nil .nil)) (.node [v0,v477,v2,v3,v4,v5] (.node [v0,v478,v2,v3,v4,v385] (.node [v0,v479,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v57,v68,v4,v5,v81] .nil .nil))) (.node [v0,v480,v2,v3,v4,v5] (.node [v0,v57,v2,v3,v4,v5] (.node [v0,v57,v2,v3,v4,v55] (.node [v0,v57,v2,v3,v58,v5] .nil .nil) .nil) (.node [v0,v481,v2,v3,v4,v5] .nil .nil)) (.node [v0,v482,v2,v3,v4,v5] (.node [v0,v483,v2,v3,v4,v5] (.node [v0,v484,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v485,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v0,v204,v2,v486,v4,v5] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrl : BinaryTree (List W) := (.node [v0,v1,v487,v2,v4,v5] (.node [v0,v1,v488,v2,v4,v5] (.node [v0,v1,v489,v2,v3,v4] (.node [v0,v1,v490,v2,v3,v4] (.node [v0,v1,v491,v2,v3,v4] (.node [v0,v492,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v493,v2,v3,v4] (.node [v0,v1,v61,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v116,v2,v4,v5] (.node [v0,v1,v116,v28,v2,v4] (.node [v0,v1,v494,v2,v4,v5] .nil .nil) .nil) (.node [v0,v1,v116,v2,v4,v495] .nil .nil))) (.node [v0,v1,v496,v2,v4,v5] (.node [v0,v1,v72,v2,v4,v5] (.node [v0,v1,v72,v28,v2,v4] (.node [v0,v1,v497,v2,v4,v5] .nil .nil) .nil) (.node [v0,v1,v72,v2,v4,v498] .nil .nil)) (.node [v0,v1,v499,v28,v2,v4] (.node [v0,v1,v500,v2,v4,v5] (.node [v0,v1,v500,v28,v2,v4] .nil .nil) .nil) (.node [v0,v1,v499,v2,v4,v5] .nil .nil)))) (.node [v0,v1,v68,v28,v4,v81] (.node [v0,v1,v501,v28,v2,v3] (.node [v0,v1,v502,v2,v3,v5] (.node [v0,v1,v502,v28,v2,v3] (.node [v0,v1,v503,v2,v4,v5] .nil .nil) .nil) (.node [v0,v1,v504,v2,v3,v4] .nil .nil)) (.node [v0,v1,v505,v2,v3,v4] (.node [v0,v1,v506,v2,v3,v4] (.node [v0,v1,v501,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v507,v2,v4,v17] .nil .nil))) (.node [v0,v1,v508,v4,v5,v81] (.node [v0,v1,v68,v4,v5,v81] (.node [v0,v1,v68,v4,v55,v81] (.node [v0,v1,v68,v58,v5,v81] .nil .nil) .nil) (.node [v0,v1,v509,v28,v3,v4] .nil .nil)) (.node [v0,v1,v510,v4,v5,v81] (.node [v0,v1,v510,v28,v3,v4] (.node [v0,v1,v511,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v512,v2,v3,v16] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := (.node [v0,v1,v28,v2,v3,v58] (.node [v0,v1,v28,v2,v123,v3] (.node [v0,v1,v513,v28,v3,v4] (.node [v0,v1,v206,v3,v83,v5] (.node [v0,v1,v206,v3,v41,v5] (.node [v0,v1,v206,v3,v50,v83] .nil .nil) .nil) (.node [v0,v1,v514,v3,v83,v5] (.node [v0,v1,v515,v28,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v516,v2,v3,v4] (.node [v0,v1,v516,v39,v3,v4] (.node [v0,v1,v513,v3,v83,v5] .nil .nil) .nil) (.node [v0,v1,v28,v39,v3,v4] .nil .nil))) (.node [v0,v1,v28,v2,v63,v4] (.node [v0,v1,v28,v2,v517,v3] (.node [v0,v1,v28,v2,v30,v3] (.node [v0,v1,v28,v2,v216,v96] .nil .nil) .nil) (.node [v0,v1,v28,v2,v518,v4] .nil .nil)) (.node [v0,v1,v28,v2,v3,v113] (.node [v0,v1,v28,v2,v3,v66] (.node [v0,v1,v28,v2,v43,v4] .nil .nil) .nil) (.node [v0,v1,v28,v2,v3,v40] .nil .nil)))) (.node [v0,v1,v28,v2,v3,v519] (.node [v0,v1,v28,v2,v3,v129] (.node [v0,v1,v28,v2,v3,v520] (.node [v0,v1,v28,v2,v3,v69] (.node [v0,v1,v28,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v28,v2,v3,v36] .nil .nil)) (.node [v0,v1,v28,v2,v3,v521] (.node [v0,v1,v28,v2,v3,v97] (.node [v0,v1,v28,v2,v3,v98] .nil .nil) .nil) (.node [v0,v1,v28,v2,v3,v118] .nil .nil))) (.node [v0,v1,v28,v2,v522,v4] (.node [v0,v1,v28,v2,v3,v16] (.node [v0,v1,v28,v2,v3,v100] (.node [v0,v1,v28,v2,v3,v77] .nil .nil) .nil) (.node [v0,v1,v28,v2,v523,v4] .nil .nil)) (.node [v0,v1,v28,v2,v524,v4] (.node [v0,v1,v28,v2,v92,v4] (.node [v0,v1,v28,v2,v79,v4] .nil .nil) .nil) (.node [v0,v1,v28,v2,v120,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v1,v206,v28,v3,v83] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v525,v2,v3,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrll : BinaryTree (List W) := (.node [v0,v1,v526,v2,v3,v4] (.node [v0,v1,v28,v367,v3,v4] (.node [v0,v1,v28,v527,v3,v4] (.node [v0,v1,v28,v2,v16,v17] (.node [v0,v1,v28,v2,v4,v17] (.node [v0,v1,v28,v2,v4,v101] .nil .nil) .nil) (.node [v0,v1,v28,v528,v3,v4] (.node [v0,v1,v28,v529,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v28,v530,v3,v4] (.node [v0,v1,v28,v531,v3,v4] (.node [v0,v1,v28,v360,v3,v4] .nil .nil) .nil) (.node [v0,v1,v28,v532,v3,v4] .nil .nil))) (.node [v0,v1,v28,v3,v4,v94] (.node [v0,v1,v28,v3,v4,v41] (.node [v0,v1,v28,v3,v4,v533] (.node [v0,v1,v28,v534,v3,v4] .nil .nil) .nil) (.node [v0,v1,v28,v3,v4,v535] .nil .nil)) (.node [v0,v1,v536,v2,v3,v4] (.node [v0,v1,v28,v4,v94,v17] (.node [v0,v1,v28,v3,v16,v94] .nil .nil) .nil) (.node [v0,v1,v537,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v56,v2,v4,v317] (.node [v0,v1,v538,v2,v3,v4] (.node [v0,v1,v539,v2,v3,v4] (.node [v0,v1,v344,v2,v3,v4] (.node [v0,v1,v540,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v541,v2,v3,v4] .nil .nil)) (.node [v0,v1,v56,v2,v3,v4] (.node [v0,v1,v542,v2,v3,v4] (.node [v0,v1,v543,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v56,v2,v3,v544] .nil .nil))) (.node [v0,v1,v545,v3,v4,v5] (.node [v0,v1,v546,v2,v3,v4] (.node [v0,v1,v547,v3,v4,v5] (.node [v0,v1,v548,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v82,v2,v3,v4] .nil .nil)) (.node [v0,v1,v549,v3,v4,v5] (.node [v0,v1,v85,v2,v3,v4] (.node [v0,v1,v80,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v550,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v551,v3,v4] (.node [v0,v1,v552,v3,v4,v5] (.node [v0,v1,v39,v3,v4,v125] (.node [v0,v1,v553,v3,v4,v5] (.node [v0,v1,v210,v3,v83,v5] (.node [v0,v1,v214,v4,v5,v81] .nil .nil) .nil) (.node [v0,v1,v39,v3,v40,v5] (.node [v0,v1,v39,v43,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v554,v3,v4,v5] (.node [v0,v1,v555,v3,v4,v5] (.node [v0,v1,v39,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v556,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v557,v3,v4] (.node [v0,v1,v558,v3,v4,v5] (.node [v0,v1,v559,v3,v4,v5] (.node [v0,v1,v560,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v561,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v51,v3,v4] (.node [v0,v1,v2,v562,v3,v4] (.node [v0,v1,v2,v563,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v51,v3,v286] .nil .nil)))) (.node [v0,v1,v2,v564,v3,v4] (.node [v0,v1,v2,v73,v3,v4] (.node [v0,v1,v2,v565,v3,v4] (.node [v0,v1,v2,v566,v3,v4] (.node [v0,v1,v2,v567,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v568,v3,v4] .nil .nil)) (.node [v0,v1,v2,v569,v3,v4] (.node [v0,v1,v2,v570,v3,v4] (.node [v0,v1,v2,v571,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v572,v3,v4] .nil .nil))) (.node [v0,v1,v2,v573,v3,v4] (.node [v0,v1,v2,v115,v3,v4] (.node [v0,v1,v2,v574,v3,v4] (.node [v0,v1,v2,v575,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v576,v3,v4] .nil .nil)) (.node [v0,v1,v2,v123,v124,v3] (.node [v0,v1,v2,v577,v3,v5] (.node [v0,v1,v2,v578,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v123,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v1,v579,v2,v3,v4] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v580,v3,v4] (.node [v0,v1,v2,v581,v3,v4] (.node [v0,v1,v2,v582,v3,v5] (.node [v0,v1,v2,v124,v3,v129] (.node [v0,v1,v2,v124,v3,v4] (.node [v0,v1,v2,v583,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v584,v3,v5] (.node [v0,v1,v2,v585,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v586,v3,v4] (.node [v0,v1,v2,v587,v3,v4] (.node [v0,v1,v2,v588,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v127,v3,v4] .nil .nil))) (.node [v0,v1,v2,v589,v3,v4] (.node [v0,v1,v2,v590,v3,v4] (.node [v0,v1,v2,v591,v3,v4] (.node [v0,v1,v2,v592,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v117,v3,v4] .nil .nil)) (.node [v0,v1,v2,v593,v3,v4] (.node [v0,v1,v2,v594,v3,v4] (.node [v0,v1,v2,v595,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v126,v3,v16] .nil .nil)))) (.node [v0,v1,v2,v216,v3,v65] (.node [v0,v1,v2,v596,v3,v4] (.node [v0,v1,v2,v135,v3,v4] (.node [v0,v1,v2,v597,v3,v4] (.node [v0,v1,v2,v598,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v599,v3,v4] .nil .nil)) (.node [v0,v1,v2,v600,v3,v4] (.node [v0,v1,v2,v601,v3,v4] (.node [v0,v1,v2,v602,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v131,v4,v17] .nil .nil))) (.node [v0,v1,v2,v216,v69,v5] (.node [v0,v1,v2,v216,v603,v5] (.node [v0,v1,v2,v216,v604,v5] (.node [v0,v1,v2,v216,v3,v102] .nil .nil) .nil) (.node [v0,v1,v2,v216,v605,v5] .nil .nil)) (.node [v0,v1,v2,v216,v96,v5] (.node [v0,v1,v2,v216,v606,v5] (.node [v0,v1,v2,v216,v607,v5] .nil .nil) .nil) (.node [v0,v1,v2,v216,v96,v42] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v219,v4,v5] (.node [v0,v1,v2,v63,v4,v5] (.node [v0,v1,v2,v608,v3,v4] (.node [v0,v1,v2,v30,v3,v5] (.node [v0,v1,v2,v217,v3,v5] (.node [v0,v1,v2,v609,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v517,v3,v5] (.node [v0,v1,v2,v30,v3,v286] .nil .nil) .nil)) (.node [v0,v1,v2,v610,v4,v5] (.node [v0,v1,v2,v611,v4,v5] (.node [v0,v1,v2,v518,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v612,v4,v5] .nil .nil))) (.node [v0,v1,v2,v318,v4,v17] (.node [v0,v1,v2,v613,v4,v5] (.node [v0,v1,v2,v614,v4,v5] (.node [v0,v1,v2,v63,v4,v615] .nil .nil) .nil) (.node [v0,v1,v2,v616,v4,v5] .nil .nil)) (.node [v0,v1,v2,v617,v4,v317] (.node [v0,v1,v2,v143,v4,v317] (.node [v0,v1,v2,v318,v4,v317] .nil .nil) .nil) (.node [v0,v1,v2,v618,v4,v317] .nil .nil)))) (.node [v0,v1,v2,v619,v4,v5] (.node [v0,v1,v2,v43,v4,v125] (.node [v0,v1,v2,v620,v4,v5] (.node [v0,v1,v2,v621,v4,v317] (.node [v0,v1,v2,v218,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v43,v40,v5] .nil .nil)) (.node [v0,v1,v2,v622,v4,v5] (.node [v0,v1,v2,v623,v4,v5] (.node [v0,v1,v2,v43,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v624,v4,v5] .nil .nil))) (.node [v0,v1,v2,v625,v4,v5] (.node [v0,v1,v2,v626,v4,v5] (.node [v0,v1,v2,v627,v4,v5] (.node [v0,v1,v2,v628,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v629,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v66,v5] (.node [v0,v1,v2,v3,v630,v5] (.node [v0,v1,v2,v3,v631,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v66,v632] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v2,v633,v3,v5] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v2,v123,v3,v130] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v1,v28,v2,v91,v4] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v634,v286] (.node [v0,v1,v2,v3,v113,v635] (.node [v0,v1,v2,v3,v636,v4] (.node [v0,v1,v2,v3,v637,v4] (.node [v0,v1,v2,v3,v638,v5] (.node [v0,v1,v2,v3,v639,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v640,v5] (.node [v0,v1,v2,v3,v641,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v642,v5] (.node [v0,v1,v2,v3,v643,v5] (.node [v0,v1,v2,v3,v644,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v113,v5] .nil .nil))) (.node [v0,v1,v2,v3,v645,v4] (.node [v0,v1,v2,v3,v646,v5] (.node [v0,v1,v2,v3,v647,v5] (.node [v0,v1,v2,v3,v648,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v649,v5] .nil .nil)) (.node [v0,v1,v2,v3,v145,v286] (.node [v0,v1,v2,v3,v292,v286] (.node [v0,v1,v2,v3,v292,v16] .nil .nil) .nil) (.node [v0,v1,v2,v3,v650,v286] .nil .nil)))) (.node [v0,v1,v2,v3,v651,v5] (.node [v0,v1,v2,v3,v652,v5] (.node [v0,v1,v2,v3,v653,v5] (.node [v0,v1,v2,v3,v220,v5] (.node [v0,v1,v2,v3,v221,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v654,v286] .nil .nil)) (.node [v0,v1,v2,v3,v655,v5] (.node [v0,v1,v2,v3,v40,v5] (.node [v0,v1,v2,v3,v40,v125] .nil .nil) .nil) (.node [v0,v1,v2,v3,v656,v5] .nil .nil))) (.node [v0,v1,v2,v3,v657,v5] (.node [v0,v1,v2,v3,v658,v5] (.node [v0,v1,v2,v3,v58,v5] (.node [v0,v1,v2,v3,v58,v55] .nil .nil) .nil) (.node [v0,v1,v2,v3,v659,v5] .nil .nil)) (.node [v0,v1,v2,v3,v660,v5] (.node [v0,v1,v2,v3,v661,v5] (.node [v0,v1,v2,v3,v662,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v663,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v664] (.node [v0,v1,v2,v3,v4,v665] (.node [v0,v1,v2,v3,v4,v666] (.node [v0,v1,v2,v3,v4,v667] (.node [v0,v1,v2,v3,v668,v5] (.node [v0,v1,v2,v3,v669,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v670] (.node [v0,v1,v2,v3,v4,v671] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v672] (.node [v0,v1,v2,v3,v4,v673] (.node [v0,v1,v2,v3,v4,v50] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v674] .nil .nil))) (.node [v0,v1,v2,v3,v4,v675] (.node [v0,v1,v2,v3,v4,v676] (.node [v0,v1,v2,v3,v4,v125] (.node [v0,v1,v2,v3,v4,v95] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v677] .nil .nil)) (.node [v0,v1,v2,v3,v4,v678] (.node [v0,v1,v2,v3,v4,v679] (.node [v0,v1,v2,v3,v4,v55] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v680] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v681] (.node [v0,v1,v2,v3,v4,v682] (.node [v0,v1,v2,v3,v4,v683] (.node [v0,v1,v2,v3,v4,v684] (.node [v0,v1,v2,v3,v4,v685] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v686] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v687] (.node [v0,v1,v2,v3,v4,v688] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v689] .nil .nil))) (.node [v0,v1,v2,v3,v4,v690] (.node [v0,v1,v2,v3,v4,v691] (.node [v0,v1,v2,v3,v4,v692] (.node [v0,v1,v2,v3,v4,v693] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v694] .nil .nil)) (.node [v0,v1,v2,v3,v4,v695] (.node [v0,v1,v2,v3,v4,v696] (.node [v0,v1,v2,v3,v4,v697] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v698] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v699,v5] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v78] (.node [v0,v1,v2,v3,v4,v700] (.node [v0,v1,v2,v3,v4,v701] (.node [v0,v1,v2,v3,v4,v702] (.node [v0,v1,v2,v3,v4,v703] (.node [v0,v1,v2,v3,v4,v704] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v705] (.node [v0,v1,v2,v3,v4,v706] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v707] (.node [v0,v1,v2,v3,v4,v708] (.node [v0,v1,v2,v3,v4,v709] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v710] .nil .nil))) (.node [v0,v1,v2,v3,v4,v711] (.node [v0,v1,v2,v3,v4,v130] (.node [v0,v1,v2,v3,v4,v712] (.node [v0,v1,v2,v3,v4,v713] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v714] .nil .nil)) (.node [v0,v1,v2,v3,v4,v715] (.node [v0,v1,v2,v3,v4,v716] (.node [v0,v1,v2,v3,v4,v119] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v717] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v718] (.node [v0,v1,v2,v3,v4,v719] (.node [v0,v1,v2,v3,v4,v53] (.node [v0,v1,v2,v3,v4,v720] (.node [v0,v1,v2,v3,v4,v721] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v722] .nil .nil)) (.node [v0,v1,v2,v3,v4,v723] (.node [v0,v1,v2,v3,v4,v724] (.node [v0,v1,v2,v3,v4,v59] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v347] .nil .nil))) (.node [v0,v1,v2,v3,v4,v725] (.node [v0,v1,v2,v3,v4,v726] (.node [v0,v1,v2,v3,v4,v727] (.node [v0,v1,v2,v3,v4,v728] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v729] .nil .nil)) (.node [v0,v1,v2,v3,v4,v730] (.node [v0,v1,v2,v3,v4,v65] (.node [v0,v1,v2,v3,v4,v731] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v102] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v732] (.node [v0,v1,v2,v3,v4,v70] (.node [v0,v1,v2,v3,v4,v733] (.node [v0,v1,v2,v3,v4,v427] (.node [v0,v1,v2,v3,v4,v734] (.node [v0,v1,v2,v3,v4,v735] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v736] (.node [v0,v1,v2,v3,v4,v434] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v114] (.node [v0,v1,v2,v3,v4,v737] (.node [v0,v1,v2,v3,v4,v738] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v739] .nil .nil))) (.node [v0,v1,v2,v3,v4,v498] (.node [v0,v1,v2,v3,v4,v740] (.node [v0,v1,v2,v3,v4,v741] (.node [v0,v1,v2,v3,v4,v742] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v495] .nil .nil)) (.node [v0,v1,v2,v3,v4,v743] (.node [v0,v1,v2,v3,v4,v42] (.node [v0,v1,v2,v3,v4,v744] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v745] .nil .nil)))) (.node [v0,v1,v2,v3,v746,v5] (.node [v0,v1,v2,v3,v747,v5] (.node [v0,v1,v2,v3,v4,v635] (.node [v0,v1,v2,v3,v4,v632] (.node [v0,v1,v2,v3,v4,v615] .nil .nil) .nil) (.node [v0,v1,v2,v3,v748,v5] .nil .nil)) (.node [v0,v1,v2,v3,v749,v5] (.node [v0,v1,v2,v3,v750,v5] (.node [v0,v1,v2,v3,v751,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v752,v5] .nil .nil))) (.node [v0,v1,v2,v3,v753,v5] (.node [v0,v1,v2,v3,v223,v5] (.node [v0,v1,v2,v3,v754,v5] (.node [v0,v1,v2,v3,v224,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v755,v5] .nil .nil)) (.node [v0,v1,v2,v3,v756,v5] (.node [v0,v1,v2,v3,v757,v5] (.node [v0,v1,v2,v3,v758,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v759,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v760] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v761] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v519,v5] (.node [v0,v1,v2,v3,v129,v5] (.node [v0,v1,v2,v3,v36,v5] (.node [v0,v1,v2,v3,v69,v5] (.node [v0,v1,v2,v3,v762,v5] (.node [v0,v1,v2,v3,v763,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v520,v5] (.node [v0,v1,v2,v3,v764,v286] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v765,v5] (.node [v0,v1,v2,v3,v766,v5] (.node [v0,v1,v2,v3,v767,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v768,v5] .nil .nil))) (.node [v0,v1,v2,v3,v769,v5] (.node [v0,v1,v2,v3,v98,v5] (.node [v0,v1,v2,v3,v770,v5] (.node [v0,v1,v2,v3,v129,v130] .nil .nil) .nil) (.node [v0,v1,v2,v3,v97,v5] .nil .nil)) (.node [v0,v1,v2,v3,v771,v5] (.node [v0,v1,v2,v3,v521,v5] (.node [v0,v1,v2,v3,v772,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v118,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v16,v17] (.node [v0,v1,v2,v3,v100,v5] (.node [v0,v1,v2,v3,v773,v5] (.node [v0,v1,v2,v3,v774,v5] (.node [v0,v1,v2,v3,v77,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v775,v5] .nil .nil)) (.node [v0,v1,v2,v3,v16,v5] (.node [v0,v1,v2,v3,v50,v286] (.node [v0,v1,v2,v3,v50,v16] .nil .nil) .nil) (.node [v0,v1,v2,v3,v16,v404] .nil .nil))) (.node [v0,v1,v2,v3,v83,v65] (.node [v0,v1,v2,v3,v776,v5] (.node [v0,v1,v2,v3,v544,v5] (.node [v0,v1,v2,v3,v16,v317] .nil .nil) .nil) (.node [v0,v1,v2,v3,v777,v5] .nil .nil)) (.node [v0,v1,v2,v778,v4,v5] (.node [v0,v1,v2,v779,v4,v5] (.node [v0,v1,v2,v3,v83,v102] .nil .nil) .nil) (.node [v0,v1,v2,v780,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v4,v16,v17] (.node [v0,v1,v2,v781,v4,v5] (.node [v0,v1,v2,v782,v4,v5] (.node [v0,v1,v2,v783,v4,v5] (.node [v0,v1,v2,v784,v4,v5] (.node [v0,v1,v2,v226,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v785,v4,v5] (.node [v0,v1,v2,v786,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v787,v4,v5] (.node [v0,v1,v2,v631,v79,v5] (.node [v0,v1,v2,v523,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v522,v4,v5] .nil .nil))) (.node [v0,v1,v2,v788,v4,v5] (.node [v0,v1,v2,v789,v4,v5] (.node [v0,v1,v2,v92,v4,v5] (.node [v0,v1,v2,v79,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v642,v120,v5] .nil .nil)) (.node [v0,v1,v2,v790,v4,v5] (.node [v0,v1,v2,v120,v4,v5] (.node [v0,v1,v2,v524,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v91,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v4,v17,v286] (.node [v0,v1,v2,v4,v5,v791] (.node [v0,v1,v2,v4,v55,v317] (.node [v0,v1,v2,v4,v55,v17] (.node [v0,v1,v2,v4,v101,v5] .nil .nil) .nil) (.node [v0,v1,v2,v4,v5,v17] .nil .nil)) (.node [v0,v1,v2,v4,v70,v81] (.node [v0,v1,v2,v4,v114,v81] (.node [v0,v1,v2,v4,v5,v792] .nil .nil) .nil) (.node [v0,v1,v2,v4,v385,v17] .nil .nil))) (.node [v0,v1,v793,v3,v4,v5] (.node [v0,v1,v794,v3,v4,v5] (.node [v0,v1,v2,v16,v17] (.node [v0,v1,v2,v16,v5,v17] .nil .nil) .nil) (.node [v0,v1,v795,v3,v4,v5] .nil .nil)) (.node [v0,v1,v796,v3,v4,v5] (.node [v0,v1,v797,v3,v4,v5] (.node [v0,v1,v798,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v799,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v222,v4,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrl : BinaryTree (List W) := (.node [v0,v800,v2,v3,v4,v5] (.node [v0,v1,v3,v4,v41,v42] (.node [v0,v1,v3,v58,v41,v5] (.node [v0,v1,v801,v3,v4,v5] (.node [v0,v1,v802,v3,v4,v5] (.node [v0,v1,v803,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v804,v4,v5,v81] (.node [v0,v1,v216,v41,v96,v5] .nil .nil) .nil)) (.node [v0,v1,v3,v4,v805,v5] (.node [v0,v1,v3,v4,v666,v41] (.node [v0,v1,v3,v58,v83,v5] .nil .nil) .nil) (.node [v0,v1,v3,v4,v41,v5] .nil .nil))) (.node [v0,v806,v2,v3,v4,v5] (.node [v0,v807,v2,v3,v4,v5] (.node [v0,v1,v3,v41,v5,v286] (.node [v0,v1,v3,v198,v41,v5] .nil .nil) .nil) (.node [v0,v808,v2,v3,v4,v5] .nil .nil)) (.node [v0,v809,v2,v3,v4,v5] (.node [v0,v810,v2,v3,v4,v5] (.node [v0,v811,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v812,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v2,v3,v40,v198,v5] (.node [v0,v2,v105,v3,v4,v5] (.node [v0,v2,v7,v3,v4,v5] (.node [v0,v28,v2,v3,v4,v104] (.node [v0,v28,v2,v105,v3,v4] .nil .nil) .nil) (.node [v0,v2,v813,v3,v4,v5] .nil .nil)) (.node [v0,v2,v3,v814,v4,v5] (.node [v0,v2,v612,v4,v104,v5] (.node [v0,v2,v216,v3,v104,v5] .nil .nil) .nil) (.node [v0,v2,v3,v40,v104,v5] .nil .nil))) (.node [v0,v2,v3,v399,v198,v5] (.node [v0,v2,v3,v4,v104,v102] (.node [v0,v2,v3,v4,v104,v5] (.node [v0,v2,v3,v4,v815,v5] .nil .nil) .nil) (.node [v0,v2,v3,v129,v5,v128] .nil .nil)) (.node [v816,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v104,v83,v5] (.node [v0,v2,v3,v133,v104,v5] .nil .nil) .nil) (.node [v817,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := (.node [v60,v1,v2,v3,v4,v55] (.node [v15,v1,v2,v3,v5] (.node [v209,v1,v2,v818,v4,v5] (.node [v190,v9,v1,v3,v4,v5] (.node [v819,v1,v2,v3,v4,v5] (.node [v820,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v209,v19,v1,v2,v4,v5] (.node [v190,v1,v821,v3,v4,v5] .nil .nil) .nil)) (.node [v15,v1,v2,v3,v4,v5] (.node [v176,v15,v1,v2,v3,v5] (.node [v209,v1,v2,v120,v4,v5] .nil .nil) .nil) (.node [v15,v1,v2,v3,v133,v5] .nil .nil))) (.node [v181,v2,v7,v3,v4,v5] (.node [v112,v1,v2,v3,v4,v5] (.node [v112,v1,v2,v3,v4] (.node [v153,v112,v1,v2,v3,v4] .nil .nil) .nil) (.node [v112,v1,v2,v3,v4,v404] .nil .nil)) (.node [v60,v1,v28,v2,v3,v4] (.node [v60,v1,v68,v4,v5,v81] (.node [v60,v57,v2,v3,v4,v5] .nil .nil) .nil) (.node [v60,v1,v2,v3,v58,v5] .nil .nil)))) (.node [v9,v1,v196,v3,v4,v5] (.node [v822,v1,v2,v3,v4,v5] (.node [v823,v1,v2,v3,v4,v5] (.node [v824,v1,v2,v3,v4,v5] (.node [v60,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v825,v1,v2,v3,v4,v5] .nil .nil)) (.node [v19,v1,v2,v4,v5] (.node [v19,v1,v2,v201,v4,v5] (.node [v19,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v9,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1,v2,v110,v3,v4,v5] (.node [v1,v2,v7,v3,v4,v5] (.node [v1,v28,v2,v110,v3,v4] (.node [v9,v1,v3,v4,v5] .nil .nil) .nil) (.node [v1,v2,v826,v3,v4,v5] .nil .nil)) (.node [v2,v7,v3,v4,v5] (.node [v1,v2,v3,v4,v827,v5] (.node [v1,v2,v3,v828,v4,v5] .nil .nil) .nil) (.node [v2,v7,v3,v4,v5,v128] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v829,v1,v2,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v830,v3,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v831,v5] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v3,v832,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v0,v444,v1,v2,v3,v16] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v142,v8,v0,v1,v2,v3,v4] (.node [v833,v0,v1,v2,v3,v4,v5] (.node [v834,v0,v1,v2,v3,v4,v5] (.node [v835,v0,v1,v2,v3,v4,v5] (.node [v835,v0,v1,v28,v2,v3,v4] (.node [v835,v8,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v836,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v837,v0,v1,v2,v3,v4,v5] (.node [v838,v0,v1,v2,v3,v4,v5] (.node [v839,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v840,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v841,v0,v1,v2,v3,v4,v5] (.node [v144,v8,v0,v1,v2,v3,v4] (.node [v842,v0,v1,v2,v3,v4,v5] (.node [v843,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v144,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v844,v0,v1,v2,v3,v4,v5] (.node [v845,v0,v1,v2,v3,v4,v5] (.node [v846,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v847,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v149,v0,v1,v2,v3,v4,v5] (.node [v848,v0,v1,v2,v3,v4,v5] (.node [v849,v0,v1,v2,v3,v4,v5] (.node [v850,v0,v1,v2,v3,v4,v5] (.node [v142,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v851,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v146,v0,v1,v2,v3,v4,v5] (.node [v146,v8,v0,v1,v2,v3,v4] (.node [v852,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v149,v8,v0,v1,v2,v3,v4] .nil .nil))) (.node [v853,v0,v1,v2,v3,v4,v5] (.node [v854,v0,v1,v2,v3,v4,v5] (.node [v855,v0,v1,v2,v3,v4,v5] (.node [v856,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v857,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v138,v249,v0,v1,v2,v3,v4] (.node [v138,v8,v0,v1,v2,v3,v4] (.node [v138,v136,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v138,v396,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v136,v137,v0,v2,v3,v4] (.node [v155,v8,v0,v1,v2,v3,v4] (.node [v138,v0,v1,v2,v3,v4,v317] (.node [v138,v0,v1,v2,v3,v4,v5] (.node [v138,v0,v1,v28,v2,v3,v4] (.node [v138,v0,v384,v1,v2,v3,v4] .nil .nil) .nil) (.node [v138,v0,v1,v2,v3,v4,v404] .nil .nil)) (.node [v158,v8,v0,v1,v2,v3,v4] (.node [v138,v153,v1,v2,v3,v4,v5] (.node [v138,v153,v1,v2,v3,v4] .nil .nil) .nil) (.node [v158,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v858,v0,v1,v2,v3,v4,v5] (.node [v859,v0,v1,v2,v3,v4,v5] (.node [v860,v0,v1,v2,v3,v4,v5] (.node [v155,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v861,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v136,v253,v0,v1,v2,v3,v4] (.node [v136,v8,v0,v1,v2,v3,v4] (.node [v862,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v136,v137,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v169,v8,v0,v1,v2,v3,v4] (.node [v136,v0,v1,v2,v3,v4,v5] (.node [v136,v0,v384,v2,v3,v4,v5] (.node [v136,v396,v0,v1,v2,v3,v4] (.node [v136,v137,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v136,v0,v1,v28,v2,v3,v4] .nil .nil)) (.node [v166,v8,v0,v1,v2,v3,v4] (.node [v136,v0,v1,v2,v3,v4,v286] (.node [v136,v0,v1,v2,v3,v4,v385] .nil .nil) .nil) (.node [v166,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v8,v175,v0,v1,v2,v3,v4] (.node [v8,v248,v0,v1,v2,v3,v4] (.node [v8,v8,v0,v1,v2,v3,v4] (.node [v169,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v8,v252,v0,v1,v2,v3,v4] .nil .nil)) (.node [v8,v177,v0,v1,v2,v3,v4] (.node [v8,v173,v0,v1,v2,v3,v4] .nil .nil) (.node [v8,v171,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v138,v0,v153,v1,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v8,v200,v0,v1,v2,v3,v4] (.node [v8,v182,v0,v1,v2,v3,v4] (.node [v8,v183,v0,v1,v2,v3,v4] (.node [v8,v172,v0,v1,v2,v3,v4] (.node [v8,v185,v0,v1,v2,v3,v4] (.node [v8,v208,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v8,v249,v0,v1,v2,v3,v4] .nil .nil)) (.node [v8,v187,v0,v1,v2,v3,v4] (.node [v8,v189,v0,v1,v2,v3,v4] (.node [v8,v38,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v8,v178,v0,v1,v2,v3,v4] .nil .nil))) (.node [v8,v195,v0,v1,v2,v3,v4] (.node [v8,v184,v0,v1,v2,v3,v4] (.node [v8,v182,v0,v1,v3,v4,v5] (.node [v8,v182,v0,v1,v3,v4] .nil .nil) .nil) (.node [v8,v188,v0,v1,v2,v3,v4] .nil .nil)) (.node [v8,v137,v0,v1,v2,v3,v4] (.node [v8,v174,v0,v1,v2,v3,v4] (.node [v8,v186,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v8,v180,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v8,v0,v181,v1,v2,v3,v4] (.node [v8,v0,v190,v1,v2,v3,v4] (.node [v8,v159,v0,v1,v2,v3,v4] (.node [v8,v396,v0,v1,v2,v3,v4] (.node [v8,v199,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v8,v0,v150,v1,v2,v3,v4] .nil .nil)) (.node [v8,v0,v176,v1,v2,v3,v4] (.node [v8,v0,v209,v1,v2,v3,v4] (.node [v8,v0,v202,v1,v2,v3,v4] .nil .nil) .nil) (.node [v8,v0,v153,v1,v2,v3,v4] .nil .nil))) (.node [v8,v0,v1,v156,v2,v3,v4] (.node [v8,v0,v384,v1,v2,v3,v4] (.node [v8,v0,v197,v1,v2,v3,v4] (.node [v8,v0,v204,v1,v2,v3,v4] .nil .nil) .nil) (.node [v8,v0,v147,v1,v2,v3,v4] .nil .nil)) (.node [v8,v0,v1,v28,v2,v3,v4] (.node [v8,v0,v1,v206,v2,v3,v4] (.node [v8,v0,v1,v68,v2,v3,v4] .nil .nil) .nil) (.node [v8,v0,v1,v28,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v8,v0,v1,v2,v3,v4,v385] (.node [v8,v0,v1,v2,v3,v292,v4] (.node [v8,v0,v1,v2,v318,v3,v4] (.node [v8,v0,v1,v2,v203,v3,v4] (.node [v8,v0,v1,v2,v196,v3,v4] (.node [v8,v0,v1,v2,v2,v3,v4] .nil .nil) .nil) (.node [v8,v0,v1,v2,v216,v3,v4] .nil .nil)) (.node [v8,v0,v1,v2,v3,v201,v4] (.node [v8,v0,v1,v2,v3,v167,v4] (.node [v8,v0,v1,v2,v143,v3,v4] .nil .nil) .nil) (.node [v8,v0,v1,v2,v3,v205,v4] .nil .nil))) (.node [v8,v0,v1,v2,v3,v4,v198] (.node [v8,v0,v1,v2,v3,v4,v170] (.node [v8,v0,v1,v2,v3,v4] (.node [v8,v0,v1,v2,v3,v145,v4] .nil .nil) .nil) (.node [v8,v0,v1,v2,v3,v4,v133] .nil .nil)) (.node [v8,v0,v1,v2,v3,v4,v5] (.node [v8,v0,v1,v2,v3,v4,v96] (.node [v8,v0,v1,v2,v3,v4,v83] .nil .nil) .nil) (.node [v8,v0,v1,v2,v3,v4,v404] .nil .nil)))) (.node [v23,v0,v1,v2,v3,v4] (.node [v8,v0,v1,v2,v3,v4,v81] (.node [v8,v0,v1,v2,v3,v4,v286] (.node [v8,v0,v1,v2,v3,v4,v317] (.node [v8,v0,v1,v2,v3,v4,v94] .nil .nil) .nil) (.node [v8,v0,v1,v2,v3,v4,v128] .nil .nil)) (.node [v21,v0,v1,v2,v3,v4,v5] (.node [v21,v0,v1,v2,v3,v4] (.node [v21,v0,v1,v2,v196,v3,v4] .nil .nil) .nil) (.node [v23,v0,v1,v2,v203,v3,v4] .nil .nil))) (.node [v248,v249,v0,v1,v2,v4,v5] (.node [v248,v249,v0,v1,v2,v3,v4] (.node [v863,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v248,v249,v0,v1,v2,v4] .nil .nil)) (.node [v248,v0,v1,v28,v2,v3,v4] (.node [v248,v184,v0,v1,v2,v4,v5] .nil .nil) (.node [v248,v0,v1,v2,v318,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v8,v0,v1,v28,v3,v4,v5] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v8,v253,v0,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v864,v0,v1,v2,v3,v4,v5] (.node [v252,v0,v1,v2,v216,v3,v5] (.node [v252,v253,v0,v1,v2,v3] (.node [v865,v0,v1,v2,v3,v4,v5] (.node [v248,v0,v1,v2,v4,v5,v81] (.node [v248,v0,v1,v2,v3,v4,v317] .nil .nil) .nil) (.node [v252,v171,v0,v1,v2,v3,v5] .nil .nil)) (.node [v252,v178,v0,v1,v2,v3,v5] (.node [v252,v253,v0,v1,v2,v3,v5] (.node [v252,v253,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v252,v0,v1,v28,v2,v3,v4] .nil .nil))) (.node [v866,v0,v1,v2,v3,v4,v5] (.node [v252,v0,v1,v2,v3,v4,v286] (.node [v252,v0,v1,v2,v3,v4,v5] (.node [v252,v0,v1,v2,v3,v292,v5] .nil .nil) .nil) (.node [v252,v0,v1,v2,v3,v83,v5] .nil .nil)) (.node [v20,v0,v1,v2,v3,v4,v5] (.node [v20,v0,v1,v2,v3,v4,v83] (.node [v20,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v867,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v868,v0,v1,v2,v3,v4,v5] (.node [v25,v0,v1,v2,v3,v4] (.node [v26,v0,v1,v2,v3,v4,v5] (.node [v26,v0,v1,v2,v3,v4] (.node [v869,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v26,v0,v1,v2,v3,v4,v128] .nil .nil)) (.node [v870,v0,v1,v2,v3,v4,v5] (.node [v25,v0,v1,v2,v3,v4,v81] (.node [v25,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v871,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v872,v0,v1,v2,v3,v4,v5] (.node [v873,v0,v1,v2,v3,v4,v5] (.node [v874,v0,v1,v2,v3,v4,v5] (.node [v875,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v876,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v877,v0,v1,v2,v3,v4,v5] (.node [v878,v0,v1,v2,v3,v4,v5] (.node [v879,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v880,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v881,v0,v1,v2,v3,v4,v5] (.node [v175,v0,v1,v28,v2,v3,v4] (.node [v175,v171,v0,v1,v2,v3,v5] (.node [v882,v0,v1,v2,v3,v4,v5] (.node [v883,v0,v1,v2,v3,v4,v5] (.node [v884,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v175,v173,v0,v1,v2,v3,v5] .nil .nil)) (.node [v175,v0,v176,v1,v2,v3,v5] (.node [v175,v199,v1,v2,v3,v4,v5] (.node [v175,v178,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v175,v0,v197,v1,v2,v3,v5] .nil .nil))) (.node [v175,v176,v1,v2,v3,v4,v5] (.node [v175,v0,v1,v2,v3,v133,v5] (.node [v175,v0,v1,v2,v3,v4,v5] (.node [v175,v0,v1,v2,v216,v3,v5] .nil .nil) .nil) (.node [v175,v0,v1,v2,v3,v83,v5] .nil .nil)) (.node [v885,v0,v1,v2,v3,v4,v5] (.node [v886,v0,v1,v2,v3,v4,v5] (.node [v175,v176,v1,v2,v3,v5] .nil .nil) .nil) (.node [v887,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v173,v0,v197,v2,v3,v4,v5] (.node [v173,v174,v0,v1,v2,v3,v5] (.node [v888,v0,v1,v2,v3,v4,v5] (.node [v889,v0,v1,v2,v3,v4,v5] (.node [v890,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v891,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v173,v199,v0,v1,v2,v3,v5] (.node [v173,v174,v0,v2,v3,v5] (.node [v173,v174,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v173,v0,v181,v2,v3,v4,v5] .nil .nil))) (.node [v892,v0,v1,v2,v3,v4,v5] (.node [v173,v0,v1,v2,v3,v198,v5] (.node [v173,v0,v1,v2,v3,v4,v5] (.node [v173,v0,v1,v28,v2,v3,v4] .nil .nil) .nil) (.node [v173,v0,v2,v3,v4,v5,v128] .nil .nil)) (.node [v270,v0,v1,v28,v2,v3,v4] (.node [v893,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v270,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v894,v0,v1,v2,v3,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v171,v0,v1,v2,v216,v4,v5] (.node [v177,v0,v1,v3,v4,v5,v81] (.node [v177,v0,v1,v206,v3,v4,v5] (.node [v177,v178,v0,v1,v3,v4,v5] (.node [v177,v178,v0,v1,v2,v3,v5] (.node [v177,v183,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v177,v178,v0,v1,v3,v5] .nil .nil)) (.node [v177,v0,v1,v2,v3,v4,v5] (.node [v177,v0,v1,v2,v216,v3,v5] (.node [v177,v0,v1,v28,v2,v3,v4] .nil .nil) .nil) (.node [v177,v0,v1,v2,v3,v83,v5] .nil .nil))) (.node [v171,v172,v0,v1,v2,v5] (.node [v171,v172,v0,v1,v2,v3,v5] (.node [v895,v0,v1,v2,v3,v4,v5] (.node [v275,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v171,v172,v0,v1,v2,v4,v5] .nil .nil)) (.node [v171,v0,v1,v206,v2,v3,v5] (.node [v171,v199,v0,v1,v2,v3,v5] (.node [v171,v174,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v171,v0,v1,v28,v2,v3,v4] .nil .nil)))) (.node [v253,v249,v0,v1,v2,v3,v4] (.node [v896,v0,v1,v2,v3,v4,v5] (.node [v171,v0,v1,v2,v3,v96,v5] (.node [v171,v0,v1,v2,v3,v198,v5] (.node [v171,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v171,v0,v1,v2,v3,v5,v286] .nil .nil)) (.node [v27,v0,v1,v2,v3,v5] (.node [v27,v0,v1,v2,v3,v4,v5] (.node [v27,v0,v1,v2,v3,v201,v5] .nil .nil) .nil) (.node [v897,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v253,v0,v1,v2,v3,v4,v5] (.node [v253,v0,v1,v28,v2,v3,v4] (.node [v253,v0,v384,v1,v2,v3,v4] (.node [v253,v0,v153,v1,v2,v3,v4] .nil .nil) .nil) (.node [v253,v0,v1,v2,v3,v292,v4] .nil .nil)) (.node [v253,v0,v1,v2,v3,v4,v317] (.node [v253,v0,v1,v2,v3,v4,v404] .nil .nil) (.node [v253,v0,v1,v2,v3,v5,v286] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v898,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v3,v5] (.node [v6,v0,v1,v2,v3,v4,v5] (.node [v899,v0,v1,v2,v3,v4,v5] (.node [v900,v0,v1,v2,v3,v4,v5] (.node [v901,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v902,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v903,v0,v1,v2,v3,v4,v5] (.node [v6,v0,v1,v2,v3,v5,v128] (.node [v6,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v33,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v904,v0,v1,v2,v3,v4,v5] (.node [v905,v0,v1,v2,v3,v4,v5] (.node [v906,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v3,v5,v81] .nil .nil) .nil) (.node [v907,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v908,v0,v1,v2,v3,v4,v5] (.node [v909,v0,v1,v2,v3,v4,v5] (.node [v910,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v911,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v208,v0,v1,v2,v3,v4,v5] (.node [v208,v185,v0,v1,v2,v4,v5] (.node [v912,v0,v1,v2,v3,v4,v5] (.node [v913,v0,v1,v2,v3,v4,v5] (.node [v914,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v915,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v208,v0,v204,v1,v2,v4,v5] (.node [v208,v0,v209,v1,v2,v4,v5] (.node [v208,v200,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v208,v0,v1,v28,v2,v3,v4] .nil .nil))) (.node [v916,v0,v1,v2,v3,v4,v5] (.node [v208,v209,v1,v2,v4,v5] (.node [v208,v209,v1,v2,v3,v4,v5] (.node [v208,v0,v1,v2,v201,v4,v5] .nil .nil) .nil) (.node [v917,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v918,v0,v1,v2,v3,v4,v5] (.node [v919,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v920,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v921,v0,v1,v2,v3,v4,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v177,v171,v0,v1,v2,v3,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v248,v0,v1,v2,v3,v4,v5] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v172,v0,v1,v2,v216,v3,v5] (.node [v185,v0,v1,v2,v3,v4,v5] (.node [v185,v200,v0,v1,v2,v4,v5] (.node [v185,v186,v0,v2,v3,v4,v5] (.node [v185,v186,v0,v1,v2,v4,v5] (.node [v185,v184,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v185,v186,v0,v2,v4,v5] .nil .nil)) (.node [v185,v0,v1,v2,v216,v4,v5] (.node [v185,v0,v1,v28,v2,v3,v4] (.node [v185,v0,v204,v2,v3,v4,v5] .nil .nil) .nil) (.node [v185,v0,v1,v2,v3,v66,v5] .nil .nil))) (.node [v300,v0,v1,v2,v3,v4,v5] (.node [v185,v0,v1,v2,v4,v5,v81] (.node [v185,v0,v1,v2,v205,v4,v5] (.node [v185,v0,v1,v2,v3,v69,v5] .nil .nil) .nil) (.node [v922,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v172,v0,v204,v1,v2,v4,v5] (.node [v923,v0,v1,v2,v3,v4,v5] (.node [v924,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v172,v0,v1,v28,v2,v3,v4] .nil .nil)))) (.node [v249,v137,v0,v1,v2,v3,v4] (.node [v31,v0,v1,v2,v3,v4,v5] (.node [v925,v0,v1,v2,v3,v4,v5] (.node [v172,v0,v1,v2,v4,v96,v5] (.node [v172,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v926,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v304,v0,v1,v28,v2,v3,v4] (.node [v31,v0,v1,v2,v4,v5] (.node [v31,v0,v1,v2,v4,v198,v5] .nil .nil) .nil) (.node [v304,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v249,v0,v1,v2,v3,v4,v5] (.node [v249,v0,v1,v2,v30,v3,v5] (.node [v249,v0,v1,v28,v2,v3,v4] (.node [v249,v396,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v249,v0,v1,v2,v318,v3,v4] .nil .nil)) (.node [v249,v0,v1,v2,v3,v36,v5] (.node [v249,v0,v1,v2,v3,v4,v286] (.node [v249,v0,v1,v2,v3,v4,v385] .nil .nil) .nil) (.node [v249,v0,v1,v2,v4,v5,v317] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v35,v0,v1,v216,v3,v4,v5] (.node [v927,v0,v1,v2,v3,v4,v5] (.node [v183,v0,v1,v68,v3,v4,v5] (.node [v183,v184,v0,v1,v3,v4,v5] (.node [v183,v184,v0,v1,v2,v4,v5] (.node [v269,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v183,v184,v0,v1,v4,v5] .nil .nil)) (.node [v183,v0,v1,v2,v4,v5,v81] (.node [v183,v0,v1,v2,v3,v4,v5] (.node [v183,v0,v1,v28,v2,v3,v4] .nil .nil) .nil) (.node [v183,v0,v1,v3,v4,v83,v5] .nil .nil))) (.node [v34,v0,v1,v2,v4,v5,v128] (.node [v34,v0,v1,v2,v3,v4,v5] (.node [v928,v0,v1,v2,v3,v4,v5] (.node [v929,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v34,v0,v1,v2,v4,v5] .nil .nil)) (.node [v310,v0,v1,v2,v3,v4,v5] (.node [v930,v0,v1,v2,v3,v4,v5] (.node [v931,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v35,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v932,v0,v1,v2,v3,v4,v5] (.node [v933,v0,v1,v2,v3,v4,v5] (.node [v37,v0,v1,v2,v3,v4] (.node [v37,v0,v1,v2,v216,v3,v4] (.node [v35,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v37,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v934,v0,v1,v2,v3,v4,v5] (.node [v935,v0,v1,v2,v3,v4,v5] (.node [v936,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v937,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v938,v0,v1,v2,v3,v4,v5] (.node [v939,v0,v1,v2,v3,v4,v5] (.node [v940,v0,v1,v2,v3,v4,v5] (.node [v941,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v942,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v38,v180,v1,v2,v3,v4,v5] (.node [v943,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v38,v0,v181,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v944,v0,v1,v2,v3,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v189,v0,v190,v1,v3,v4,v5] (.node [v324,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v129,v5] (.node [v38,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v124,v3,v4] (.node [v38,v0,v1,v2,v123,v3,v5] .nil .nil) .nil) (.node [v38,v0,v1,v2,v3,v4,v130] .nil .nil)) (.node [v38,v2,v3,v4,v5,v128] (.node [v38,v1,v2,v3,v4,v5,v128] (.node [v38,v0,v2,v3,v4,v5,v128] .nil .nil) .nil) (.node [v325,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v945,v0,v1,v2,v3,v4,v5] (.node [v946,v0,v1,v2,v3,v4,v5] (.node [v327,v0,v1,v2,v3,v4,v5] (.node [v328,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v947,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v189,v187,v0,v1,v3,v4,v5] (.node [v948,v0,v1,v2,v3,v4,v5] (.node [v949,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v189,v195,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v331,v0,v1,v2,v3,v4,v5] (.node [v189,v0,v1,v2,v3,v4,v119] (.node [v189,v0,v1,v2,v115,v3,v4] (.node [v189,v0,v1,v28,v2,v3,v4] (.node [v189,v0,v202,v1,v3,v4,v5] .nil .nil) .nil) (.node [v189,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v189,v190,v1,v3,v4,v5] (.node [v189,v190,v1,v2,v3,v4,v5] (.node [v189,v0,v1,v196,v3,v4,v5] .nil .nil) .nil) (.node [v331,v0,v1,v28,v2,v3,v4] .nil .nil))) (.node [v950,v0,v1,v2,v3,v4,v5] (.node [v951,v0,v1,v2,v3,v4,v5] (.node [v952,v0,v1,v2,v3,v4,v5] (.node [v953,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v954,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v187,v188,v0,v1,v3,v4,v5] (.node [v955,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v187,v188,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v178,v0,v1,v2,v3,v4,v5] (.node [v956,v0,v1,v2,v3,v4,v5] (.node [v187,v0,v1,v2,v3,v4,v5] (.node [v187,v0,v1,v28,v2,v3,v4] (.node [v187,v0,v202,v2,v3,v4,v5] (.node [v187,v195,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v187,v0,v1,v2,v73,v3,v4] .nil .nil)) (.node [v333,v0,v1,v28,v2,v3,v4] (.node [v187,v0,v1,v203,v3,v4,v5] (.node [v187,v0,v1,v2,v3,v4,v78] .nil .nil) .nil) (.node [v333,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v178,v174,v0,v1,v2,v3,v5] (.node [v957,v0,v1,v2,v3,v4,v5] (.node [v958,v0,v1,v2,v3,v4,v5] (.node [v959,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v960,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v178,v0,v1,v28,v2,v3,v4] (.node [v178,v0,v1,v206,v2,v3,v5] (.node [v178,v199,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v178,v0,v1,v2,v51,v3,v4] .nil .nil)))) (.node [v961,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v28,v2,v3] (.node [v178,v0,v1,v2,v3,v5,v286] (.node [v178,v0,v1,v2,v3,v198,v5] (.node [v178,v0,v1,v2,v3,v4,v53] .nil .nil) .nil) (.node [v178,v0,v1,v3,v4,v83,v5] .nil .nil)) (.node [v45,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v28,v2,v3,v5] (.node [v45,v0,v1,v28,v2,v3,v4] .nil .nil) .nil) (.node [v45,v0,v1,v2,v3,v5] .nil .nil))) (.node [v193,v0,v1,v2,v3,v4,v5] (.node [v182,v0,v1,v3,v4,v5,v94] (.node [v182,v0,v1,v2,v3,v4,v5] (.node [v182,v0,v1,v28,v2,v3,v4] .nil .nil) .nil) (.node [v194,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v184,v0,v209,v1,v2,v4,v5] (.node [v192,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v184,v0,v204,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v187,v188,v0,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v38,v0,v1,v28,v2,v3,v4] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v47,v0,v1,v2,v3,v4,v5] (.node [v44,v0,v1,v2,v3,v4,v5] (.node [v184,v0,v1,v2,v201,v4,v5] (.node [v184,v0,v1,v2,v3,v4,v5] (.node [v184,v0,v1,v56,v2,v3,v4] (.node [v184,v0,v1,v28,v2,v3,v4] .nil .nil) .nil) (.node [v184,v0,v1,v2,v3,v4,v59] .nil .nil)) (.node [v962,v0,v1,v2,v3,v4,v5] (.node [v184,v0,v1,v3,v4,v5,v81] (.node [v184,v0,v1,v2,v4,v5,v317] .nil .nil) .nil) (.node [v345,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v963,v0,v1,v2,v3,v4,v5] (.node [v348,v0,v1,v2,v3,v4,v5] (.node [v44,v0,v1,v3,v4,v5,v128] (.node [v44,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v964,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v47,v0,v1,v28,v2,v4] (.node [v47,v0,v1,v28,v2,v3,v4] (.node [v191,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v47,v0,v1,v28,v2,v4,v5] .nil .nil)))) (.node [v335,v0,v1,v2,v3,v4,v5] (.node [v965,v0,v1,v2,v3,v4,v5] (.node [v966,v0,v1,v2,v3,v4,v5] (.node [v967,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v968,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v969,v0,v1,v2,v3,v4,v5] (.node [v970,v0,v1,v2,v3,v4,v5] (.node [v971,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v335,v0,v1,v28,v2,v3,v4] .nil .nil))) (.node [v188,v0,v1,v72,v2,v4,v5] (.node [v188,v0,v202,v1,v3,v4,v5] (.node [v188,v186,v0,v2,v3,v4,v5] (.node [v972,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v188,v0,v204,v2,v3,v4,v5] .nil .nil)) (.node [v188,v0,v1,v2,v79,v4,v5] (.node [v188,v0,v1,v2,v3,v4,v5] (.node [v188,v0,v1,v28,v2,v3,v4] .nil .nil) .nil) (.node [v188,v0,v2,v203,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v973,v0,v1,v2,v3,v4,v5] (.node [v195,v0,v1,v2,v3,v4,v5] (.node [v195,v200,v1,v2,v3,v4,v5] (.node [v362,v0,v1,v28,v2,v3,v4] (.node [v974,v0,v1,v2,v3,v4,v5] (.node [v975,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v362,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v195,v0,v1,v116,v2,v4,v5] (.node [v195,v0,v202,v1,v3,v4,v5] (.node [v195,v0,v190,v1,v3,v4,v5] .nil .nil) .nil) (.node [v195,v0,v1,v28,v2,v3,v4] .nil .nil))) (.node [v195,v1,v196,v3,v4,v5] (.node [v195,v209,v1,v2,v3,v4,v5] (.node [v195,v0,v1,v196,v3,v4,v5] (.node [v195,v0,v1,v2,v120,v4,v5] .nil .nil) .nil) (.node [v195,v1,v2,v196,v3,v4,v5] .nil .nil)) (.node [v976,v0,v1,v2,v3,v4,v5] (.node [v977,v0,v1,v2,v3,v4,v5] (.node [v366,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v371,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v186,v0,v1,v2,v3,v4,v5] (.node [v978,v0,v1,v2,v3,v4,v5] (.node [v342,v0,v1,v2,v3,v4,v5] (.node [v343,v0,v1,v2,v3,v4,v5] (.node [v370,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v979,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v186,v0,v204,v1,v2,v4,v5] (.node [v186,v0,v202,v2,v3,v4,v5] (.node [v980,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v186,v0,v1,v28,v2,v3,v4] .nil .nil))) (.node [v981,v0,v1,v2,v3,v4,v5] (.node [v982,v0,v1,v2,v3,v4,v5] (.node [v983,v0,v1,v2,v3,v4,v5] (.node [v186,v0,v2,v3,v205,v4,v5] .nil .nil) .nil) (.node [v984,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v174,v0,v197,v1,v2,v3,v5] (.node [v174,v0,v176,v1,v2,v3,v5] .nil .nil) (.node [v174,v0,v1,v61,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v361,v0,v1,v2,v3,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v180,v0,v1,v28,v2,v3,v4] (.node [v137,v0,v153,v1,v2,v3,v4] (.node [v174,v0,v1,v2,v3,v83,v5] (.node [v174,v0,v1,v2,v3,v4,v65] (.node [v174,v0,v1,v2,v3,v4,v5] (.node [v174,v0,v1,v2,v216,v3,v5] .nil .nil) .nil) (.node [v174,v0,v1,v2,v3,v133,v5] .nil .nil)) (.node [v985,v0,v1,v2,v3,v4,v5] (.node [v308,v0,v1,v2,v3,v4,v5] (.node [v174,v0,v2,v3,v4,v198,v5] .nil .nil) .nil) (.node [v986,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v137,v0,v1,v2,v3,v4,v317] (.node [v137,v0,v1,v2,v3,v4,v5] (.node [v137,v0,v1,v28,v2,v3,v4] (.node [v137,v0,v384,v1,v2,v3,v4] .nil .nil) .nil) (.node [v137,v0,v1,v2,v3,v4,v404] .nil .nil)) (.node [v987,v0,v1,v2,v3,v4,v5] (.node [v988,v0,v1,v2,v3,v4,v5] (.node [v137,v0,v2,v3,v4,v5,v385] .nil .nil) .nil) (.node [v180,v0,v181,v2,v3,v4,v5] .nil .nil)))) (.node [v989,v0,v1,v2,v3,v4,v5] (.node [v990,v0,v1,v2,v3,v4,v5] (.node [v180,v181,v1,v2,v3,v4,v5] (.node [v180,v0,v2,v3,v4,v5,v128] (.node [v180,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v180,v181,v2,v3,v4,v5] .nil .nil)) (.node [v54,v0,v2,v3,v4,v5] (.node [v54,v0,v1,v2,v3,v4,v5] (.node [v991,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v54,v0,v2,v3,v4,v5,v81] .nil .nil))) (.node [v992,v0,v1,v2,v3,v4,v5] (.node [v993,v0,v1,v2,v3,v4,v5] (.node [v163,v0,v1,v2,v3,v4,v5] (.node [v994,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v995,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v996,v0,v1,v2,v3,v4,v5] (.node [v997,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v998,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v999,v0,v1,v2,v3,v4,v5] (.node [v200,v0,v1,v2,v3,v4,v5] (.node [v1000,v0,v1,v2,v3,v4,v5] (.node [v64,v0,v1,v2,v3,v4,v5] (.node [v64,v0,v1,v2,v3,v4] (.node [v64,v0,v204,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1001,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v200,v0,v204,v1,v2,v4,v5] (.node [v200,v0,v209,v1,v2,v4,v5] (.node [v1002,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v200,v0,v1,v28,v2,v3,v4] .nil .nil))) (.node [v1003,v0,v1,v2,v3,v4,v5] (.node [v200,v1,v2,v3,v201,v4,v5] (.node [v200,v190,v1,v2,v3,v4,v5] (.node [v200,v0,v1,v2,v201,v4,v5] .nil .nil) .nil) (.node [v200,v1,v2,v201,v4,v5] .nil .nil)) (.node [v1004,v0,v1,v2,v3,v4,v5] (.node [v1005,v0,v1,v2,v3,v4,v5] (.node [v1006,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1007,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v199,v0,v1,v2,v216,v3,v5] (.node [v199,v0,v176,v1,v2,v3,v5] (.node [v1008,v0,v1,v2,v3,v4,v5] (.node [v1009,v0,v1,v2,v3,v4,v5] (.node [v1010,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1011,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v199,v0,v197,v1,v2,v3,v5] (.node [v199,v0,v134,v1,v2,v3,v4] (.node [v199,v0,v109,v2,v3,v4,v5] .nil .nil) .nil) (.node [v199,v0,v1,v28,v2,v3,v4] .nil .nil))) (.node [v199,v0,v2,v3,v4,v104,v5] (.node [v199,v0,v1,v2,v3,v133,v5] (.node [v199,v0,v1,v2,v3,v4,v102] (.node [v199,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v199,v0,v1,v2,v3,v83,v5] .nil .nil)) (.node [v199,v1,v2,v3,v133,v5] (.node [v199,v1,v2,v3,v4,v133,v5] .nil .nil) (.node [v272,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v1012,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v174,v0,v1,v28,v2,v3,v4] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v184,v0,v1,v68,v2,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v185,v172,v0,v1,v2,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v159,v0,v1,v2,v3,v4,v5] (.node [v396,v0,v1,v28,v2,v3,v4] (.node [v401,v0,v1,v2,v3,v4,v5] (.node [v1013,v0,v1,v2,v3,v4,v5] (.node [v1014,v0,v1,v2,v3,v4,v5] (.node [v284,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v402,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v396,v0,v153,v1,v2,v3,v4] (.node [v1015,v0,v1,v2,v3,v4,v5] (.node [v1016,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v396,v0,v384,v1,v2,v3,v4] .nil .nil))) (.node [v396,v1,v2,v3,v4,v404] (.node [v396,v0,v1,v2,v3,v4,v317] (.node [v396,v0,v1,v2,v3,v4,v404] (.node [v396,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v396,v1,v2,v3,v4,v5,v404] .nil .nil)) (.node [v1017,v0,v1,v2,v3,v4,v5] (.node [v1018,v0,v1,v2,v3,v4,v5] (.node [v1019,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v403,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1020,v1,v2,v3,v4,v5] (.node [v49,v0,v1,v2,v3,v4,v5] (.node [v1021,v0,v1,v2,v3,v4,v5] (.node [v1022,v0,v1,v2,v3,v4,v5] (.node [v1023,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v407,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v0,v1,v2,v3,v4,v5] (.node [v49,v1,v2,v3,v4,v5,v81] (.node [v49,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1024,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1025,v1,v2,v3,v4,v5] (.node [v0,v150,v1,v2,v3,v4,v5] (.node [v0,v1026,v1,v2,v3,v4,v5] (.node [v0,v1027,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1028,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1029,v1,v2,v3,v4,v5] (.node [v0,v265,v1,v2,v3,v4,v5] (.node [v0,v139,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1030,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v0,v1031,v1,v2,v3,v4,v5] (.node [v0,v1032,v1,v2,v3,v4,v5] (.node [v0,v103,v1,v2,v3,v4] (.node [v0,v1033,v1,v2,v3,v4,v5] (.node [v0,v1034,v1,v2,v3,v4,v5] (.node [v0,v257,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v103,v209,v1,v2,v3,v4] .nil .nil)) (.node [v0,v397,v1,v2,v3,v4,v5] (.node [v0,v1035,v1,v2,v3,v4,v5] (.node [v0,v103,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v293,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1036,v1,v2,v3,v4,v5] (.node [v0,v67,v1,v2,v3,v4,v5] (.node [v0,v67,v202,v1,v2,v3,v5] (.node [v0,v1037,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v67,v1,v2,v3,v5] .nil .nil)) (.node [v0,v108,v1,v2,v3,v5] (.node [v0,v108,v1,v2,v3,v4,v5] (.node [v0,v108,v190,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1038,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v190,v1,v28,v2,v3,v4] (.node [v0,v1039,v1,v2,v3,v4,v5] (.node [v0,v326,v1,v2,v3,v4,v5] (.node [v0,v1040,v1,v2,v3,v4,v5] (.node [v0,v107,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1041,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v332,v1,v2,v3,v4,v5] (.node [v0,v332,v1,v28,v2,v3,v4] (.node [v0,v1042,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1043,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1044,v1,v2,v3,v4,v5] (.node [v0,v441,v1,v2,v3,v4,v5] (.node [v0,v190,v1,v2,v3,v118,v5] (.node [v0,v190,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v337,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v444,v1,v2,v3,v4,v5] (.node [v0,v444,v1,v28,v2,v3,v4] .nil .nil) (.node [v0,v202,v204,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v0,v1045,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v209,v1,v2,v4,v5,v81] (.node [v0,v376,v1,v2,v3,v4,v5] (.node [v0,v202,v203,v3,v4,v5] (.node [v0,v202,v1,v203,v3,v4,v5] (.node [v0,v202,v1,v2,v3,v77,v5] (.node [v0,v202,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v202,v2,v203,v3,v4,v5] .nil .nil)) (.node [v0,v1046,v1,v2,v3,v4,v5] (.node [v0,v1047,v1,v2,v3,v4,v5] (.node [v0,v1048,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v448,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1049,v1,v2,v3,v4,v5] (.node [v0,v452,v1,v2,v3,v4,v5] (.node [v0,v443,v1,v2,v3,v4,v5] (.node [v0,v364,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1050,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v209,v1,v2,v3,v4,v5] (.node [v0,v209,v1,v28,v2,v3,v4] (.node [v0,v1051,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v209,v1,v2,v3,v4,v114] .nil .nil)))) (.node [v0,v1052,v1,v2,v3,v4,v5] (.node [v0,v176,v1,v28,v2,v3,v4] (.node [v0,v1053,v1,v2,v3,v4,v5] (.node [v0,v1054,v1,v2,v3,v4,v5] (.node [v0,v305,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v449,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1055,v1,v2,v3,v4,v5] (.node [v0,v176,v1,v2,v3,v198,v5] (.node [v0,v176,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1056,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1057,v1,v2,v3,v4,v5] (.node [v0,v153,v1,v2,v3,v4,v385] (.node [v0,v153,v1,v2,v3,v4,v5] (.node [v0,v153,v1,v28,v2,v3,v4] .nil .nil) .nil) (.node [v0,v153,v1,v2,v3,v4,v286] .nil .nil)) (.node [v0,v181,v1,v28,v2,v3,v4] (.node [v0,v1058,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v181,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v204,v1,v28,v2,v3,v4] (.node [v0,v109,v2,v3,v4,v5] (.node [v0,v1059,v1,v2,v3,v4,v5] (.node [v0,v1060,v1,v2,v3,v4,v5] (.node [v0,v60,v1,v2,v3,v4,v5] (.node [v0,v267,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v152,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1061,v1,v2,v3,v4,v5] (.node [v0,v1062,v1,v2,v3,v4,v5] (.node [v0,v1063,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v109,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1064,v1,v2,v3,v4,v5] (.node [v0,v1065,v1,v2,v3,v4,v5] (.node [v0,v134,v1,v2,v3,v4,v5] (.node [v0,v134,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1066,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1067,v1,v2,v3,v4,v5] (.node [v0,v1068,v1,v2,v3,v4,v5] (.node [v0,v1069,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1070,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v377,v1,v2,v3,v4,v5] (.node [v0,v204,v1,v2,v4,v5,v81] (.node [v0,v204,v1,v2,v3,v4,v70] (.node [v0,v204,v1,v2,v3,v4,v5] (.node [v0,v204,v1,v2,v216,v4,v5] .nil .nil) .nil) (.node [v0,v204,v1,v2,v205,v4,v5] .nil .nil)) (.node [v0,v1071,v1,v2,v3,v4,v5] (.node [v0,v204,v2,v205,v4,v5] (.node [v0,v204,v2,v3,v205,v4,v5] .nil .nil) .nil) (.node [v0,v1072,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1073,v1,v2,v3,v4,v5] (.node [v0,v1074,v1,v2,v3,v4,v5] (.node [v0,v1075,v1,v2,v3,v4,v5] (.node [v0,v306,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1076,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1077,v1,v2,v3,v4,v5] (.node [v0,v1078,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v197,v1,v28,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v181,v2,v3,v4,v198,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v0,v202,v1,v28,v2,v3,v4] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v1079,v1,v2,v3,v4,v5] (.node [v0,v1080,v1,v2,v3,v4,v5] (.node [v0,v1081,v1,v2,v3,v4,v5] (.node [v0,v197,v2,v3,v198,v5] (.node [v0,v197,v2,v3,v4,v198,v5] (.node [v0,v197,v1,v2,v3,v198,v5] .nil .nil) .nil) (.node [v0,v1082,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1083,v1,v2,v3,v4,v5] (.node [v0,v470,v1,v2,v3,v4,v5] (.node [v0,v1084,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v469,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v384,v1,v2,v3,v4,v385] (.node [v0,v384,v1,v28,v2,v3,v4] (.node [v0,v1085,v1,v2,v3,v4,v5] (.node [v0,v471,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v384,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v384,v2,v3,v4,v385] (.node [v0,v384,v2,v3,v4,v5,v385] (.node [v0,v384,v1,v2,v3,v4,v286] .nil .nil) .nil) (.node [v0,v1086,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v57,v2,v3,v4,v5,v81] (.node [v0,v1087,v1,v2,v3,v4,v5] (.node [v0,v147,v1,v2,v3,v4,v5] (.node [v0,v475,v1,v2,v3,v4,v5] (.node [v0,v1088,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1089,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v57,v1,v2,v3,v4,v5] (.node [v0,v1090,v1,v2,v3,v4,v5] (.node [v0,v478,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v57,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v1091,v2,v3,v4,v5] (.node [v0,v1,v1092,v2,v3,v4,v5] (.node [v0,v1,v1093,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1094,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1095,v2,v3,v4,v5] (.node [v0,v1,v1096,v2,v3,v4,v5] (.node [v0,v1,v156,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v164,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v1,v1097,v2,v3,v4,v5] (.node [v0,v1,v1098,v2,v3,v4,v5] (.node [v0,v1,v473,v2,v3,v4,v5] (.node [v0,v1,v1099,v2,v3,v4,v5] (.node [v0,v1,v61,v2,v3,v4,v5] (.node [v0,v1,v61,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v271,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1100,v2,v3,v4,v5] (.node [v0,v1,v297,v2,v3,v4,v5] (.node [v0,v1,v1101,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1102,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v72,v2,v4,v5] (.node [v0,v1,v116,v2,v4,v5] (.node [v0,v1,v116,v2,v3,v4,v5] (.node [v0,v1,v298,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v72,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1103,v2,v3,v4,v5] (.node [v0,v1,v1104,v2,v3,v4,v5] (.node [v0,v1,v1105,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1106,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v68,v3,v4,v5,v81] (.node [v0,v1,v507,v28,v2,v3,v4] (.node [v0,v1,v461,v2,v3,v4,v5] (.node [v0,v1,v1107,v2,v3,v4,v5] (.node [v0,v1,v334,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1108,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v68,v2,v3,v4,v5] (.node [v0,v1,v68,v28,v2,v3,v4] (.node [v0,v1,v507,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v68,v2,v4,v5,v81] .nil .nil))) (.node [v0,v1,v1109,v2,v3,v4,v5] (.node [v0,v1,v1110,v2,v3,v4,v5] (.node [v0,v1,v509,v2,v3,v4,v5] (.node [v0,v1,v68,v4,v5,v81] .nil .nil) .nil) (.node [v0,v1,v1111,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1112,v2,v3,v4,v5] (.node [v0,v1,v508,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1113,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v1,v1114,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v28,v2,v2,v3,v4] (.node [v0,v1,v1115,v2,v3,v4,v5] (.node [v0,v1,v206,v2,v216,v3,v5] (.node [v0,v1,v512,v2,v3,v4,v5] (.node [v0,v1,v512,v28,v2,v3,v4] (.node [v0,v1,v1116,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v206,v28,v2,v3,v4] .nil .nil)) (.node [v0,v1,v206,v3,v4,v83,v5] (.node [v0,v1,v206,v2,v3,v83,v5] (.node [v0,v1,v206,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v206,v3,v83,v5] .nil .nil))) (.node [v0,v1,v1117,v2,v3,v4,v5] (.node [v0,v1,v1118,v2,v3,v4,v5] (.node [v0,v1,v1119,v2,v3,v4,v5] (.node [v0,v1,v515,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1120,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1121,v2,v3,v4,v5] (.node [v0,v1,v513,v2,v3,v4,v5] (.node [v0,v1,v514,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v28,v28,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v28,v2,v3,v4] (.node [v0,v1,v28,v2,v216,v3,v4] (.node [v0,v1,v28,v2,v131,v3,v4] (.node [v0,v1,v28,v2,v196,v3,v4] (.node [v0,v1,v28,v2,v126,v3,v4] .nil .nil) .nil) (.node [v0,v1,v28,v2,v203,v3,v4] .nil .nil)) (.node [v0,v1,v28,v2,v3,v205,v4] (.node [v0,v1,v28,v2,v3,v201,v4] (.node [v0,v1,v28,v2,v318,v3,v4] .nil .nil) .nil) (.node [v0,v1,v28,v2,v3,v292,v4] .nil .nil))) (.node [v0,v1,v28,v2,v3,v4,v96] (.node [v0,v1,v28,v2,v3,v4,v16] (.node [v0,v1,v28,v2,v3,v4,v198] (.node [v0,v1,v28,v2,v3,v4,v133] .nil .nil) .nil) (.node [v0,v1,v28,v2,v3,v4,v83] .nil .nil)) (.node [v0,v1,v28,v2,v3,v4,v404] (.node [v0,v1,v28,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v28,v2,v3,v4,v385] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v214,v2,v3,v4,v5] (.node [v0,v1,v28,v3,v4,v5,v94] (.node [v0,v1,v28,v2,v3,v4,v81] (.node [v0,v1,v28,v2,v3,v4,v286] (.node [v0,v1,v28,v2,v3,v4,v317] (.node [v0,v1,v28,v2,v3,v4,v17] .nil .nil) .nil) (.node [v0,v1,v28,v2,v3,v4,v128] .nil .nil)) (.node [v0,v1,v28,v2,v4,v5,v17] (.node [v0,v1,v28,v2,v3,v16,v5] (.node [v0,v1,v28,v2,v3,v16] .nil .nil) .nil) (.node [v0,v1,v28,v2,v4,v17] .nil .nil))) (.node [v0,v1,v254,v2,v3,v4,v5] (.node [v0,v1,v56,v2,v3,v4,v5] (.node [v0,v1,v56,v2,v3,v4] (.node [v0,v1,v28,v3,v4,v94] .nil .nil) .nil) (.node [v0,v1,v207,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v211,v2,v3,v4,v5] (.node [v0,v1,v212,v2,v3,v4,v5] (.node [v0,v1,v213,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v215,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v225,v3,v4,v5] (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v39,v3,v4,v5] (.node [v0,v1,v39,v2,v3,v4,v5] (.node [v0,v1,v210,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v39,v3,v4,v5,v128] .nil .nil)) (.node [v0,v1,v2,v1122,v3,v4,v5] (.node [v0,v1,v2,v1123,v3,v4,v5] (.node [v0,v1,v2,v1124,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v529,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v51,v3,v4,v5] (.node [v0,v1,v2,v227,v3,v4,v5] (.node [v0,v1,v2,v228,v3,v4,v5] (.node [v0,v1,v2,v229,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v51,v3,v4] .nil .nil)) (.node [v0,v1,v2,v1125,v3,v4,v5] (.node [v0,v1,v2,v528,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1126,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v28,v2,v3,v4,v94] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v510,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v197,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v124,v3,v4] (.node [v0,v1,v2,v1127,v3,v4,v5] (.node [v0,v1,v2,v527,v3,v4,v5] (.node [v0,v1,v2,v73,v3,v4] (.node [v0,v1,v2,v1128,v3,v4,v5] (.node [v0,v1,v2,v1129,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v73,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v360,v3,v4,v5] (.node [v0,v1,v2,v1130,v3,v4,v5] (.node [v0,v1,v2,v1131,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1132,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v821,v3,v4,v5] (.node [v0,v1,v2,v531,v3,v4,v5] (.node [v0,v1,v2,v115,v3,v4,v5] (.node [v0,v1,v2,v115,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v530,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v123,v3,v4,v5] (.node [v0,v1,v2,v1133,v3,v4,v5] (.node [v0,v1,v2,v1134,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v123,v3,v5] .nil .nil)))) (.node [v0,v1,v2,v117,v3,v4,v5] (.node [v0,v1,v2,v1135,v3,v4,v5] (.node [v0,v1,v2,v1136,v3,v4,v5] (.node [v0,v1,v2,v1137,v3,v4,v5] (.node [v0,v1,v2,v124,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1138,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v117,v196,v3,v4] (.node [v0,v1,v2,v1139,v3,v4,v5] (.node [v0,v1,v2,v1140,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v117,v3,v4] .nil .nil))) (.node [v0,v1,v2,v196,v3,v4,v5] (.node [v0,v1,v2,v368,v3,v4,v5] (.node [v0,v1,v2,v532,v3,v4,v5] (.node [v0,v1,v2,v126,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v367,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1141,v3,v4,v5] (.node [v0,v1,v2,v1142,v3,v4,v5] (.node [v0,v1,v2,v1143,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1144,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v30,v3,v5] (.node [v0,v1,v2,v216,v3,v4,v5] (.node [v0,v1,v2,v534,v3,v4,v5] (.node [v0,v1,v2,v135,v3,v4,v5] (.node [v0,v1,v2,v135,v3,v4] (.node [v0,v1,v2,v135,v203,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v131,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v203,v3,v4,v5] (.node [v0,v1,v2,v445,v3,v4,v5] (.node [v0,v1,v2,v446,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1145,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v216,v4,v96,v5] (.node [v0,v1,v2,v216,v3,v96,v5] (.node [v0,v1,v2,v216,v3,v198,v5] (.node [v0,v1,v2,v216,v3,v4,v42] .nil .nil) .nil) (.node [v0,v1,v2,v216,v3,v5,v286] .nil .nil)) (.node [v0,v1,v2,v303,v3,v4,v5] (.node [v0,v1,v2,v273,v3,v4,v5] (.node [v0,v1,v2,v216,v96,v5] .nil .nil) .nil) (.node [v0,v1,v2,v30,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v318,v3,v4,v317] (.node [v0,v1,v2,v63,v3,v4,v5] (.node [v0,v1,v2,v1146,v3,v4,v5] (.node [v0,v1,v2,v1147,v3,v4,v5] (.node [v0,v1,v2,v307,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1148,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v804,v3,v4,v5] (.node [v0,v1,v2,v63,v4,v5] (.node [v0,v1,v2,v63,v4,v198,v5] .nil .nil) .nil) (.node [v0,v1,v2,v318,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v143,v3,v4,v5] (.node [v0,v1,v2,v1149,v3,v4,v5] (.node [v0,v1,v2,v318,v4,v317] (.node [v0,v1,v2,v318,v4,v5,v317] .nil .nil) .nil) (.node [v0,v1,v2,v1150,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1151,v3,v4,v5] (.node [v0,v1,v2,v1152,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v617,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v1153,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v66,v4,v5] (.node [v0,v1,v2,v3,v1154,v4,v5] (.node [v0,v1,v2,v43,v4,v5,v128] (.node [v0,v1,v2,v43,v3,v4,v5] (.node [v0,v1,v2,v621,v3,v4,v5] (.node [v0,v1,v2,v1155,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v43,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1156,v4,v5] (.node [v0,v1,v2,v3,v1157,v4,v5] (.node [v0,v1,v2,v3,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1158,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v278,v4,v5] (.node [v0,v1,v2,v3,v1159,v4,v5] (.node [v0,v1,v2,v3,v604,v4,v5] (.node [v0,v1,v2,v3,v1160,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v167,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1161,v4,v5] (.node [v0,v1,v2,v3,v1162,v4,v5] (.node [v0,v1,v2,v3,v1163,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v277,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v818,v4,v5] (.node [v0,v1,v2,v3,v79,v4,v5] (.node [v0,v1,v2,v3,v1164,v4,v5] (.node [v0,v1,v2,v3,v603,v4,v5] (.node [v0,v1,v2,v3,v66,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1165,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1166,v4,v5] (.node [v0,v1,v2,v3,v1167,v4,v5] (.node [v0,v1,v2,v3,v1168,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1169,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v113,v4,v5] (.node [v0,v1,v2,v3,v1170,v4,v5] (.node [v0,v1,v2,v3,v1171,v4,v5] (.node [v0,v1,v2,v3,v1172,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v113,v201,v5] .nil .nil)) (.node [v0,v1,v2,v3,v132,v4,v5] (.node [v0,v1,v2,v3,v113,v5] .nil .nil) (.node [v0,v1,v2,v3,v605,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v145,v4,v5] (.node [v0,v1,v2,v3,v1173,v4,v5] (.node [v0,v1,v2,v3,v201,v4,v5] (.node [v0,v1,v2,v3,v392,v4,v5] (.node [v0,v1,v2,v3,v1174,v4,v5] (.node [v0,v1,v2,v3,v1175,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v120,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1176,v4,v5] (.node [v0,v1,v2,v3,v486,v4,v5] (.node [v0,v1,v2,v3,v1177,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1178,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v292,v4,v5] (.node [v0,v1,v2,v3,v463,v4,v5] (.node [v0,v1,v2,v3,v464,v4,v5] (.node [v0,v1,v2,v3,v1179,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v205,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v292,v286] (.node [v0,v1,v2,v3,v292,v5,v286] (.node [v0,v1,v2,v3,v292,v4,v286] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1180,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v58,v4,v5] (.node [v0,v1,v2,v3,v1181,v4,v5] (.node [v0,v1,v2,v3,v1182,v4,v5] (.node [v0,v1,v2,v3,v634,v4,v5] (.node [v0,v1,v2,v3,v650,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1183,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v40,v5] (.node [v0,v1,v2,v3,v40,v4,v5] (.node [v0,v1,v2,v3,v654,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v40,v5,v128] .nil .nil))) (.node [v0,v1,v2,v3,v4,v170,v5] (.node [v0,v1,v2,v3,v4,v4,v5] (.node [v0,v1,v2,v3,v58,v5,v81] (.node [v0,v1,v2,v3,v58,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1184,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1185,v5] (.node [v0,v1,v2,v3,v4,v1186,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1187,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1188,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v618,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v399,v5] (.node [v0,v1,v2,v3,v4,v1189,v5] (.node [v0,v1,v2,v3,v4,v1190,v5] (.node [v0,v1,v2,v3,v4,v1191,v5] (.node [v0,v1,v2,v3,v4,v36,v5] (.node [v0,v1,v2,v3,v4,v764,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1192,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1193,v5] (.node [v0,v1,v2,v3,v4,v1194,v5] (.node [v0,v1,v2,v3,v4,v1195,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v129,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1196,v5] (.node [v0,v1,v2,v3,v4,v1197,v5] (.node [v0,v1,v2,v3,v4,v1198,v5] (.node [v0,v1,v2,v3,v4,v1199,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1200,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1201,v5] (.node [v0,v1,v2,v3,v4,v1202,v5] (.node [v0,v1,v2,v3,v4,v1203,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1204,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1205,v5] (.node [v0,v1,v2,v3,v4,v118,v5] (.node [v0,v1,v2,v3,v4,v1206,v5] (.node [v0,v1,v2,v3,v4,v1207,v5] (.node [v0,v1,v2,v3,v4,v133,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1208,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v607,v5] (.node [v0,v1,v2,v3,v4,v77,v5] (.node [v0,v1,v2,v3,v4,v1209,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1210,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v50] (.node [v0,v1,v2,v3,v4,v198,v5] (.node [v0,v1,v2,v3,v4,v104,v5] (.node [v0,v1,v2,v3,v4,v1211,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1212,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v533,v5] (.node [v0,v1,v2,v3,v4,v50,v5] (.node [v0,v1,v2,v3,v4,v50,v83] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v16,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1213] (.node [v0,v1,v2,v3,v4,v125,v5] (.node [v0,v1,v2,v3,v4,v606,v5] (.node [v0,v1,v2,v3,v4,v1214,v5] (.node [v0,v1,v2,v3,v4,v1215,v5] (.node [v0,v1,v2,v3,v4,v83,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1216,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1217,v5] (.node [v0,v1,v2,v3,v4,v1218,v5] (.node [v0,v1,v2,v3,v4,v96,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v125] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v55,v5] (.node [v0,v1,v2,v3,v4,v55] (.node [v0,v1,v2,v3,v4,v125,v128] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v55,v81] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1219] (.node [v0,v1,v2,v3,v4,v5,v1220] (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1221] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1222] (.node [v0,v1,v2,v3,v4,v5,v130] (.node [v0,v1,v2,v3,v4,v5,v1223] (.node [v0,v1,v2,v3,v4,v5,v1224] (.node [v0,v1,v2,v3,v4,v5,v1225] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1226] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v53] (.node [v0,v1,v2,v3,v4,v5,v78] (.node [v0,v1,v2,v3,v4,v5,v119] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v59] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1227] (.node [v0,v1,v2,v3,v4,v5,v65] (.node [v0,v1,v2,v3,v4,v5,v1228] (.node [v0,v1,v2,v3,v4,v5,v1229] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1230] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v405] (.node [v0,v1,v2,v3,v4,v5,v102] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v404] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v41,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1231] (.node [v0,v1,v2,v3,v4,v5,v1232] (.node [v0,v1,v2,v3,v4,v5,v70] (.node [v0,v1,v2,v3,v4,v5,v114] (.node [v0,v1,v2,v3,v4,v5,v1233] (.node [v0,v1,v2,v3,v4,v5,v1234] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1235] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v385] (.node [v0,v1,v2,v3,v4,v5,v476] (.node [v0,v1,v2,v3,v4,v5,v1236] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1237] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v42] (.node [v0,v1,v2,v3,v4,v5,v1238] (.node [v0,v1,v2,v3,v4,v5,v94] (.node [v0,v1,v2,v3,v4,v5,v535] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1239] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1240] (.node [v0,v1,v2,v3,v4,v5,v317] (.node [v0,v1,v2,v3,v4,v5,v17] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v286] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1241] (.node [v0,v1,v2,v3,v4,v5,v1242] (.node [v0,v1,v2,v3,v4,v5,v128] (.node [v0,v1,v2,v3,v4,v5,v1243] (.node [v0,v1,v2,v3,v4,v5,v1244] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v81] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1245] (.node [v0,v1,v2,v3,v4,v5,v1246] (.node [v0,v1,v2,v3,v4,v5,v1247] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1248] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1249] (.node [v0,v1,v2,v3,v4,v5,v1250] (.node [v0,v1,v2,v3,v4,v5,v1251] (.node [v0,v1,v2,v3,v4,v5,v1252] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1253] .nil .nil)) (.node [v0,v1,v2,v3,v4,v130] (.node [v0,v1,v2,v3,v4,v5,v1254] .nil .nil) (.node [v0,v1,v2,v3,v4,v119] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v83,v5,v286] (.node [v0,v1,v2,v3,v4,v42] (.node [v0,v1,v2,v3,v4,v404,v385] (.node [v0,v1,v2,v3,v4,v65] (.node [v0,v1,v2,v3,v4,v59] (.node [v0,v1,v2,v3,v4,v53] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v102] .nil .nil)) (.node [v0,v1,v2,v3,v4,v70] (.node [v0,v1,v2,v3,v4,v114] (.node [v0,v1,v2,v3,v4,v404,v286] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v385,v317] .nil .nil))) (.node [v0,v1,v2,v3,v133,v198,v5] (.node [v0,v1,v2,v3,v36,v5] (.node [v0,v1,v2,v3,v69,v5] (.node [v0,v1,v2,v3,v4,v317,v286] .nil .nil) .nil) (.node [v0,v1,v2,v3,v129,v5] .nil .nil)) (.node [v0,v1,v2,v3,v198,v83,v5] (.node [v0,v1,v2,v3,v77,v5] (.node [v0,v1,v2,v3,v118,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v16,v5] .nil .nil)))) (.node [v0,v2,v3,v4,v198,v5,v128] (.node [v0,v1,v2,v4,v5,v317,v81] (.node [v0,v1,v2,v201,v4,v5,v81] (.node [v0,v1,v2,v120,v4,v5] (.node [v0,v1,v2,v79,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v4,v5,v17] .nil .nil)) (.node [v0,v1,v3,v4,v83,v5,v81] (.node [v0,v1,v3,v4,v41,v5] (.node [v0,v1,v216,v3,v4,v41,v5] .nil .nil) .nil) (.node [v0,v2,v3,v4,v104,v5] .nil .nil))) (.node [v153,v1,v2,v3,v4,v5,v404] (.node [v209,v1,v2,v3,v201,v4,v5] (.node [v190,v1,v2,v196,v3,v4,v5] (.node [v190,v209,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v176,v1,v2,v3,v4,v133,v5] .nil .nil)) (.node [v60,v1,v2,v3,v4,v5] (.node [v181,v1,v2,v3,v4,v5,v128] .nil .nil) (.node [v60,v1,v2,v3,v4,v5,v81] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v78] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1255] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v69,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v2,v274,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v400,v0,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v183,v0,v1,v2,v3,v4,v5] (.node [v173,v0,v1,v2,v3,v4,v5] (.node [v8,v0,v1,v2,v3,v4,v5] (.node [v136,v0,v1,v2,v3,v4,v5] (.node [v138,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v8,v0,v1,v2,v3,v4] .nil .nil)) (.node [v252,v0,v1,v2,v3,v4,v5] (.node [v248,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v175,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v208,v0,v1,v2,v3,v4,v5] (.node [v171,v0,v1,v2,v3,v4,v5] (.node [v177,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v253,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v172,v0,v1,v2,v3,v4,v5] (.node [v185,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v249,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v195,v0,v1,v2,v3,v4,v5] (.node [v178,v0,v1,v2,v3,v4,v5] (.node [v189,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v187,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v184,v0,v1,v2,v3,v4,v5] (.node [v182,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v188,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v180,v0,v1,v2,v3,v4,v5] (.node [v174,v0,v1,v2,v3,v4,v5] (.node [v186,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v137,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v199,v0,v1,v2,v3,v4,v5] (.node [v200,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v396,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v318,v3,v4,v5] (.node [v0,v384,v1,v2,v3,v4,v5] (.node [v0,v153,v1,v2,v3,v4,v5] (.node [v0,v209,v1,v2,v3,v4,v5] (.node [v0,v202,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v176,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v204,v1,v2,v3,v4,v5] (.node [v0,v181,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v197,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v28,v2,v3,v4,v5] (.node [v0,v1,v206,v2,v3,v4,v5] (.node [v0,v1,v68,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v28,v2,v3,v4] .nil .nil)) (.node [v0,v1,v2,v203,v3,v4,v5] (.node [v0,v1,v2,v196,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v216,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v404] (.node [v0,v1,v2,v3,v4,v133,v5] (.node [v0,v1,v2,v3,v205,v4,v5] (.node [v0,v1,v2,v3,v201,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v292,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v83,v5] (.node [v0,v1,v2,v3,v4,v198,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v96,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v286] (.node [v0,v1,v2,v3,v4,v5,v94] (.node [v0,v1,v2,v3,v4,v5,v385] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v317] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v81] (.node [v0,v1,v2,v3,v4,v5,v128] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v190,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [14, 9]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003514496) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123268

open PEqualNP.Outside.L_meta_123268 in
theorem PEqualNP.Outside.L_meta_123268 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 4003514496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003514496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4007717088 * 2 ^ 32 + 4003514496) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

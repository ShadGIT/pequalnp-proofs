import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123274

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

def v0 : W := 0x63ccfe3b1f1e3f2348b6311b1a36
def v1 : W := 0xbc733fc5e3e3c738622f81c3c385
def v2 : W := 0xc07fc7fe03fff8c015456e02b768
def v3 : W := 0xff83f807fc03ffd683d806b400db
def v4 : W := 0xfffc0007fffc00edfc00076d6c00
def v5 : W := 0xfffffff8000000fffffad8000000
def v6 : W := 0xffffc7fffffff8edfd456f6fff68
def v7 : W := 0xffffffffffffffd697d84eb424db
def v8 : W := 0xffffc7fffffff8edfd404f6d6c48
def v9 : W := 0xffffffffffffffd697dd6eb6b7fb
def v10 : W := 0xfffc07fffffc00edfc004f6d6c00
def v11 : W := 0x3f83c7f9fc03f82de945696fdb68
def v12 : W := 0x7ff80003ffff3b7fd801d96cdb
def v13 : W := 0x3fffffffc001203fadf6d6c00
def v14 : W := 0x3f8000003ff1203dd209293fb
def v15 : W := 0x3f8000003ff1203d8009000db
def v16 : W := 0x7c07f803fc00297c22d9496c00
def v17 : W := 0x7c07fffc03ff297c22deb400db
def v18 : W := 0x3f80380603fff83feabfb602b768
def v19 : W := 0x3f800007fffc002de800076d6c00
def v20 : W := 0xfffffffffc03ffd697d84eb400db
def v21 : W := 0x3f803807fc03ff16829806b400db
def v22 : W := 0xffffc7fffffc00edfd404f6d6c00
def v23 : W := 0x7c0cf83be01c3ff8776aefc174ed
def v24 : W := 0x438f3fc21c1fc7d59e2f86aeaf85
def v25 : W := 0x438cc03de3e3c7c79dd559c3c385
def v26 : W := 0x3ffc3ff9fffc0716969d68b6b7b3
def v27 : W := 0x43f0c7c21fe038eee1f78777c35e
def v28 : W := 0xc07fc7fe03fc00c015404e002400
def v29 : W := 0xc07fc7fe0003f8c015404e000048
def v30 : W := 0xc07fc7fe03fff8c015404e002448
def v31 : W := 0xffffc7fffffff8c495456e26b768
def v32 : W := 0xfffffffffffc00fffffadf6d6c00
def v33 : W := 0xff83fffffc03ffd683d84eb400db
def v34 : W := 0xffffc7fffffc00edfd62df6d6c00
def v35 : W := 0xfffc07fffffc00edfc22df6d6c00
def v36 : W := 0x9c3301c31f1e3fdcb74ce91b1a36
def v37 : W := 0xfffff807ffffffd697d806b424db
def v38 : W := 0xfffff807ffffffffffd807fd6cdb
def v39 : W := 0xffffc007fffff8edfd40076d6c48
def v40 : W := 0x9c30fe3ce0e23fceb4b636767636
def v41 : W := 0xa3b339c51ce1c7e35df35f19ad5e
def v42 : W := 0x9c4f063ce31dc0f5cb6e37af1aed
def v43 : W := 0xdfbfc1fefcfdf81b2a99b0d8d9b3
def v44 : W := 0x7c000003fc00297c0001496c00
def v45 : W := 0x7fc03ff00000006b400db
def v46 : W := 0x7c07f8000000297c22d8000000
def v47 : W := 0x603fff80000052602b768
def v48 : W := 0x3f8038000000003feaba90000000
def v49 : W := 0x31f1e3f000004211b1a36
def v50 : W := 0x9c3301c0000000dcb748c8000000
def v51 : W := 0x3fc000000052002b720
def v52 : W := 0x3f800000520029368
def v53 : W := 0x5e3e3c700000501c3c385
def v54 : W := 0x438cc038000000c79dd058000000
def v55 : W := 0x71fffff000005271bbf7e
def v56 : W := 0xc07fc7f8000000c0154048000000
def v57 : W := 0x7e3ffff00000527c3f7ed
def v58 : W := 0x7f8000000000022d8000000
def v59 : W := 0x7ffffff00000521dbdbb7
def v60 : W := 0x7fffff8000005276fff68
def v61 : W := 0x7fffc00000000076d6c00
def v62 : W := 0x3fff80000001203fad8000000
def v63 : W := 0x7ffffff00000526b6b7fb
def v64 : W := 0x3c7f800000000014048000000
def v65 : W := 0x33fc00003c710022f80828385
def v66 : W := 0x438c00021c1c00c59c00062c2c00
def v67 : W := 0xfe3800023f0200b630121236
def v68 : W := 0x9c300004e0e000ccb40006646400
def v69 : W := 0x3c7f80003f800014568029368
def v70 : W := 0x3f800001fc00002de800016d4800
def v71 : W := 0xff800007fffc00c48000076d6c00
def v72 : W := 0x3fff80003ff1203dd689293fb
def v73 : W := 0x3fff80003ff1202bfb09293b7
def v74 : W := 0x7007c003e0002860278143c304
def v75 : W := 0x4380c0021c0038c681d00634005a
def v76 : W := 0x4c0638031c00214826310b1a24
def v77 : W := 0x9c030004e001c0d4834806a400c9
def v78 : W := 0x3fff80003ff1203fad89000db
def v79 : W := 0x7c07f800000000140048000000
def v80 : W := 0x7c07f803fc00296827b14bdb24
def v81 : W := 0xfffffffffc03fffffffadeb400db
def v82 : W := 0x7c07f803fc000014056802b720
def v83 : W := 0x3f803801fc000716829800b40093
def v84 : W := 0x7fc7f803fff80015456802b768
def v85 : W := 0x7ffff80000003b7ffad8000000
def v86 : W := 0x43fcc7f8000000effdf2d8000000
def v87 : W := 0x3f83f801fc03ff1683d800b400db
def v88 : W := 0x3c003801e0000738622a81c14085
def v89 : W := 0x400cc03a001c38c015406e003468
def v90 : W := 0x238038011c00072348b211190816
def v91 : W := 0x803301c400e1c0c015414e00a548
def v92 : W := 0x3f803801fc00073b6aba91d94897
def v93 : W := 0x438cc03a1c1c3803089030181832
def v94 : W := 0x9c3301c4e0e1c018220980c0c181
def v95 : W := 0x3ffc3ff80000003ffebad8000000
def v96 : W := 0x3ffc0001fffc002dfc00016d6c00
def v97 : W := 0x3f83fff80000003febfad8000000
def v98 : W := 0x404cc63a031e3800000420021220
def v99 : W := 0xe3ffffff1fffffe35df77f1bbf7e
def v100 : W := 0x438cfe3a1c1e3f0308b6301a1a36
def v101 : W := 0x438cc03a1c1c38c695d06e34347a
def v102 : W := 0x438ffff8000000d79ffad8000000
def v103 : W := 0x9c333fc4e0e3c718222f80c2c385
def v104 : W := 0x63ccfe380000002348b210000000
def v105 : W := 0xfffffffb1f1e3ffffffef91b1a36
def v106 : W := 0x638cf83b1c1e3f03089030181832
def v107 : W := 0x638cf83b1c1c3f2348b231191836
def v108 : W := 0x6380f8031c023f02009000100012
def v109 : W := 0xffcffe3fff1ffff7cbfe37bf1aff
def v110 : W := 0x63cc00031f1c0021480001090800
def v111 : W := 0xfffcfe3ffffe3feffcb6377f7e36
def v112 : W := 0x63fcfff80000002b7cb2d8000000
def v113 : W := 0x63cffff8000000334bfad8000000
def v114 : W := 0x63ccfe3b1f1e3f02009420121232
def v115 : W := 0x807307c403e3c000000500028300
def v116 : W := 0xfc7fffffe3fffff8776fefc3f7ed
def v117 : W := 0xbc3339c5e0e3c718220980c0c181
def v118 : W := 0xbc033805e003c710020800800081
def v119 : W := 0xfff3ffc7ffe3fffee3ff87f7c3df
def v120 : W := 0x9c7f07f8000000fdff6ad8000000
def v121 : W := 0x9c33fff8000000deb7fad8000000
def v122 : W := 0xbc3339c5e0e1c738622b81c1c185
def v123 : W := 0xbc733fc000000038622a80000000
def v124 : W := 0xfffffffde3e3c7ffffffd9c3c385
def v125 : W := 0xbc700005e3e00028600001414000
def v126 : W := 0xffff3fc7ffffc7fdfe2f87efef85
def v127 : W := 0xbc733fc5e3e3c710020d00828381
def v128 : W := 0x20403e0103020720402601030204
def v129 : W := 0xffffffffffffff3b6abfb1dbdbb7
def v130 : W := 0xff800007fc0000c4800006240000
def v131 : W := 0xc07fc7f8000000e97d62d8000000
def v132 : W := 0xc07c000603fff8c014052602b768
def v133 : W := 0xc003c00603fff8c001452602b768
def v134 : W := 0xc003c0060003f8c0014006000048
def v135 : W := 0xbc7f3ff8000000397e2ad8000000
def v136 : W := 0xc07c000603fc00c0140006002400
def v137 : W := 0xfffffffe03fff8fffffffe02b768
def v138 : W := 0xc3ffc7f8000000c79dd058000000
def v139 : W := 0xc07fc7fe03fff800000520029320
def v140 : W := 0xc07ffff8000000d217fad8000000
def v141 : W := 0xfc7ffff8000000f8776ac8000000
def v142 : W := 0xe3fffff8000000e35df258000000
def v143 : W := 0xdc7fc7f8000000dcb748c8000000
def v144 : W := 0xfffc0007fffff8edfc05276fff68
def v145 : W := 0xff83fff8000000d683fad8000000
def v146 : W := 0xff83f807fc03ff12029800900093
def v147 : W := 0xff83f800000000d683d800000000
def v148 : W := 0xff83f807ffffffd683dd26b6b7fb
def v149 : W := 0xfffc0007fffc0029680001494800
def v150 : W := 0xfffc0000000000edfc0000000000
def v151 : W := 0xff83fffffc03ffd683fadeb400db
def v152 : W := 0xfffc0007fffc00c4940006242400
def v153 : W := 0xfffffff80000003b6aba90000000
def v154 : W := 0xffffc7f8000000edfd4048000000
def v155 : W := 0xfffc07f8000000edfc22d8000000
def v156 : W := 0xfffffff8000000d697d848000000
def v157 : W := 0xfffffff80003fffffffad89000db
def v158 : W := 0xfffffffffffffffffffadffd6cdb
def v159 : W := 0xfffffffce0e000fffffade646400
def v160 : W := 0xfffffffa1c0038fffffade34005a
def v161 : W := 0xfffffff9fc0000fffffad96d4800
def v162 : W := 0xfffffff9e00007fffffad9c14085
def v163 : W := 0xfffffff91c0007fffffad9190816
def v164 : W := 0xfffffff9fc0007fffffad8b40093
def v165 : W := 0xfffffffb1f1c00fffffad9090800
def v166 : W := 0xfffffffb1c023ffffffad8100012
def v167 : W := 0xfffffffa1c1c00fffffade2c2c00
def v168 : W := 0xfffffffce001c0fffffadea400c9
def v169 : W := 0xfffffffffc0000fffffade240000
def v170 : W := 0xfffffffe0003f8fffffade000048
def v171 : W := 0xfffffffde3e000fffffad9414000
def v172 : W := 0xfffffffde003c7fffffad8800081
def v173 : W := 0xfffffffe03fc00fffffade002400
def v174 : W := 0x63fcfffb1ffe3f2b68b7b15bdb36
def v175 : W := 0xfc7fffffe3ffff38622fa1c3d3a5
def v176 : W := 0xbc7f3ffde3ffc7396a2fb1cbdba5
def v177 : W := 0xffff3fc7ffffc7396a2f81cbcb85
def v178 : W := 0xe3ffffff1fffff2348b7311b9b36
def v179 : W := 0x9c3301c4e0e1c0d497494ea4a5c9
def v180 : W := 0xfffcfe3ffffe3f2b68b6315b5a36
def v181 : W := 0xfffffff803fc00fffffad9496c00
def v182 : W := 0xbc73fff80000003a63fad8000000

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (4007717088 * 2 ^ 32 + 4007716864) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v0,v1,v6,v7] (.node [v0,v1,v8,v9] .nil .nil) .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4 : BinaryTree (List W) := (.node [v0,v1,v2,v3,v10] (.node [v11,v0,v1,v3,v5] (.node [v12,v0,v1,v2,v5] (.node [v13,v0,v1,v2,v3] (.node [v14,v0,v1,v2,v3] (.node [v15,v16,v0,v1,v2] .nil .nil) .nil) (.node [v17,v0,v1,v2,v4] .nil .nil)) (.node [v18,v0,v1,v3,v4] (.node [v19,v0,v1,v2,v20] .nil .nil) (.node [v21,v0,v1,v2,v22] .nil .nil))) (.node [v0,v23,v3,v4,v5] (.node [v24,v0,v2,v3,v5] (.node [v25,v0,v2,v3,v4] (.node [v26,v0,v1,v4,v5] .nil .nil) .nil) (.node [v27,v0,v2,v4,v5] .nil .nil)) (.node [v0,v1,v28,v3,v6] (.node [v0,v1,v29,v4,v9] .nil .nil) (.node [v0,v1,v30,v3,v4] .nil .nil)))) (.node [v0,v1,v3,v31,v32] (.node [v0,v1,v2,v33,v4] (.node [v0,v1,v2,v3,v34] (.node [v0,v1,v2,v3,v22] (.node [v0,v1,v2,v3,v35] .nil .nil) .nil) (.node [v0,v1,v2,v3,v8] .nil .nil)) (.node [v0,v1,v2,v4,v7] (.node [v0,v1,v2,v4,v20] .nil .nil) (.node [v0,v1,v2,v22,v20] .nil .nil))) (.node [v36,v1,v2,v3,v4] (.node [v0,v1,v6,v37,v5] (.node [v0,v1,v31,v38,v5] (.node [v0,v1,v39,v5,v9] .nil .nil) .nil) (.node [v40,v1,v2,v3,v5] .nil .nil)) (.node [v41,v1,v3,v4,v5] (.node [v42,v1,v2,v4,v5] .nil .nil) (.node [v2,v43,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5ll : BinaryTree (List W) := (.node [v15,v44,v0,v1,v2,v5] (.node [v45,v46,v0,v1,v2,v4] (.node [v47,v48,v0,v1,v3,v4] (.node [v49,v50,v1,v2,v3,v4] (.node [v51,v0,v1,v2,v3,v4] (.node [v52,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v53,v54,v0,v2,v3,v4] .nil .nil)) (.node [v55,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v56,v3,v4] .nil .nil) .nil) (.node [v57,v0,v1,v2,v3,v4] .nil .nil))) (.node [v58,v0,v1,v2,v3,v4] (.node [v59,v0,v1,v2,v3,v4] (.node [v60,v0,v1,v2,v3,v4] (.node [v61,v62,v0,v1,v2,v3] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v4] .nil .nil)) (.node [v64,v0,v1,v2,v3,v4] (.node [v65,v66,v0,v2,v3,v5] (.node [v67,v68,v1,v2,v3,v5] .nil .nil) .nil) (.node [v69,v70,v0,v1,v3,v5] .nil .nil)))) (.node [v46,v0,v1,v2,v71,v3] (.node [v72,v0,v1,v2,v3,v5] (.node [v62,v0,v1,v2,v3,v32] (.node [v62,v0,v1,v2,v3,v4] (.node [v15,v0,v1,v2,v3,v32] .nil .nil) .nil) (.node [v73,v0,v1,v2,v3,v5] .nil .nil)) (.node [v74,v75,v0,v2,v4,v5] (.node [v76,v77,v1,v2,v4,v5] (.node [v78,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v79,v0,v1,v2,v3,v4] .nil .nil))) (.node [v80,v0,v1,v2,v4,v5] (.node [v46,v0,v1,v2,v4,v81] (.node [v46,v0,v1,v2,v3,v35] (.node [v46,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v82,v83,v0,v1,v4,v5] .nil .nil)) (.node [v84,v0,v1,v3,v4,v5] (.node [v16,v0,v1,v2,v3,v4] .nil .nil) (.node [v85,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by decide +kernel
def tree_5lr : BinaryTree (List W) := (.node [v86,v0,v1,v2,v3,v4] (.node [v87,v0,v1,v2,v4,v5] (.node [v19,v0,v1,v2,v3,v5] (.node [v70,v0,v1,v2,v3,v32] (.node [v88,v89,v0,v3,v4,v5] (.node [v90,v91,v1,v3,v4,v5] .nil .nil) .nil) (.node [v19,v0,v1,v56,v2,v3] .nil .nil)) (.node [v21,v0,v1,v56,v2,v4] (.node [v92,v0,v1,v3,v4,v5] (.node [v83,v0,v1,v2,v4,v81] .nil .nil) .nil) (.node [v21,v0,v1,v2,v4,v5] .nil .nil))) (.node [v93,v94,v2,v3,v4,v5] (.node [v95,v0,v1,v2,v3,v4] (.node [v96,v0,v1,v2,v3,v5] (.node [v97,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v98,v1,v99,v3,v4,v5] .nil .nil)) (.node [v100,v1,v2,v3,v4,v5] (.node [v101,v0,v2,v3,v4,v5] .nil .nil) (.node [v102,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v103,v2,v3,v4,v5] (.node [v104,v1,v2,v3,v4,v105] (.node [v106,v1,v2,v3,v4,v5] (.node [v107,v1,v2,v3,v4,v5] (.node [v108,v1,v2,v109,v4,v5] .nil .nil) .nil) (.node [v110,v1,v2,v3,v111,v5] .nil .nil)) (.node [v0,v112,v1,v2,v3,v4] (.node [v0,v113,v1,v2,v3,v4] (.node [v114,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v115,v116,v3,v4,v5] .nil .nil))) (.node [v0,v117,v2,v3,v4,v5] (.node [v0,v118,v2,v119,v4,v5] (.node [v0,v120,v1,v2,v3,v4] (.node [v0,v121,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v122,v2,v3,v4,v5] .nil .nil)) (.node [v0,v123,v2,v3,v4,v124] (.node [v0,v125,v2,v3,v126,v5] .nil .nil) (.node [v0,v127,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by decide +kernel
def tree_5l : BinaryTree (List W) := .node [v128,v2,v3,v4,v5,v129] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := (.node [v0,v1,v2,v130,v38,v5] (.node [v0,v1,v131,v2,v3,v4] (.node [v0,v1,v132,v2,v3,v4] (.node [v0,v1,v133,v2,v3,v4] (.node [v0,v1,v134,v4,v5,v9] (.node [v0,v1,v135,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v136,v3,v6,v5] .nil .nil)) (.node [v0,v1,v56,v2,v4,v20] (.node [v0,v1,v56,v2,v3,v22] (.node [v0,v1,v56,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v56,v3,v4,v137] .nil .nil))) (.node [v0,v1,v2,v138,v3,v4] (.node [v0,v1,v139,v3,v4,v5] (.node [v0,v1,v28,v2,v3,v4] (.node [v0,v1,v29,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v140,v3,v4] .nil .nil)) (.node [v0,v1,v2,v141,v3,v4] (.node [v0,v1,v2,v142,v3,v4] (.node [v0,v1,v2,v143,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v130,v3,v32] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v144] (.node [v0,v1,v2,v3,v145,v4] (.node [v0,v1,v2,v146,v4,v5] (.node [v0,v1,v2,v147,v4,v81] (.node [v0,v1,v2,v71,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v148,v4] .nil .nil)) (.node [v0,v1,v2,v3,v149,v5] (.node [v0,v1,v2,v3,v150,v32] (.node [v0,v1,v2,v3,v151,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v152,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v153] (.node [v0,v1,v2,v3,v4,v154] (.node [v0,v1,v2,v3,v4,v35] (.node [v0,v1,v2,v3,v4,v155] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v22] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v156] .nil .nil) (.node [v0,v1,v2,v3,v4,v157] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by decide +kernel
def tree_5rr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v158] (.node [v0,v1,v2,v3,v4,v159] (.node [v0,v1,v2,v3,v4,v160] (.node [v0,v1,v2,v3,v4,v161] (.node [v0,v1,v2,v3,v4,v162] (.node [v0,v1,v2,v3,v4,v163] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v164] .nil .nil)) (.node [v0,v1,v2,v3,v4,v165] (.node [v0,v1,v2,v3,v4,v166] (.node [v0,v1,v2,v3,v4,v167] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v168] .nil .nil))) (.node [v0,v1,v2,v3,v4,v169] (.node [v0,v1,v2,v3,v4,v170] (.node [v0,v1,v2,v3,v4,v171] (.node [v0,v1,v2,v3,v4,v172] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v173] .nil .nil)) (.node [v0,v1,v2,v3,v4,v81] (.node [v0,v1,v2,v3,v4,v20] .nil .nil) (.node [v0,v1,v2,v3,v4,v32] .nil .nil)))) (.node [v0,v1,v2,v4,v81,v9] (.node [v0,v1,v2,v3,v22,v5] (.node [v0,v1,v2,v3,v39,v5] (.node [v0,v1,v2,v3,v35,v5] (.node [v0,v1,v2,v3,v35] .nil .nil) .nil) (.node [v0,v1,v2,v3,v22] .nil .nil)) (.node [v0,v1,v2,v4,v5,v20] (.node [v0,v1,v2,v4,v37,v5] (.node [v0,v1,v2,v3,v6,v32] .nil .nil) .nil) (.node [v0,v1,v2,v4,v20] .nil .nil))) (.node [v174,v1,v2,v3,v4,v5] (.node [v0,v2,v175,v3,v4,v5] (.node [v0,v176,v2,v3,v4,v5] (.node [v0,v1,v3,v4,v31,v5] .nil .nil) .nil) (.node [v0,v2,v3,v4,v177,v5] .nil .nil)) (.node [v1,v2,v178,v3,v4,v5] (.node [v179,v1,v2,v3,v4,v5] .nil .nil) (.node [v1,v2,v3,v4,v180,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v181] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v0,v1,v182,v2,v3,v4] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6l : BinaryTree (List W) := (.node [v46,v0,v1,v2,v3,v4,v5] (.node [v69,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v3,v4] (.node [v53,v0,v1,v2,v3,v4,v5] (.node [v49,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v67,v0,v1,v2,v3,v4,v5] (.node [v61,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v65,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v76,v0,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v2,v3,v4] (.node [v15,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v62,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v44,v0,v1,v2,v3,v4,v5] (.node [v74,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v46,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v98,v0,v1,v2,v3,v4,v5] (.node [v70,v0,v1,v2,v3,v4,v5] (.node [v90,v0,v1,v2,v3,v4,v5] (.node [v128,v0,v1,v2,v3,v4,v5] (.node [v82,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v88,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v83,v0,v1,v2,v3,v4,v5] (.node [v48,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v89,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v93,v0,v1,v2,v3,v4,v5] (.node [v66,v0,v1,v2,v3,v4,v5] (.node [v75,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v54,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v110,v0,v1,v2,v3,v4,v5] (.node [v108,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v104,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by decide +kernel
def tree_6r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v109,v4,v5] (.node [v0,v1,v134,v2,v3,v4,v5] (.node [v0,v94,v1,v2,v3,v4,v5] (.node [v0,v68,v1,v2,v3,v4,v5] (.node [v0,v77,v1,v2,v3,v4,v5] (.node [v0,v115,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v50,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v125,v1,v2,v3,v4,v5] (.node [v0,v118,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v123,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v99,v3,v4,v5] (.node [v0,v1,v56,v2,v3,v4] (.node [v0,v1,v136,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v56,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v130,v3,v4,v5] (.node [v0,v1,v2,v116,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v147,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v124] (.node [v0,v1,v2,v3,v4,v126,v5] (.node [v0,v1,v2,v3,v150,v4,v5] (.node [v0,v1,v2,v3,v119,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v111,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v38,v5] (.node [v0,v1,v2,v3,v4,v6,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v105] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v129] (.node [v0,v1,v2,v3,v4,v5,v81] (.node [v0,v1,v2,v3,v4,v5,v137] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v32] .nil .nil)) (.node [v0,v1,v2,v3,v4,v81] (.node [v0,v1,v2,v3,v4,v5,v9] .nil .nil) (.node [v0,v1,v2,v3,v4,v32] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by decide +kernel
def tree_6 : BinaryTree (List W) := .node [v0,v91,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7 : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5] .nil .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7 : everyKey (rowOK 6 tree_6) tree_7 = true := by decide +kernel
theorem closed_7 : Closed 7 tree_7 := closed_next 6 (by decide) tree_7 tree_6 closed_6 ok_tree_7
theorem lower6 : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z 7 ins6.toFinset := @no_build 7 tree_7 ins6 nd6 (by decide) closed_7 (by decide +kernel)
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [10, 13]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 9 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4007716864) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 14, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123274

open PEqualNP.Outside.L_meta_123274 in
theorem PEqualNP.Outside.L_meta_123274 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 4007716864) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4007716864) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4007717088 * 2 ^ 32 + 4007716864) 9 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

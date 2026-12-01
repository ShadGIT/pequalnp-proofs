import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123278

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

def v0 : W := 0x63c71ff81f1fff234616d81716b6
def v1 : W := 0xbc78e71fe7f8c73870c716c6d8c5
def v2 : W := 0xc07ff81ff81fffc02db80de80d6b
def v3 : W := 0xff80ffe0ffe0f8d680eda0bda0d8
def v4 : W := 0xffff0000ffff00effb00007b7b00
def v5 : W := 0xffffffff000000fddf7b7b000000
def v6 : W := 0x3f80f81f07e0ff2fd6b80d93766b
def v7 : W := 0x43871800180738c78f380939272a
def v8 : W := 0x7f0018001f07297f1258425f26
def v9 : W := 0x9c381ff8e0e0ffccbd16d86c6db6
def v10 : W := 0xff1f0000ff1004ff1f8484ef
def v11 : W := 0x7c071f001fe738f85d7f1b2ed5ae
def v12 : W := 0xfff8ff02208484fff8dd
def v13 : W := 0x43f818ff18183feef02ab67b781d
def v14 : W := 0xff1fff02208484ff1fff
def v15 : W := 0xa3b8e7e7e70000e36baed5ff1bdd
def v16 : W := 0xe7000002208484ff1bdd
def v17 : W := 0xffffff02208484fdadfb
def v18 : W := 0x3fff07ff07ff0716ad55ad55adb3
def v19 : W := 0xffffff02208484d7def7
def v20 : W := 0xdfbff8e7f8e7381b36d1ced1ce73
def v21 : W := 0xffff0000ff1004fdad8484fb
def v22 : W := 0xffff0000ff1004d7de8484f7
def v23 : W := 0xfff80000ff1004fff88484fe
def v24 : W := 0x9c47e018e0ff07f5c6fb78aab66e
def v25 : W := 0xffffffff0012247b7b7b7b00
def v26 : W := 0x3f8007e00700003fd247f2171294
def v27 : W := 0x9c38e0071f1fffde996da31716b6
def v28 : W := 0x7fffe0001ff8397beda0c6dbd8
def v29 : W := 0x7f001fffe0f82b5f96dbbda0d8
def v30 : W := 0x7f001f001f072976125e425e27
def v31 : W := 0x204007180718c720400610061084
def v32 : W := 0xc07ff81ff81fff0024900cc00c63
def v33 : W := 0xff80ffe0ffe0f81200c5809580d0
def v34 : W := 0x3f8007e0f81fff3df2c376e80d6b
def v35 : W := 0x63c71ff8181fff21461258000422
def v36 : W := 0x3f8007e007e0003b5247d217d294
def v37 : W := 0x9c38e007e00000dcb9e927e80949
def v38 : W := 0x40471818181fff00041008000422
def v39 : W := 0xa3b8e7e7000000e14b2a51000000
def v40 : W := 0xbc78e71fe7f8c71020c504c488c1
def v41 : W := 0x438718e0180738c68d38a939253a
def v42 : W := 0xbc78e01fe7f8c728708004c25841
def v43 : W := 0x63c71ff81f1fff020414881504b2
def v44 : W := 0xffffffff000000d48d7929000000
def v45 : W := 0xffff0000ffff00c6a90000792900
def v46 : W := 0x9c38e007e0e000d4a9e925e8a949
def v47 : W := 0x438718e0e7f8c7c5afbc6dc6d8c5
def v48 : W := 0xe3ffffff000000e14f3a59000000
def v49 : W := 0xe3ffffff000000c00d3809000000
def v50 : W := 0xe3ffffff00000021461258000000
def v51 : W := 0xe3ffffff181fffe14f3a59000422
def v52 : W := 0xbc7f0000e7ff00297b0000425b00
def v53 : W := 0xbc070000e7e700010b0000000300
def v54 : W := 0x4387e71f1807c7d78bc716bda3c5
def v55 : W := 0xff870000ffe700c78b0000392300
def v56 : W := 0xff800018ffe007c6841258392426
def v57 : W := 0xc07ff81f000000c00d3809000000
def v58 : W := 0x5c471818181fff1c94512a000422
def v59 : W := 0xffff18e0ffff38effb28a07b7b18
def v60 : W := 0xffff001fffff07effb02167b7b05
def v61 : W := 0xffff18ffffff3feffb2ab67b7b1d
def v62 : W := 0x63c71ff8001f0721461258021626
def v63 : W := 0xc07ff81f181fffc00d3809000422
def v64 : W := 0x63c71ff800000021461258000000
def v65 : W := 0xc07ff81f181fff00041008000422
def v66 : W := 0x63c71ff8181fff00041008000422
def v67 : W := 0xfc7f0000ffff00e87900006a5900
def v68 : W := 0xc000f800f800f8c000a800a80048
def v69 : W := 0xc07ff81f180738c00d380928052a
def v70 : W := 0xbff8e7ff0000003dd24372000000
def v71 : W := 0xbc781800e7f83828743809425c2a
def v72 : W := 0xffffffff180738fddf7b7b28052a
def v73 : W := 0xc07ff81f070000c20d3c89171294
def v74 : W := 0xff801fe0ffe0f8c68004803d2090
def v75 : W := 0x63c71ff8e000002166925ce80949
def v76 : W := 0xffc70000ffff00e7c200003b3200
def v77 : W := 0xffb8ffe7000000dc996923000000
def v78 : W := 0xffffffff001f07fddf7b7b021626
def v79 : W := 0xbfb8e7e7000000fddb6b73000000
def v80 : W := 0xffffffff181ffffddf7b7b000422
def v81 : W := 0xffffffff0000003956535a000000
def v82 : W := 0xffff0000ffff002b720000535a00
def v83 : W := 0xfff8ffff000000fcd06b32000000
def v84 : W := 0xe7f8c700208404c6d8c5
def v85 : W := 0xbc78e71ffff8ff3a70c796fff8dd
def v86 : W := 0x1f1fff020004801716b6
def v87 : W := 0x63c71ff8ff1fff236696dcff1fff
def v88 : W := 0x7000002000480171294
def v89 : W := 0x9c38e007000000dc996923000000
def v90 : W := 0x63c71ff8ffffff236696dcd7def7
def v91 : W := 0x438718e0180738c58f386928052a
def v92 : W := 0x438718e0000000c58f3869000000
def v93 : W := 0xe0000000208004e80949
def v94 : W := 0xf81fff00208004e80d6b
def v95 : W := 0xe7f8c702208484d7f8d5
def v96 : W := 0xe7f8c702208484d7dad5
def v97 : W := 0xbc78e71fffffff3a70c796d7def7
def v98 : W := 0x3f8007e00000003dd24372000000
def v99 : W := 0xff1fff02208484d71ef7
def v100 : W := 0xc07ff81fffffffc22dbc8dfdadfb
def v101 : W := 0xc07ff81fff1fffc22dbc8dff1fff
def v102 : W := 0xe3ffffffff1fffe36fbeddff1fff
def v103 : W := 0xff1fff02208484fd0dfb
def v104 : W := 0xffe0f802008480bda0d8
def v105 : W := 0xff80ffe0ffffffd6a0eda4fdadfb
def v106 : W := 0x7f001f001f07295f125b021626
def v107 : W := 0x7f001f000000295f125b000000
def v108 : W := 0xff80ffe0fff8ffd6a0eda4fff8dd
def v109 : W := 0xfff8ff02208484d7d8d5
def v110 : W := 0xffe0f802208484fde8d9
def v111 : W := 0xffe0f802208484fda9d9
def v112 : W := 0xbc00e700e7e0c01000c5008480c0
def v113 : W := 0xfff8fffffff8fffef0efb6fff8dd
def v114 : W := 0xfff8ff02208484fda8d9
def v115 : W := 0xffff00022000007b7b00
def v116 : W := 0xffff00000010047b7b000000
def v117 : W := 0xffffffffffffff3b76d7ded7def7
def v118 : W := 0xe71f0000c71000c7168480c5
def v119 : W := 0xffffff02208484fffeff
def v120 : W := 0xffffffffffffffd6adfdadfdadfb
def v121 : W := 0xffffff02208484ffdfff
def v122 : W := 0xffffff02208484ffbfff
def v123 : W := 0xffffff02208484ff7fff
def v124 : W := 0xffffff02208484fffdff
def v125 : W := 0xffffff02208484fffbdd
def v126 : W := 0x1ff80000ff000416d80404b6
def v127 : W := 0x63c7fff81f1fff3346fff89796fe
def v128 : W := 0x1800000700041258000426
def v129 : W := 0xff800000ffe000c6800000392000
def v130 : W := 0xffffff02208484fffffb
def v131 : W := 0xffffff02208484fffff7
def v132 : W := 0x18000000380004380900042a
def v133 : W := 0xbc780000e7f80028700000425800
def v134 : W := 0x9c380000e0e000ccb90000686900
def v135 : W := 0x63c7ffff1f1fff3346d7de9796f7
def v136 : W := 0x438718e0180738c78b28a0392318
def v137 : W := 0x43870000180700c78b0000392300
def v138 : W := 0x8078e01fe018c700208004c00841
def v139 : W := 0xfc7fff1ffffffff87dff1feeddef
def v140 : W := 0xf81f0000ff0004b80d80046b
def v141 : W := 0xe71f0000c71004d71f8484e7
def v142 : W := 0xbc78ffffe7f8ff3874d7dec6dcf7
def v143 : W := 0xbc78ff1fe7f8ff3874ff1fc6dcef
def v144 : W := 0x3f80000007e0002fd20000137200
def v145 : W := 0xe71f0000c71004d75e8484e7
def v146 : W := 0xc07ffffff81fffd02dfdadec8dfb
def v147 : W := 0xc07fff1ff81fffd02dff1fec8def
def v148 : W := 0xff1f0000ff1004fd0d8484eb
def v149 : W := 0xff1f0000ff1004d71e8484e7
def v150 : W := 0xffe00000f81000eda08480d8
def v151 : W := 0xff80ffffffe0ffd684fdadbda4fb
def v152 : W := 0x7f001f001f07297b0216425b05
def v153 : W := 0x7f0000001f00297b0000425b00
def v154 : W := 0xff80fff8ffe0ffd684fff8bda4fe
def v155 : W := 0xfff80000ff1004d7d88484f6
def v156 : W := 0xffe00000f81004fde88484fa
def v157 : W := 0xffe00000f81004fda98484fa
def v158 : W := 0xfff80000ff1004fda88484fa
def v159 : W := 0xffff0000ff1004ffff8484fb
def v160 : W := 0xffff0000ff1004ffbf8484ff
def v161 : W := 0xffff0000ff1004ff7f8484ef
def v162 : W := 0xffff0000ff1004fffd8484ff
def v163 : W := 0xffff0000ff1004fffb8484fe
def v164 : W := 0xffff0000ff1004ffdf8484ff
def v165 : W := 0xffff0000ff1004ffff8484f7
def v166 : W := 0xffff0000ff1004fffe8484ff
def v167 : W := 0x470018001f0721461258021626
def v168 : W := 0x9c00e000e0e000d480e920a8a048
def v169 : W := 0xffff0000000000eddb0000000000
def v170 : W := 0xffffffffffff00ffff7b7b7b7b00
def v171 : W := 0x63ff1fff1f1fff2b7616de575eb7
def v172 : W := 0x63ff1ff81f1fff2b7f16d8575fb6
def v173 : W := 0x78001f00180728700216425805
def v174 : W := 0x438018e0180038c68028a0392018
def v175 : W := 0x4700181f1fff234616d81716b6
def v176 : W := 0xbc7fe71fe7ffc73976d75ec6dee7
def v177 : W := 0x78e71f0018c73870c716c6d8c5
def v178 : W := 0x7f0018001f0729761258425e26
def v179 : W := 0xffff0018ffff07efff12587b7f26
def v180 : W := 0x4380ffe01800f8d680eda0bda0d8
def v181 : W := 0x63c700001f1f0023420000131200
def v182 : W := 0xffff1ff8ffffffefff16d87f7fb6
def v183 : W := 0x7f001f001f07002d100d400d23
def v184 : W := 0x3f8007e007e000168045a015a090
def v185 : W := 0x7f001f001f07297f125f425d27
def v186 : W := 0x7f001f001f07297f125b425f26
def v187 : W := 0x7f001f001f07297f125e425f27
def v188 : W := 0x7f001f001f07297f125d425f27
def v189 : W := 0x7f001f001f07297f125f425f27
def v190 : W := 0x7f001f001f07297f125f425f23
def v191 : W := 0x7f001f001f07297f125f425e27
def v192 : W := 0xff80ffe0000000d4806920000000
def v193 : W := 0x7fe71f001fc7397bc716c6dbc5
def v194 : W := 0xffffffffffe0f8ffdffffbbda0d8
def v195 : W := 0x7ff81ff81fff002db80de80d6b
def v196 : W := 0xffffffe0fffff8fffbeda0fffbd8
def v197 : W := 0x1c0000000000001c904122000000
def v198 : W := 0x238007e0070000234206d0171294
def v199 : W := 0x8038e007e00000c029a805e80949
def v200 : W := 0x7fc71ff81fffff3b5657da17d6b6
def v201 : W := 0x7fc71ff81f1fff3fd657fa1716b6
def v202 : W := 0x63801fe01f00f802000480150090
def v203 : W := 0xffc7fff8fffffff7c6fff8bfb6fe
def v204 : W := 0x3f8007e007e0003fd247f2177294
def v205 : W := 0xffffffff070000ffdf7ffb171294
def v206 : W := 0x3c00070007e0003850471206d084
def v207 : W := 0x40071800180738c00d380928052a
def v208 : W := 0xbff8e7ffe7f8c73b72c7d6d7dad5
def v209 : W := 0x40471818f81fff0024900ce80d6b
def v210 : W := 0x40071800f81fffc02db80de80d6b
def v211 : W := 0xffffffff1f1fffffdf7ffb1716b6
def v212 : W := 0x3f8007e00700003b5247d2171294
def v213 : W := 0x3f8007e007e0003fd247d217f294
def v214 : W := 0x3f8007e007e0003fd247b217f294
def v215 : W := 0xfffff81fffffffefffb80dfb7f6b
def v216 : W := 0x3f8007e007e0003fd247f217f294
def v217 : W := 0x3f8007e007e0003fd247f217d294
def v218 : W := 0x3f8007e007e0003fd247f217b294
def v219 : W := 0xc07f0000f81f00c0290000680900
def v220 : W := 0xfffffffff81ffffdfffb7fe80d6b
def v221 : W := 0x3fff0000ffff002ffb00007b7b00
def v222 : W := 0x3f80ffe0ffe0f81680eda0bda0d8
def v223 : W := 0x3fffffff0000003ddf7b7b000000
def v224 : W := 0x43871800180738c68d380939252a
def v225 : W := 0xe3fffffff81fffe16fba5de80d6b
def v226 : W := 0xc3fff8fff81fffc6adb8adf92d7b
def v227 : W := 0xc3fff81ff81fffc7afb80df92f6b
def v228 : W := 0xe3ffffff1f1fffe34f3ed91716b6
def v229 : W := 0x407ff81f181fff002db80dc00d6b
def v230 : W := 0xe3ffffffff1fffc22dbc8dfd0dfb
def v231 : W := 0xe3ffffffff1fff236696dcd71ef7
def v232 : W := 0x404718181f1fff020414881716b6
def v233 : W := 0xff87ffe0ffe7f8d68dfda9bda5fa
def v234 : W := 0x407ff81f181fffc02db80de80d6b
def v235 : W := 0xffff1800ffff38efff38097b7f2a
def v236 : W := 0x438718e0180738c78f386939272a
def v237 : W := 0x438718e0180738030610c8110632
def v238 : W := 0x9c38e007e0e0001830c106c0c841
def v239 : W := 0x438718e0180738c78f38e939273a
def v240 : W := 0x438718e0180738c78f38e939253a
def v241 : W := 0x438718e0180738c78f38c939273a
def v242 : W := 0x438718e0180738c78f38a939273a
def v243 : W := 0x438718e0180738c78f38e9392732
def v244 : W := 0x438718e0180738c78f38e939263a
def v245 : W := 0xbc78e71f00000038504312000000
def v246 : W := 0x63871fe01f1fff030614c81716b6
def v247 : W := 0x43871ff81f1fff030616d81716b6
def v248 : W := 0xffffe71fffffc7fffbc716fffbc5
def v249 : W := 0x43c71ff8181fff234616d81716b6
def v250 : W := 0x43c71ff8181fff030616d81506b6
def v251 : W := 0x4387ffe01807f8d78beda0bda3d8
def v252 : W := 0x43ffffff000000fddf7b7b000000
def v253 : W := 0xffc7fff8ffffff3346d7d89796f6
def v254 : W := 0xffc71ff8ffffffe7c616d83f36b6
def v255 : W := 0xffc7fff8ffffffd684fda8bda4fa
def v256 : W := 0xffff1ff8ffffff2b7616d8575eb6
def v257 : W := 0x63871fe01f1fff234616d81716b6
def v258 : W := 0x63c71fe01f1fff234204801716b6
def v259 : W := 0x63c71fe01f1ff823420480171290
def v260 : W := 0xffffffff1f1fff3b5657da1716b6
def v261 : W := 0x63c71ff81f1fff234614881716b2
def v262 : W := 0x63c71ff8181fff21461258021626
def v263 : W := 0x63c71ff8181fff234612d8110632
def v264 : W := 0x63c71ff8181fff214616d80404b6
def v265 : W := 0x63c71ff81f1fff020416d81504b6
def v266 : W := 0x63c71ff81f1fff020414881716b6
def v267 : W := 0x63c71ff81f1fff224416981714b6
def v268 : W := 0x63c71ff81f1fff214616580614a6
def v269 : W := 0x63c71ff81f1fff030614c81506b2
def v270 : W := 0x63c71ff81f1fff23461258131622
def v271 : W := 0x63c71ff81f1fff23420690171294
def v272 : W := 0x7fc70000ffff002ff200007b7b00
def v273 : W := 0x63ffffff000000395f7b7b000000
def v274 : W := 0x63c71ff8f81fff2166925ce80d6b
def v275 : W := 0x63c71ff81f1fff234616d81504b2
def v276 : W := 0x7f801fe0ffe0f81680c5a0bda0d8
def v277 : W := 0x7f870000ffff00effb00007b7b00
def v278 : W := 0x7f801fe0ffe0f8d680eda0bda0d8
def v279 : W := 0xfc7fff1fffffffd02dfd0dec8deb
def v280 : W := 0xfc7fff1fffffff3874d71ec6dce7
def v281 : W := 0xfc7ff81fffffffe87db80dea5d6b
def v282 : W := 0x807fe01ff81fffc02db80de80d6b
def v283 : W := 0x807fe01ff81fff002d900de80d6b
def v284 : W := 0xffffffffe7f8c7fdffff7fc6d8c5
def v285 : W := 0xbc38e71fe7e0c73870c716c6d8c5
def v286 : W := 0x9c78e01fe7f8c71830c506c6d8c5
def v287 : W := 0x9c38e71fe7f8c71830c716c6d8c5
def v288 : W := 0x9c7f0000ffff00effb00007b7b00
def v289 : W := 0x9c78e01fe7f8c73870c716c6d8c5
def v290 : W := 0xfff8fffffff8ffd6a0eda4fda8d9
def v291 : W := 0xfff8fffffff8ff3a70c796d7d8d5
def v292 : W := 0xbc38e71fe7e0c71830c716c4c8c5
def v293 : W := 0xfc7fe71fffffc7f879c716eed9c5
def v294 : W := 0xc07fe01ff81fc7c0298004e80941
def v295 : W := 0xbc7fe71fe7ffc7397bc716c6dbc5
def v296 : W := 0xffffe71fffffc73b72c716d7dac5
def v297 : W := 0xffffe01fffffc7effb8004fb7b41
def v298 : W := 0xbc78e01fe7f8c700208004c00841
def v299 : W := 0xbc78e01fe7f8073870c316c2d845
def v300 : W := 0xbc78001fe7f80728700216425805
def v301 : W := 0xffffffffe7f8c73976d75ec6d8c5
def v302 : W := 0xbc78e01fe7f8c73870c106c2d841
def v303 : W := 0xbc78e01fe7f8c728708404c6d8c5
def v304 : W := 0xbc78e01fe7f8c728708216c25845
def v305 : W := 0xfff8ffffe7f8c7fcf0ef36c6d8c5
def v306 : W := 0xbff8e7ffe7f8c73df2c776c6d8c5
def v307 : W := 0xbc78e71fe7f80738704316425805
def v308 : W := 0xbc78e71fe7e0c73850c7168480c5
def v309 : W := 0xbc78e71fe7f8073870c716c6d8c5
def v310 : W := 0xbc78e71fe7f8c728708614c658c5
def v311 : W := 0xbc78e71fe7f8c71020c504c6d8c5
def v312 : W := 0xbc78e71fe7f8c71830c506c4c8c1
def v313 : W := 0xbc78e71fe7f8c71020c716c488c5
def v314 : W := 0xbc78e71fe7f8c738704712465884
def v315 : W := 0xbc78e71fe7f8c73850c7128690c4
def v316 : W := 0xbc78e71fe7f8c73060c714c698c5
def v317 : W := 0xbc78e71fe7f8c73870c504c6d8c1
def v318 : W := 0xbc78e71fe7f8c73870c316c25841
def v319 : W := 0xbff8e7ff00000039524352000000
def v320 : W := 0xbf80ffe0e7e0f81680eda095a0d8
def v321 : W := 0xbc7f0000e7ff0029720000425a00
def v322 : W := 0xbc7f0000e7ff0028790000425900
def v323 : W := 0xbc7f0000ffff002b7b00007b7b00
def v324 : W := 0xbc7f0000e7ff00edfb00006a7b00
def v325 : W := 0xbfb8e7e7000000dc996923000000
def v326 : W := 0xbfb8e7e70000003dd24372000000
def v327 : W := 0xbf80ffe0e7e0f8d680eda0bda0d8
def v328 : W := 0xbfb8ffff000000fddf7b7b000000
def v329 : W := 0xbfff0000e7ff00effb00007b7b00
def v330 : W := 0xbff8e7ff000000fddb6b73000000
def v331 : W := 0xbff8e7ff0000003cd04332000000
def v332 : W := 0xbfff0000e7ff002ffb0000537b00
def v333 : W := 0xbff8ffff0000003dd67b7b000000
def v334 : W := 0xbfffe7ff000000fddf7b7b000000
def v335 : W := 0xbfffe7ff0000003ddf537b000000
def v336 : W := 0xfffffffff81fffd4adf92de80d6b
def v337 : W := 0xc07fe01ff81fffc0298004e80d6b
def v338 : W := 0xfffff81fffffffc6adb80df92d6b
def v339 : W := 0xc07ff81f181fffc00db80d80046b
def v340 : W := 0xc07ff81f181fffc00d380928052a
def v341 : W := 0xc07ff81f1f1fffc20d3c891716b6
def v342 : W := 0xc07ff81f181fffc02d380d400d23
def v343 : W := 0xc07ff81ff81fff0024900ce80d6b
def v344 : W := 0xbc78e71fe7f8c73870c716c488c1
def v345 : W := 0xff87ffe0ffe7f8d78beda0bda3d8
def v346 : W := 0xc07ff81ff81fffc02d900ce80d63
def v347 : W := 0xc07ff81ff81fffc024b80ce80c6b
def v348 : W := 0xc07ff81ff81fffc00db809a8046a
def v349 : W := 0xc07ff81ff81fff002d900dc00d63
def v350 : W := 0xc07ff81ff81fffc02d3809680d22
def v351 : W := 0xc07ff81ff81fffc029a804e80949
def v352 : W := 0xdc7f0000ffff00ceb900007b7b00
def v353 : W := 0xc3ffffff000000d58f7b7b000000
def v354 : W := 0xc07ff81ff81fffc02db80dc00c63
def v355 : W := 0xdfbfffff000000dd9f7b7b000000
def v356 : W := 0xdfbf0000ffff00cfbb00007b7b00
def v357 : W := 0xfc7f0000ffff0028700000425800
def v358 : W := 0xe3ffffff000000e5cf3a79000000
def v359 : W := 0xe3ffffff000000f14f7b7b000000
def v360 : W := 0xe3ffffff000000e95f3a5b000000
def v361 : W := 0xfc7f0000ffff00e97b00006a5b00
def v362 : W := 0xfc7f0000ffff00c0290000680900
def v363 : W := 0xfc7f0000ffff00ecf900006a7900
def v364 : W := 0xfc7f0000ffff00ea7900007b7b00
def v365 : W := 0xffb8ffe7ffe0f8de99eda3bda0d8
def v366 : W := 0xff801fe0ffe038d6806da03da098
def v367 : W := 0xffffffe0fffff8d6a9eda0fda9d8
def v368 : W := 0xffff1fe0fffff8effb04807f7b90
def v369 : W := 0xffc7ffe0fffff8f7c2eda0bfb2d8
def v370 : W := 0xff8018e0ffe038c68028a0392018
def v371 : W := 0xff801fe0ffe0f8c6802ca03d2098
def v372 : W := 0xff801fe0ffe0f802000480150090
def v373 : W := 0xff801fe0ffe0f8d68045a03da090
def v374 : W := 0xff801fe0ffe0f8c6808480bda0d8
def v375 : W := 0xff80ffe0ffe038d680eda0bda0d8
def v376 : W := 0xffffffffffe0f8d68dfda9bda0d8
def v377 : W := 0xfff8ffffffe0f8fed0efb2bda0d8
def v378 : W := 0xff80ffe0ffe038d68069a0392018
def v379 : W := 0xff80ffe0e7e0f8d480eda08480d8
def v380 : W := 0xff80ffe0ffe0f81200c580bda0d8
def v381 : W := 0xffc70000ffff00c6800000392000
def v382 : W := 0xff870000ffe700efdb00003b7300
def v383 : W := 0xff80ffe0ffe0f8d680c580bda0d0
def v384 : W := 0xff80ffe0ffe0f8d200ed80bd80d8
def v385 : W := 0xff80ffe0ffe0f8c680ac80bd20d8
def v386 : W := 0xff80ffe0ffe0f81680c5a095a0d0
def v387 : W := 0xff80ffe0ffe0f8d6806da03d2090
def v388 : W := 0xff80ffe0ffe0f8d480ed20ac80c8
def v389 : W := 0xff870000ffe700c6890000392100
def v390 : W := 0xff80ffe0ffe0f8d680eda09580d0
def v391 : W := 0xff80ffe0ffe0f8d680e920b92048
def v392 : W := 0xff870000ffe700c7820000392200
def v393 : W := 0xffb8ffff000000dc9d7b7b000000
def v394 : W := 0xffb8ffe7000000dc906922000000
def v395 : W := 0xffb8ffe7000000d4896921000000
def v396 : W := 0xff870000ffff00c7ab00007b7b00
def v397 : W := 0xffb8ffe7000000fddb6b73000000
def v398 : W := 0xffbfffe7000000dd9f796b000000
def v399 : W := 0xffbf0000ffe700effb00007b7b00
def v400 : W := 0xffbf0000ffe700cfbb0000796b00
def v401 : W := 0xffc70000ffff0023420000131200
def v402 : W := 0xffbfffe7000000fddf7b7b000000
def v403 : W := 0xffff0000e7ff00edfb0000425b00
def v404 : W := 0xfff8ffff000000d4806920000000
def v405 : W := 0xffc70000ffff00e7e200007b7b00
def v406 : W := 0xffc70000ffff00e7cb00003b3300
def v407 : W := 0xfff8ffff00000038504312000000
def v408 : W := 0xffc70000ffff00efd200003b7200
def v409 : W := 0xfff8ffff000000fcd96b33000000
def v410 : W := 0xfff8ffff000000fcd47b7b000000
def v411 : W := 0xfff8ffff000000fdd26b72000000
def v412 : W := 0xffff0000ffff002ff20000537a00
def v413 : W := 0xffff0000ffe700efdb0000392300
def v414 : W := 0xffff0000ffff002b7b0000535b00
def v415 : W := 0xffff0000ffff002b7200007b7b00
def v416 : W := 0xffff0000ffff00c6a900007b7b00
def v417 : W := 0xffff0000ffff00c7ab0000792b00
def v418 : W := 0xff80ffe0ffe0f81200eda09580d8
def v419 : W := 0xc07ff81ff81fff0024b80dc00c6b
def v420 : W := 0xffffffff000000fdd67b7a000000
def v421 : W := 0xffff0000ffff00eff200007b7a00
def v422 : W := 0xffff0000ffff00edfb00006a5900
def v423 : W := 0xffff0000ffff00eb7b00007b5b00
def v424 : W := 0xffff0000ffff00e7eb00007b3b00
def v425 : W := 0xffff0000ffff00efdb00003b3200
def v426 : W := 0xffff0000ffff00eef900007b7900
def v427 : W := 0xffffe7e7000000fddb6b73000000
def v428 : W := 0xffff0000ffff00effb0000792900
def v429 : W := 0xffff0000ffff00effb0000535a00
def v430 : W := 0xffffffe7000000fddb6923000000
def v431 : W := 0xffffe7ff000000fddb4372000000
def v432 : W := 0xffffffff000000d58f7969000000
def v433 : W := 0xffffffff0000003dd6537a000000
def v434 : W := 0xffffffff000000395f535b000000
def v435 : W := 0xffffffff00000039567b7b000000
def v436 : W := 0xffffffff000000d48d7b7b000000
def v437 : W := 0xffffffff000000f5cf7b79000000
def v438 : W := 0xffffffff000000eddf3a59000000
def v439 : W := 0xffffffff000000dc9d792b000000
def v440 : W := 0xffffffff000000fcdd7b3b000000
def v441 : W := 0xffffffff000000f95f7b5b000000
def v442 : W := 0xffffffff000038fddf7b7b00042a
def v443 : W := 0xffffffff000000fddf7b7b025004
def v444 : W := 0xffffffff000000fddf7929000000
def v445 : W := 0xffffffff000000fddf535a000000
def v446 : W := 0xffffffff000000fddb6b32000000
def v447 : W := 0xffffffff000000fddf7b7b021204
def v448 : W := 0xffffffff000000fddf7b7b282008
def v449 : W := 0xffffffff000000fddf7b7b280108
def v450 : W := 0xffffffff000000fddf7b7b025200
def v451 : W := 0xffffffff000007fddf7b7b000426
def v452 : W := 0xffffffff000000fddf7b7b282100
def v453 : W := 0xffffffff0018c7fddf7b7b000000
def v454 : W := 0xffffffff000700fddf7b7b000522
def v455 : W := 0xffffffff000700fddf7b7b000300
def v456 : W := 0xffffffff0000fffddf7b7b000422
def v457 : W := 0xffffffff001807fddf7b7b021004
def v458 : W := 0xffffffff000700fddf7b7b000622
def v459 : W := 0xffffffff001f07fddf7b7b000422
def v460 : W := 0xffffffff001f00fddf7b7b021200
def v461 : W := 0xffffffff00e000fddf7b7b00a000
def v462 : W := 0xffffffff00e000fddf7b7b006000
def v463 : W := 0xffff0007ffff00effb00057b7b01
def v464 : W := 0xffffffffe0e000fddf7b7b282000
def v465 : W := 0xffffffff180738fddf7b7b000422
def v466 : W := 0xffffffff180038fddf7b7b280008
def v467 : W := 0xffffffff07e000fddf7b7b025000
def v468 : W := 0xffffffff071800fddf7b7b021000
def v469 : W := 0xffffffff180700fddf7b7b280100
def v470 : W := 0xffffffff1800f8fddf7b7b000000
def v471 : W := 0xffffffff181f00fddf7b7b000000
def v472 : W := 0xffffffff181ffffddf7b7b28052a
def v473 : W := 0xffffffff181ffffddf7b7b021626
def v474 : W := 0xffff0000ffff00effb28017b7b08
def v475 : W := 0xffff0000ffff00effb02127b7b04
def v476 : W := 0xfffffffff80000fddf7b7b280000
def v477 : W := 0xffffffffe7e000fddf7b7b000000
def v478 : W := 0xffff0000ffff00effb02527b7b00
def v479 : W := 0xffff0000ffff00effb02507b7b04
def v480 : W := 0xffff0000ffff07effb00047b7b05
def v481 : W := 0xffff0000ffff00effb28217b7b00
def v482 : W := 0xffff0000ffff00effb28207b7b08
def v483 : W := 0xffff0007ffff00effb00037b7b00
def v484 : W := 0xffff0000ffff38effb00807b7b18
def v485 : W := 0xffff1800ffff38effb28007b7b08
def v486 : W := 0xffff0018ffffc7effb00007b7b00
def v487 : W := 0xffff0018ffff07effb02107b7b04
def v488 : W := 0xffff0007ffff00effb00067b7b01
def v489 : W := 0xffff001fffff07effb00047b7b01
def v490 : W := 0xffff001fffff00effb02127b7b00
def v491 : W := 0xffff00e0ffff00effb00c07b7b10
def v492 : W := 0xffff00e0ffff00effb00a07b7b10
def v493 : W := 0xffff00e0ffff00effb00607b7b00
def v494 : W := 0xffff07e0ffff00effb02507b7b00
def v495 : W := 0xffff0718ffff00effb02107b7b00
def v496 : W := 0xffffe007ffff00effb28017b7b00
def v497 : W := 0xffff18e0ffff38effb00807b7b10
def v498 : W := 0xffff18e0ffff00effb28207b7b00
def v499 : W := 0xffff1800fffff8effb00007b7b00
def v500 : W := 0xffff1fe0ffff00effb00007b7b00
def v501 : W := 0xff80ffe0ffe0f8d689eda0bda1d8
def v502 : W := 0xfffff800ffff00effb28007b7b00
def v503 : W := 0xffffe01fffff00effb00007b7b00
def v504 : W := 0xff80ffe0ffe0f8d689eda1bda0d8
def v505 : W := 0xffffffff00e000fddf7b7b00c000
def v506 : W := 0xfffff81ff81fffc4adb80de80d6b
def v507 : W := 0xffffffe0ffe0f8d689eda0bda0d8
def v508 : W := 0xff80ffffffe0ffd680eda4bda0d9
def v509 : W := 0xff80ffe7ffe0f8d680eda3bda0d8
def v510 : W := 0xff80ffe0ffe7f8d680eda0bda3d8
def v511 : W := 0xff80ffe0ffe0ffd680eda4bda0dd
def v512 : W := 0xff80ffe7ffe0f8d680eda6bda0d9
def v513 : W := 0xff80ffe7ffe0f8d680eda5bda0d9
def v514 : W := 0xffc0fff8fff8ffd680eda0bda0d8
def v515 : W := 0xffb8ffe7ffe0f8d689eda1bda0d8
def v516 : W := 0xff87ffe0ffe7f8d689eda0bda1d8
def v517 : W := 0xfff8ffffffe0f8d680eda0bda0d8
def v518 : W := 0xffc7ffe0fffff8d680eda0bda0d8
def v519 : W := 0xc07ff81ff8ffffc02db80de8cd6b
def v520 : W := 0xc07ff81ff81fffc4adb82de82d6b
def v521 : W := 0xc07ff81ff81fffc4adb82de80d6b
def v522 : W := 0xc07ff81ff81fffc4adb80de82d6b
def v523 : W := 0xc07ff81ff8ffffc02db80de8ad6b
def v524 : W := 0xc07ff81ff8ffffc02db80de86d6b
def v525 : W := 0xdc7ff81ff8ffffc4adb80de82d6b
def v526 : W := 0xc3fff8fff81fffc4adb82de80d6b
def v527 : W := 0xc07ff8fff81fffc02db86de80d6b
def v528 : W := 0xfc7ff81fffffffc02db80de80d6b
def v529 : W := 0xe3fffffff81fffc02db80de80d6b
def v530 : W := 0xbc78e7ffe7f8c73870c776c6d8c5
def v531 : W := 0xbc78e71fe7f8c73972c756c6dac5
def v532 : W := 0xbc78e71fe7f8c73972c756c6d8c5
def v533 : W := 0xbc78e71fe7f8c73972c716c6dac5
def v534 : W := 0xbc78e71fe7ffc73870c716c6dbc5
def v535 : W := 0xbc78e71fe7f8ff3870c796c6d8dd
def v536 : W := 0xbc78ffffe7f8ff3870c796c6d8d5
def v537 : W := 0xbc78e7ffe7f8c73870c7d6c6d8d5
def v538 : W := 0xbc78e7ffe7f8c73870c7b6c6d8d5
def v539 : W := 0xbff8e7ffe7f8c73972c756c6d8c5
def v540 : W := 0xbc7fe71fe7ffc73972c716c6dac5
def v541 : W := 0x63c71ff81f1fff2b5616da1716b6
def v542 : W := 0xfff8ffffe7f8c73870c716c6d8c5
def v543 : W := 0xfc7fe71fffffc73870c716c6d8c5
def v544 : W := 0xfc78ff1ffff8ff3870c716c6d8c5
def v545 : W := 0x63c71ff81f1fff2b5616d81756b6
def v546 : W := 0xffffe71fe7f8c73972c716c6d8c5
def v547 : W := 0x63c71ff81fffff234616d817b6b6
def v548 : W := 0x63c71ff81fffff234616d81776b6
def v549 : W := 0x63c71ff81f1fff2b5616da1756b6
def v550 : W := 0x63c71ff81fffff234616d817d6b6
def v551 : W := 0xdc7ff81ff8ffffd4adf92de8ad6b
def v552 : W := 0x7fc71ff81fffff2b5616d81756b6
def v553 : W := 0x63ff1fff1f1fff2b5616da1716b6
def v554 : W := 0xdc7ff81ff81fffdcbdf92fe80d6b
def v555 : W := 0xffb8ffe7ffe0f8d6a9eda5fda9d9
def v556 : W := 0xffffffffe00000fdfffb7fe80949
def v557 : W := 0x9c38e007e00000d4a9e925e80949
def v558 : W := 0x9c38e007e0e000dcb9e926e8e949
def v559 : W := 0x9c38e007e0e000dcb9e925e8e949
def v560 : W := 0x9c38e007e0e000dcb9e927e8c949
def v561 : W := 0x9c38e007e0e000dcb9e927e8a949
def v562 : W := 0x9c38e007e0e000dcb9e927e86949
def v563 : W := 0x9c38e007e0e000dcb9e927e8e949
def v564 : W := 0xe3ffffff1f1fff234616d81716b6
def v565 : W := 0xffff1ff81f1fff2b5616d81716b6
def v566 : W := 0xffc71ff8ffffff234616d81716b6
def v567 : W := 0x63c71fff1f1fff234616db1716b6
def v568 : W := 0xff80ffe0ffe0f8d689eda1bda1d8
def v569 : W := 0xffff0000ffff00ceb90000796900
def v570 : W := 0x1f0700200004400d23
def v571 : W := 0xc4892821000000
def v572 : W := 0x29520252000000
def v573 : W := 0x28500212025004
def v574 : W := 0x21420250021204
def v575 : W := 0x0
def v576 : W := 0x29520000025200
def v577 : W := 0xc4802820282008
def v578 : W := 0xc0092801280108
def v579 : W := 0xc4890000282100
def v580 : W := 0xff0000800480046b
def v581 : W := 0xf8000084808480d8
def v582 : W := 0xc7000084048480c5
def v583 : W := 0xff000004800404b6
def v584 : W := 0x1f0000200000425b00
def v585 : W := 0x180700200004425805
def v586 : W := 0x1f0700000000021626
def v587 : W := 0x1807380000000028052a
def v588 : W := 0x7e00002000000137200
def v589 : W := 0x718c700000400061084
def v590 : W := 0x7e0000000040006d084
def v591 : W := 0x18003802000080392018
def v592 : W := 0x7e0000200048015a090
def v593 : W := 0x18070002000000392300
def v594 : W := 0x1f1f0002000000131200
def v595 : W := 0x181fff00000000000422
def v596 : W := 0x18073802000080110632
def v597 : W := 0x1f00f802000480150090
def v598 : W := 0xe018c700208004c00841
def v599 : W := 0xe7e0c0000084008480c0
def v600 : W := 0xe0e00000200000686900
def v601 : W := 0xe0e00000008000a8a048
def v602 : W := 0xe0e00000208004c0c841
def v603 : W := 0xe7f80000200000425800
def v604 : W := 0xf81f0000200000680900
def v605 : W := 0xf800f800008000a80048
def v606 : W := 0xffe00002000000392000
def v607 : W := 0xfffff802208480fffbd8
def v608 : W := 0xffffc702208404fffbc5
def v609 : W := 0xffffff02008480bfb6fe
def v610 : W := 0xffffff00208404eeddef
def v611 : W := 0xffffff022004807f7fb6
def v612 : W := 0x1f0000000004125b000000
def v613 : W := 0x7180000c700000610040084
def v614 : W := 0x1f0000070004100d000423
def v615 : W := 0x1f00000700000216000005
def v616 : W := 0x70000000010004712048084
def v617 : W := 0x7e000000010004372000000
def v618 : W := 0x7e0000000000006d0040094
def v619 : W := 0x7e0000000100045a0048090
def v620 : W := 0x18e0000038000410c8000432
def v621 : W := 0x18e000000000043869000000
def v622 : W := 0x18180000ff00041008000422
def v623 : W := 0x18e0000038000028a0000018
def v624 : W := 0x1ff800000000041258000000
def v625 : W := 0x1fe00000f800000480040090
def v626 : W := 0xffffff02208004fb7f6b
def v627 : W := 0xe71f00000010004312000000
def v628 : W := 0xe00700000010006923000000
def v629 : W := 0xe0000000001000e920808048
def v630 : W := 0x1ff81f1fff020416d81716b6
def v631 : W := 0xe0070000000000a805800049
def v632 : W := 0xe01f0000c700008004800041
def v633 : W := 0xe0070000001000c106808041
def v634 : W := 0xe7000000c01000c5008480c0
def v635 : W := 0xe71fe7f8c71020c716c6d8c5
def v636 : W := 0xf81f00000000043809000000
def v637 : W := 0xf8000000f80000a800800048
def v638 : W := 0xffe000000010006920000000
def v639 : W := 0xffe0ffe0f81200eda0bda0d8
def v640 : W := 0xffff0000ff0004bedd8404ff
def v641 : W := 0xffff0000c71004ff7f8480c5
def v642 : W := 0xffff0000f81004fffb8480d8
def v643 : W := 0xffff0000ff10047ffb0404b6
def v644 : W := 0xffff0000ff1000efb68480dd
def v645 : W := 0xffff0000ff1004fb7f80046b
def v646 : W := 0xf81ff81fff0024b80de80d6b
def v647 : W := 0x38000700000008190003000000
def v648 : W := 0x7000000070001061048000622
def v649 : W := 0x70000000000010f1049000000
def v650 : W := 0x70000000700000d1009000522
def v651 : W := 0x38000000000008390000404900
def v652 : W := 0x70000000700010b0000000300
def v653 : W := 0x38000700000000290005400901
def v654 : W := 0x470000001f0021420000021200
def v655 : W := 0x40001800180720400210021004
def v656 : W := 0x38000700000008300006404801
def v657 : W := 0x4000180018c700000000000000
def v658 : W := 0x470018001f0700041008000422
def v659 : W := 0x47001800000021461258000000
def v660 : W := 0x471ff8001fff214616d80616b6
def v661 : W := 0x78001f00000028500212000000
def v662 : W := 0x78000000180028700000425800
def v663 : W := 0x78001f00180700200004400801
def v664 : W := 0x7f0000001f0000290000400900
def v665 : W := 0x78001fe7f8c728708616c6d8c5
def v666 : W := 0x7f0000000000295b0000000000
def v667 : W := 0x7f0000ffff002b7b00007b7b00
def v668 : W := 0x7f001f000000000d1009000000
def v669 : W := 0x7f001f001807297f125f425805
def v670 : W := 0x7f001f001f00297f125b425b00
def v671 : W := 0x38000e0000000068000a0112010
def v672 : W := 0x7f001f001f07297f100d425f23
def v673 : W := 0x7f001f001f07287d121f425d27
def v674 : W := 0x7f001f001f07216f125d421f27
def v675 : W := 0x7fffff000000395f7b7b000000
def v676 : W := 0x7f001ff81fff002d900de80d6b
def v677 : W := 0x7f001f001f07297f125f400d23
def v678 : W := 0x7ff81f001fff002db80dc00d6b
def v679 : W := 0x38000e0000000030200c0110210
def v680 : W := 0x380000000000007820000112200
def v681 : W := 0x38000e000000005820060000000
def v682 : W := 0x2040071800000020400210000000
def v683 : W := 0x1c00000000e0001810410200c000
def v684 : W := 0x1c00000000e0000c900000006000
def v685 : W := 0x1c00000000e0001480412000a000
def v686 : W := 0x200007000700c000000400040080
def v687 : W := 0x2000070007000020400610061084
def v688 : W := 0x2040000007180020400000021000
def v689 : W := 0x204007181f1fff224006901716b6
def v690 : W := 0x2078071f0718c728700616465885
def v691 : W := 0x2040e71f0718c73040c7168690c5
def v692 : W := 0x20401ff80718ff204416d80614b6
def v693 : W := 0x20470718071fc7214616580616a6
def v694 : W := 0x238007e000000021420250000000
def v695 : W := 0x2380000007000023420000131200
def v696 : W := 0x238007e007000002000480150090
def v697 : W := 0x3c00070007e00010004500048080
def v698 : W := 0x23c007f80718c7234206d0171294
def v699 : W := 0x238007e01f1fff234206d01716b6
def v700 : W := 0x23801ff80700ff234616d81716b6
def v701 : W := 0x3c00000007e00028500000025000
def v702 : W := 0x23c707f8071f07234616d81716b6
def v703 : W := 0x3c00070000000038504312000000
def v704 : W := 0x20400718e7f8c720608614c6d8c5
def v705 : W := 0x3f8000000000002dd20000000000
def v706 : W := 0x3c40071807f8c73850471206d084
def v707 : W := 0x3c00e71f07e0c73850c71686d0c5
def v708 : W := 0x3c78071f07f8073870471646d885
def v709 : W := 0x3f80000007e00006800000112000
def v710 : W := 0x3f80070007e0003fd2471217f284
def v711 : W := 0x3f800000ffff002ff200007b7b00
def v712 : W := 0x3f8007e000000014804120000000
def v713 : W := 0x3f8007e007e00037c247f017b294
def v714 : W := 0x3f8007e007e0002fd206d0177294
def v715 : W := 0x3f8007e007e0003dd2477206d084
def v716 : W := 0x3f8007e007e0003ed047b217f094
def v717 : W := 0x40001800180038c0002800280008
def v718 : W := 0x3f80ffe007e0f81680eda095a0d8
def v719 : W := 0x3f8007e007e0003fd247f215a090
def v720 : W := 0x3f8007e007e0003fd245a017f290
def v721 : W := 0x3f8007e0ffe0f81680c5a0bda0d8
def v722 : W := 0x3fff000007ff002ffb0000537b00
def v723 : W := 0x3f80ffff0000003dd67b7b000000
def v724 : W := 0x3fff07ff0000003ddf537b000000
def v725 : W := 0x4007180018073800041008000422
def v726 : W := 0x40070000180700c0090000280100
def v727 : W := 0x400018001800f800000000000000
def v728 : W := 0x40071800000000c00d3809000000
def v729 : W := 0x40470000181f0000000000000000
def v730 : W := 0x4007f81f1807ffc00db80da8056b
def v731 : W := 0x4047181800000000041008000000
def v732 : W := 0x3f8007e007e0003fd24372137200
def v733 : W := 0x3c000700e7f8c73870c716c6d8c5
def v734 : W := 0x438018e0000000c4802820000000
def v735 : W := 0x40471818181fffc00d380928052a
def v736 : W := 0x40471818181fff21461258021626
def v737 : W := 0x4047f81f181fff0004b80d80046b
def v738 : W := 0x40471ff8181fff000416d80404b6
def v739 : W := 0x407f181f181fff002d100d400d23
def v740 : W := 0x407f181f181f3fc02d380d680d2b
def v741 : W := 0x43800000180000c6800000392000
def v742 : W := 0x438018e0ffe0f8c680aca0bda0d8
def v743 : W := 0x438018e018003802000080110010
def v744 : W := 0x43870000000000c58b0000000000
def v745 : W := 0x4387000018070003020000110200
def v746 : W := 0x438718e0180738c30f38c939073a
def v747 : W := 0x43870000ffff00c7ab00007b7b00
def v748 : W := 0x438718e000000001061048000000
def v749 : W := 0x438718e0180700c78f3869392300
def v750 : W := 0x438718e0180038c78f38e9392018
def v751 : W := 0x438718e0180738c78f38e9110632
def v752 : W := 0x438718e0180738c78638e839263a
def v753 : W := 0x438718e0180738c78f10c8392732
def v754 : W := 0x43c718f8181f3f234612d8131636
def v755 : W := 0x43871ff81807ff030616d81506b6
def v756 : W := 0x438718e01f1fff030614c81716b6
def v757 : W := 0x4387ffff000000d58f7b7b000000
def v758 : W := 0x43ff0000181f00effb00007b7b00
def v759 : W := 0x43c718f8181fff030610c8110632
def v760 : W := 0x43ff18ff000000eddf3a7b000000
def v761 : W := 0x6380ffe01f00f81200eda09580d8
def v762 : W := 0x63801fe000000000000000000000
def v763 : W := 0x638000001f000002000000110000
def v764 : W := 0x63801fe01f00f8c6802ca03d2098
def v765 : W := 0x63801fe01f00f8234206d0171294
def v766 : W := 0x63801fe0ffe0f802008480bda0d8
def v767 : W := 0x63801fe01f1fff020004801716b6
def v768 : W := 0x63801ff81f00ff020416d81504b6
def v769 : W := 0x63c7000000000021420000000000
def v770 : W := 0x63871fe01f07f8030614c81506b2
def v771 : W := 0x63871fe01f0738234616d81716b6
def v772 : W := 0x63c01ff81f18ff22400690171094
def v773 : W := 0x63c700001f1f00e7cb00003b3300
def v774 : W := 0x63c70000ffff00236200007b7b00
def v775 : W := 0x63c700001f1fff234204801716b6
def v776 : W := 0x63c700181f1f0723461258131626
def v777 : W := 0x63c71ff8070000234616d8171294
def v778 : W := 0x63c718181f1fff23461008131622
def v779 : W := 0x63c707e01f1f00234206d0171294
def v780 : W := 0x63c718e01f1f38234610c8131632
def v781 : W := 0x63c71ff80000ff214616d80404b6
def v782 : W := 0x63c71ff8000000e5cf3a79000000
def v783 : W := 0x63c71ff8180738234612d8110632
def v784 : W := 0x63c71ff80718c721461658061084
def v785 : W := 0x63c71ff81f00f8234616d8150090
def v786 : W := 0x63c71ff81f1f0023461258131200
def v787 : W := 0x63c71ff81f1fffe34f3ed93f17be
def v788 : W := 0x63c71ff81f1fffe7cf16d83f37b6
def v789 : W := 0x63c71ff81f1fffe7c63ef83f36be
def v790 : W := 0x63c71ff81f1fffe7cf3ef91716b6
def v791 : W := 0x63c707181f1fc723420610171284
def v792 : W := 0x60471f181f1fff204416180614a6
def v793 : W := 0x7f8700001fe700efdb00003b7300
def v794 : W := 0x63ff00001f1f002b7b0000535b00
def v795 : W := 0x63c7ffff00000031467b7b000000
def v796 : W := 0x63c71ff8ffffff236616d87f7fb6
def v797 : W := 0x63c71ff8ffffff234696d8bfb6fe
def v798 : W := 0x63c7ffff1f1fff33467ffb1716b6
def v799 : W := 0x63c7ffff1f1fff2346bedd9716ff
def v800 : W := 0x63ff1fff1f1fff2b5f16db1716b6
def v801 : W := 0x63ff1fff000000295f125b000000
def v802 : W := 0x63ff1fff1f1fff236f16dd571fb7
def v803 : W := 0x7f801fe01fe038d6806da03da098
def v804 : W := 0x7f801fe01fe0f8168045a015a090
def v805 : W := 0x8000e000e00000c000a800a80048
def v806 : W := 0x7fc700001fff002fd20000137200
def v807 : W := 0x7f871fe0000000fddf7b7b000000
def v808 : W := 0x7fc71ff80000003dd6537a000000
def v809 : W := 0x7fc71ff81fffff37c657f817b6b6
def v810 : W := 0x7fc71ff81fffff2fd616d81776b6
def v811 : W := 0x8038e007e0000000208004c00841
def v812 : W := 0x80380000e00000c0290000680900
def v813 : W := 0x8000e000e000c000008000800040
def v814 : W := 0x8038e007000000c0092801000000
def v815 : W := 0x8038e007f81fffc029a805e80d6b
def v816 : W := 0x8038f81fe000ffc02db80de80d6b
def v817 : W := 0x9c000000e0e000c4800000282000
def v818 : W := 0x8078e01fe018c728708216c25845
def v819 : W := 0x8078e01f00000000000000000000
def v820 : W := 0x8078e71fe018c71020c716c488c5
def v821 : W := 0x8078e01fe7f8c700208404c6d8c5
def v822 : W := 0x8078e01fe018c7c029a805e80949
def v823 : W := 0x8078e01ff81fff00208004e80d6b
def v824 : W := 0x807fe01fe01f07c02db80de80d6b
def v825 : W := 0x8078f81fe018ff0024b80dc00c6b
def v826 : W := 0x807fe01fe01fc7002d900dc00d63
def v827 : W := 0x9c00e000ffe0f8d680eda0bda0d8
def v828 : W := 0x9c00e000e0e0001000c100808040
def v829 : W := 0x9c00e000000000d4806920000000
def v830 : W := 0x9c380000000000cc990000000000
def v831 : W := 0x9c00ffe0e0e0f8d480eda0aca0d8
def v832 : W := 0x9c380000e0e00008300000404800
def v833 : W := 0x9c38e000e0e000dcb9e920e8e948
def v834 : W := 0x9c380000ffff00ceb900007b7b00
def v835 : W := 0x9c38e00700000018104102000000
def v836 : W := 0x80780000e0180000200000400800
def v837 : W := 0xa078e71fe718c720608614c618c5
def v838 : W := 0x9c38e007e0e000dcb9e927c0c841
def v839 : W := 0x9c38e007e0e000dc99e923a8a048
def v840 : W := 0x9c38e007e0e000ccb9a805e86949
def v841 : W := 0x9c38e007e0e000d839e907e8c949
def v842 : W := 0x9c38e007e0e000dcb96923686900
def v843 : W := 0x9c38e007e0e000dcb0e926e8e849
def v844 : W := 0x9c38e007e0e000dcb9c106e8e941
def v845 : W := 0x9c78e01fe0f8073870c316c2d845
def v846 : W := 0x9c38e71fe0e0c71830c716c4c8c5
def v847 : W := 0x9c38e007e7f8c71830c506c6d8c5
def v848 : W := 0x9c38ffff000000dc9d7b7b000000
def v849 : W := 0x9c7f0000e0ff00edfb00006a7b00
def v850 : W := 0x9c78e01fe0f8c71830c106c0c841
def v851 : W := 0x9c7fe01f000000fddf7b7b000000
def v852 : W := 0xbc00e700e7e0c0d480ed20aca0c8
def v853 : W := 0xbc00e70000000010004100000000
def v854 : W := 0xbc000000e7e00000000000000000
def v855 : W := 0xbc00e700e7e0c03850c71286d0c4
def v856 : W := 0xbc00ffe0e7e0f81000eda08480d8
def v857 : W := 0xbc00e700ffe0f81200c580bda0d8
def v858 : W := 0xbc00e700e7f8c71020c504c6d8c5
def v859 : W := 0xbc00e71fe7e0c71000c7168480c5
def v860 : W := 0xbc38e707e7e0c01830c506c4c8c1
def v861 : W := 0xbc38e707e7e0003870c716c6d8c5
def v862 : W := 0xbc40e718e7f8c73040c7108690c4
def v863 : W := 0xbc780000e7f8c728708404c6d8c5
def v864 : W := 0xbc780000e7f800ecf900006a7900
def v865 : W := 0xbc780718e7f8c728700610465884
def v866 : W := 0xbc780000ffff002a7000007b7b00
def v867 : W := 0xbc780700e7f8003870471246d884
def v868 : W := 0xbc78e007e7f8003870c106c2d841
def v869 : W := 0xbc78e71f000000fcd96b33000000
def v870 : W := 0xbc78e700e7f8c03870c500c6d8c0
def v871 : W := 0xbc78e71f07e0003850471206d084
def v872 : W := 0xbc78e71f00180738704316425805
def v873 : W := 0xbc78e71f0000c73850c7168480c5
def v874 : W := 0xbc78e71f0718c738504712061084
def v875 : W := 0xbc78e71fe0e0003870c316c0c841
def v876 : W := 0xbc78e71fe018c73870c316c00841
def v877 : W := 0xbc78e71fe7e0c03850c7128480c0
def v878 : W := 0xbc78000000000028500000000000
def v879 : W := 0xbc78ffffe7f8ff3870efb6c6d8dd
def v880 : W := 0xbc78e71fe7f8c7fcf9ef37c6d8c5
def v881 : W := 0xbc78e71fe7f8c7fcf0ef36eef8cd
def v882 : W := 0xbc78e71fe7f8c7f879ef17eed9cd
def v883 : W := 0xbc78e71fe7f8c7fcf9c716eef9c5
def v884 : W := 0xbc78e71fffffc73a70c716fffbc5
def v885 : W := 0xbc78e71fffffff3870c716eeddef
def v886 : W := 0xbc78ffff00000038547b7b000000
def v887 : W := 0xbc78ffffe7f8c73874ff7fc6d8c5
def v888 : W := 0xbc7fe71f000000395f535b000000
def v889 : W := 0xbc7fe71fe7ffc7387dd71fc6dde7
def v890 : W := 0xbc7fe71fe7f8c7397fd75fc6d8c5
def v891 : W := 0xbf80e7e0e7e0c01680c5a095a0d0
def v892 : W := 0xbf80e7e0e7e000d680eda0bda0d8
def v893 : W := 0xbfb80000e7e000effb00007b7b00
def v894 : W := 0xbff80000e7f8002ff20000537a00
def v895 : W := 0xbff8e71fe7f8c73ff2c716d7fac5
def v896 : W := 0xc038f807f800f8c029a805e80949
def v897 : W := 0xbff8e7ffe7f8c73ef0c7b6d7f8d5
def v898 : W := 0xc000f800000000c0002800000000
def v899 : W := 0xc0000000f80000c0000000280000
def v900 : W := 0xc000f800ffe0f8c200ac80bda0d8
def v901 : W := 0xc000f800f81fffc020a804e80d6b
def v902 : W := 0xc000ffe0f800f8d000eda0ac80d8
def v903 : W := 0xc000f81ff800ffc004b80da8046b
def v904 : W := 0xc007f800f807f8c00db809a8056a
def v905 : W := 0xc07f0000000000c0090000000000
def v906 : W := 0xc047f818f81fffc004b808a8046a
def v907 : W := 0xc03ff807f80738c02db80de80d6b
def v908 : W := 0xc078f81ff818ffc020a804e80849
def v909 : W := 0xc07f0000ffff00c22900007b7b00
def v910 : W := 0xc07f0000f81f00e97b00006a5b00
def v911 : W := 0xc07f0000f81fffc0298004e80d6b
def v912 : W := 0xc07f1800f81f38c02d3809680d2a
def v913 : W := 0xc07f001ff81f07c02d100d680d23
def v914 : W := 0xc07f1818f81fffc02d1008680d22
def v915 : W := 0xc07ff81fe018c7c02db80dc00841
def v916 : W := 0xc07ff81f000000e95f3a5b000000
def v917 : W := 0xc07ff800f81ff8c029a800e80948
def v918 : W := 0xc07ff81f001f07c02d380d400d23
def v919 : W := 0xc07ff81f0000ffc00db80d80046b
def v920 : W := 0xc07ff81fe00000c02db80de80949
def v921 : W := 0xc07ff81ff81fffe87dba1fea5d6f
def v922 : W := 0xc07ff81ff81f00c02d3809680900
def v923 : W := 0xc07ff81ff800f8c00db809a80048
def v924 : W := 0xc07ff81ff81fffe16fba5dea1f6f
def v925 : W := 0xc07ff81fffffffc02dbc0deeddef
def v926 : W := 0xc07ff81ff81fffe97fba5fe80d6b
def v927 : W := 0xc07ff81ff81fffe97fb80dea5f6b
def v928 : W := 0xc07ff81fffffffc22db80dfb7f6b
def v929 : W := 0xc3fff8fff81fffc32fb8cdf90f7b
def v930 : W := 0xc380f8e0f800f8c680a8a0b92058
def v931 : W := 0xc07ffffff81fffd02dfb7fe80d6b
def v932 : W := 0xc07ffffff81fffc02dbeddec0dff
def v933 : W := 0xc3ff0000f81f00c7ab0000792b00
def v934 : W := 0xc3fff8ff000000c58f3869000000
def v935 : W := 0xdc7f0000f8ff00ccb90000686900
def v936 : W := 0xc3fff8fff81fffc5afb86de80d6b
def v937 : W := 0xdc00f800f8e0f8d480e920a8a048
def v938 : W := 0xdc7ff81f000000dc9d792b000000
def v939 : W := 0xdc7ff81ff8ffffccbdb80de86d6b
def v940 : W := 0xe3ff0000ff1f00e36b00007b1b00
def v941 : W := 0xdfbff8e7000000dd9f796b000000
def v942 : W := 0xdf80f8e0f8e038d680e9a0b9a058
def v943 : W := 0xdc7ff81ff8ffffd83df90fe8cd6b
def v944 : W := 0xdfbf0000f8e700cfbb0000796b00
def v945 : W := 0xe380ffe0ff00f8c200ac80bd00d8
def v946 : W := 0xe07fff1fff1fffe06dbe1dee1def
def v947 : W := 0xe3c7fff8ff1fffe346bed8bf16fe
def v948 : W := 0xe3fff81fff1fffe36fb80dfb1f6b
def v949 : W := 0xe3ff1ff8ff1fffe36f16d87f1fb6
def v950 : W := 0xc07fffff000000d00d7b7b000000
def v951 : W := 0xc07fe007f81f00c029a805e80949
def v952 : W := 0xbc78e71fe7f80038704312425800
def v953 : W := 0xff800000000000c4800000000000
def v954 : W := 0xfc78ff1ffff8fff870ef16eed8cd
def v955 : W := 0xfc00ff00ffe0f8d000ed00ac80c8
def v956 : W := 0xfc7fff1ff81ffff87dfb1fe80d6b
def v957 : W := 0xfc7fff1f000000f85d7b1b000000
def v958 : W := 0xfc7fff1fe7f8c7f87dff1fc6d8c5
def v959 : W := 0xff800000ffff00c6a000007b7b00
def v960 : W := 0xff800000ffe000efd200003b7200
def v961 : W := 0xff800000ffe0f8c6808480bda0d8
def v962 : W := 0xff8007e0ffe000d68045a03da090
def v963 : W := 0xff80e000ffe000d680e920b9a048
def v964 : W := 0xff80e700ffe0c0d680c500bda0c0
def v965 : W := 0xff80ffe007e000d6806da015a090
def v966 : W := 0xff80ffe0000000fdd26b72000000
def v967 : W := 0xff80ffe00000f8d480eda08480d8
def v968 : W := 0xff80ffe0e7e0c0d480ed208480c0
def v969 : W := 0xff80ffe01f00f8d6806da0150090
def v970 : W := 0xff80ffe0180038d68069a0392018
def v971 : W := 0xff80ffe0e0e000d480e920a8a048
def v972 : W := 0xff80ffe0ffe000d6806920392000
def v973 : W := 0xff80ffe0f800f8d480e920a80048
def v974 : W := 0xff80ffe0fffff8d6a0eda0fffbd8
def v975 : W := 0xff80ffe0ffe0f8fed0efb2bff0dc
def v976 : W := 0xff80ffe0ffe0f8f7c2eff0bfb2dc
def v977 : W := 0xff80ffe0ffe0f8ffd2eff2bda0d8
def v978 : W := 0xff80ffe0ffe0f8ffd2eda0bff2d8
def v979 : W := 0xff80ffff000000d4847b7b000000
def v980 : W := 0xff80ffe0ffffffd680eda0bfb6fe
def v981 : W := 0xff80ffffffe0ffd680efb6bda0dd
def v982 : W := 0xff80ffffffe0f8d684fffbbda0d8
def v983 : W := 0xff80f800ffe0f8c680a800b92048
def v984 : W := 0xffb8ffe0ffe0f8deb9eda0fde9d8
def v985 : W := 0xff87ffe0000000d58f7969000000
def v986 : W := 0xff87ffe0ffe0f8d78ffde9bda0d8
def v987 : W := 0xff87ffe0ffe7f8d786fde8bda6fa
def v988 : W := 0xffb80000ffe000ceb90000796900
def v989 : W := 0xffc0fff8fff8fff6c0efb0bfb0dc
def v990 : W := 0xffb8ffe7ffe0f8deb0eda6fde8d9
def v991 : W := 0xffc7fff8000000f5c67b78000000
def v992 : W := 0xffc7fff8ffe0f8f7c6fff8bda0d8
def v993 : W := 0xffc7fff81f1ffff7c67ff81716b6
def v994 : W := 0xfff8ffe0fff8f8fef0eda0fff8d8
def v995 : W := 0xfff80000fff800eef000007b7800
def v996 : W := 0xfff8e71ffff8c7fef0c716fff8c5
def v997 : W := 0xffff0000ffe000efdb0000392000
def v998 : W := 0xffff00001f1f00efdb0000131200
def v999 : W := 0xffff000007e000efdb0000137200
def v1000 : W := 0xffff0000001f00edfb0000425b00
def v1001 : W := 0xffff0000180700efdb0000392300
def v1002 : W := 0xffff0000e7f800edfb0000425800
def v1003 : W := 0xffff0000e0e000edfb0000686900
def v1004 : W := 0xffff0000f81f00edfb0000680900
def v1005 : W := 0xffff0000ffffc7effb8404fffbc5
def v1006 : W := 0xffff0000ffffffeffb04807f7fb6
def v1007 : W := 0xffff0000fffff8effb8480fffbd8
def v1008 : W := 0xffff0000ffffffeffb8004fb7f6b
def v1009 : W := 0xffff001fffff00efff125b7b7b00
def v1010 : W := 0xffff001f000000eddf125b000000
def v1011 : W := 0xffff1ff8ffff00efff12587b7b00
def v1012 : W := 0xffff1818ffffffefff10087b7f22
def v1013 : W := 0xffff07e0ffff00effb06d07f7b94
def v1014 : W := 0xffff0718ffffc7effb06107f7b84
def v1015 : W := 0xffff0700ffff00fffb47127ffb84
def v1016 : W := 0xffff07e0000000fddb4372000000
def v1017 : W := 0xffff07e0ffff00fffb45a07ffb90
def v1018 : W := 0xffff07e0ffff00fffb43727b7b00
def v1019 : W := 0xffff18e0ffff38efff10c87b7f32
def v1020 : W := 0xffff18e0ffff00efff38697b7b00
def v1021 : W := 0xffff18e0000000eddf3869000000
def v1022 : W := 0xffff1ff8000000eddf1258000000
def v1023 : W := 0xffff1ff81f1fffefdf16d81716b6
def v1024 : W := 0xffffe007000000fddb6923000000
def v1025 : W := 0xffffe000ffff00fffbe920fbfb48
def v1026 : W := 0xffffe007ffff00fffb69237b7b00
def v1027 : W := 0xffffe007ffff00effba805fb7b49
def v1028 : W := 0xffffe007ffff00fffbc106fbfb41
def v1029 : W := 0xffffe71fffff00fffb43127b7b00
def v1030 : W := 0xffffe71f000000fddb4312000000
def v1031 : W := 0xffffe700ffffc0fffbc500fffbc0
def v1032 : W := 0xffffe71fe7f8c7fdfbc716c6d8c5
def v1033 : W := 0xfffff800fffff8effba800fb7b48
def v1034 : W := 0xffffffe0ffff00fffb69207b7b00
def v1035 : W := 0xfffff81fffff00efff38097b7b00
def v1036 : W := 0xfffff81ff81fffedffb80de80d6b
def v1037 : W := 0xffffffe0000000fddb6920000000
def v1038 : W := 0xffffff1fffffffffffff1fffffef
def v1039 : W := 0xffffffe0ffe0f8ffdbeda0bda0d8
def v1040 : W := 0xfffffff8fffffffffffff8fffffe
def v1041 : W := 0xffffffff001807fdff7b7f425805
def v1042 : W := 0xffffffff0000c7fddfff7f8480c5
def v1043 : W := 0xffffffff0000fffddf7ffb0404b6
def v1044 : W := 0xffffffff0000f8fddffffb8480d8
def v1045 : W := 0xffffffff0000fffddffb7f80046b
def v1046 : W := 0xffffffff001f00fdff7b7b425b00
def v1047 : W := 0xffffffff001f07fdff7b7f400d23
def v1048 : W := 0xffffffff07e000fddf7f7b06d084
def v1049 : W := 0xffffffff0718c7fddf7f7b061084
def v1050 : W := 0xffffffff07e000ffdf7b7b137200
def v1051 : W := 0xfffff81f000000eddf3809000000
def v1052 : W := 0xffffffffe7f800fdff7b7b425800
def v1053 : W := 0xffffffff180738ffdf7bfb110632
def v1054 : W := 0xffffffff180700ffdf7b7b392300
def v1055 : W := 0xffffffff180038ffdf7bfb392018
def v1056 : W := 0xffffffff1f00f8ffdf7ffb150090
def v1057 : W := 0xffffffff1f1f00ffdf7b7b131200
def v1058 : W := 0xffffffffe0e000fddffb7ba8a048
def v1059 : W := 0xffffffffe018c7fdfffb7fc00841
def v1060 : W := 0xffffffffe0e000fdfffb7fc0c841
def v1061 : W := 0xffffffffe0e000fdff7b7b686900
def v1062 : W := 0xffffffffe7e0c0fddfff7b8480c0
def v1063 : W := 0xffffffffffe000ffdf7b7b392000
def v1064 : W := 0xfffffffff81f00fdff7b7b680900
def v1065 : W := 0xfffffffff800f8fddffb7ba80048
def v1066 : W := 0xffffffffff1fffffffffffff1fff
def v1067 : W := 0xfffffffffff8fffffffffffff8dd
def v1068 : W := 0xfffffffffffff8fffffffbfffbd8
def v1069 : W := 0xffffffffffffc7ffffff7ffffbc5
def v1070 : W := 0xfffffffffffffffffbefb6fffbdd
def v1071 : W := 0xfffffffffffffffdffff7feeddef
def v1072 : W := 0xfffffffffffffff7effffdffbfff
def v1073 : W := 0xffffffffffffffefffbeddff7fff
def v1074 : W := 0xfffffffffffffffb7fffdfffdfff
def v1075 : W := 0xffffffffffffffffdffffbbfb6fe
def v1076 : W := 0xfffffffffffffffefdffbffffdff
def v1077 : W := 0xfffffffffffffffff6fffefffeff
def v1078 : W := 0xfffffffffffffffffffdadfffffb
def v1079 : W := 0xffffffffffffffffffd7defffff7
def v1080 : W := 0xffffffffffffffffff7ffb7f7fb6
def v1081 : W := 0xfffffffffffffffffffb7ffb7f6b
def v1082 : W := 0xfffffffffffffffffffffffdadfb
def v1083 : W := 0xffffffffffffffffffffffd7def7
def v1084 : W := 0xffffffff07e000ffdf7ffb15a090
def v1085 : W := 0xffff001fffff07efff100d7b7f23

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_4l : BinaryTree (List W) := (.node [v6,v7,v0,v3,v5] (.node [v8,v9,v1,v2,v5] (.node [v10,v0,v11,v3,v5] (.node [v12,v13,v0,v2,v4] (.node [v14,v15,v1,v3,v4] (.node [v16,v15,v1,v3,v4] .nil .nil) .nil) (.node [v17,v18,v0,v1,v4] (.node [v19,v2,v20,v3,v4] .nil .nil) .nil)) (.node [v21,v18,v0,v1,v5] (.node [v22,v2,v20,v3,v5] (.node [v23,v24,v1,v2,v5] .nil .nil) .nil) (.node [v25,v0,v1,v2,v3] .nil .nil))) (.node [v26,v27,v1,v3,v4] (.node [v28,v0,v1,v2,v5] (.node [v29,v0,v1,v2,v4] (.node [v30,v2,v20,v4,v5] .nil .nil) .nil) (.node [v31,v32,v33,v4,v5] .nil .nil)) (.node [v34,v0,v1,v3,v4] (.node [v34,v35,v1,v3,v4] (.node [v36,v20,v3,v4,v5] .nil .nil) .nil) (.node [v34,v37,v1,v3,v4] .nil .nil)))) (.node [v38,v39,v1,v3,v4] (.node [v18,v0,v40,v4,v5] (.node [v18,v41,v0,v4,v5] (.node [v6,v0,v1,v3,v5] (.node [v6,v0,v42,v3,v5] .nil .nil) .nil) (.node [v18,v43,v1,v4,v5] .nil .nil)) (.node [v18,v0,v1,v4,v5] (.node [v18,v0,v1,v4,v44] (.node [v18,v0,v1,v45,v5] .nil .nil) .nil) (.node [v18,v46,v1,v4,v5] .nil .nil))) (.node [v47,v0,v2,v3,v4] (.node [v38,v1,v48,v3,v4] (.node [v38,v1,v49,v3,v4] (.node [v38,v1,v50,v3,v4] .nil .nil) .nil) (.node [v38,v1,v51,v3,v4] .nil .nil)) (.node [v13,v0,v52,v2,v5] (.node [v13,v0,v53,v2,v5] (.node [v54,v0,v2,v3,v5] .nil .nil) .nil) (.node [v13,v0,v2,v55,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by decide +kernel
def tree_4r : BinaryTree (List W) := (.node [v0,v1,v2,v56,v5] (.node [v35,v1,v57,v3,v4] (.node [v58,v1,v3,v4,v5] (.node [v13,v0,v2,v59,v5] (.node [v13,v0,v2,v60,v5] (.node [v13,v0,v2,v4,v5] .nil .nil) .nil) (.node [v13,v0,v2,v61,v5] .nil .nil)) (.node [v62,v1,v63,v3,v4] (.node [v64,v1,v63,v3,v4] (.node [v64,v1,v65,v3,v4] .nil .nil) .nil) (.node [v66,v1,v57,v3,v4] .nil .nil))) (.node [v0,v11,v67,v3,v5] (.node [v43,v40,v68,v4,v5] (.node [v35,v1,v63,v3,v4] (.node [v35,v1,v69,v3,v4] .nil .nil) .nil) (.node [v0,v11,v70,v3,v4] .nil .nil)) (.node [v0,v71,v2,v3,v5] (.node [v0,v11,v3,v4,v72] (.node [v0,v11,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v73,v3,v4] .nil .nil)))) (.node [v39,v15,v1,v3,v4] (.node [v27,v1,v2,v3,v4] (.node [v9,v1,v2,v3,v5] (.node [v9,v1,v2,v74,v5] (.node [v75,v1,v2,v3,v4] .nil .nil) .nil) (.node [v27,v1,v63,v3,v4] .nil .nil)) (.node [v24,v1,v2,v4,v5] (.node [v24,v1,v2,v76,v5] (.node [v24,v1,v2,v77,v4] .nil .nil) .nil) (.node [v24,v1,v2,v4,v78] .nil .nil))) (.node [v32,v20,v3,v4,v5] (.node [v15,v1,v3,v4,v5] (.node [v15,v1,v48,v3,v4] (.node [v15,v1,v79,v3,v4] .nil .nil) .nil) (.node [v15,v1,v3,v4,v80] .nil .nil)) (.node [v2,v20,v3,v4,v81] (.node [v2,v20,v3,v82,v5] (.node [v2,v20,v33,v4,v5] .nil .nil) .nil) (.node [v2,v20,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by decide +kernel
def tree_4 : BinaryTree (List W) := .node [v13,v0,v2,v83,v4] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5llll : BinaryTree (List W) := (.node [v14,v0,v1,v2,v3,v4] (.node [v84,v0,v85,v2,v3,v4] (.node [v86,v27,v1,v2,v3,v4] (.node [v86,v87,v1,v2,v3,v4] (.node [v86,v0,v1,v63,v3,v4] (.node [v88,v0,v1,v57,v3,v4] .nil .nil) .nil) (.node [v86,v89,v1,v2,v3,v4] (.node [v86,v90,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v84,v91,v0,v2,v3,v4] (.node [v84,v92,v0,v2,v3,v4] (.node [v93,v64,v1,v2,v3,v4] .nil .nil) .nil) (.node [v84,v35,v1,v2,v3,v4] (.node [v84,v47,v0,v2,v3,v4] .nil .nil) .nil))) (.node [v94,v35,v1,v2,v3,v4] (.node [v95,v0,v1,v2,v3,v4] (.node [v96,v0,v1,v2,v3,v4] (.node [v84,v0,v97,v2,v3,v4] .nil .nil) .nil) (.node [v94,v34,v0,v1,v3,v4] (.node [v94,v98,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v99,v0,v1,v2,v3,v4] (.node [v94,v0,v1,v100,v3,v4] (.node [v94,v0,v1,v101,v3,v4] .nil .nil) .nil) (.node [v14,v38,v1,v102,v3,v4] (.node [v103,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v12,v0,v1,v2,v3,v4] (.node [v104,v0,v1,v2,v105,v4] (.node [v104,v29,v0,v1,v2,v4] (.node [v104,v106,v0,v1,v2,v4] (.node [v104,v107,v0,v1,v2,v4] .nil .nil) .nil) (.node [v104,v0,v1,v2,v108,v4] (.node [v104,v0,v1,v63,v3,v4] .nil .nil) .nil)) (.node [v109,v0,v1,v2,v3,v4] (.node [v110,v0,v1,v2,v3,v4] (.node [v111,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v12,v0,v112,v2,v113,v4] (.node [v114,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v19,v36,v0,v1,v3,v4] (.node [v19,v22,v0,v1,v2,v3] (.node [v115,v25,v0,v1,v2,v3] (.node [v115,v116,v0,v1,v2,v3] .nil .nil) .nil) (.node [v19,v31,v2,v3,v4,v117] (.node [v19,v30,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v19,v0,v1,v2,v3,v82] (.node [v19,v0,v1,v2,v33,v4] (.node [v19,v0,v1,v32,v3,v4] .nil .nil) .nil) (.node [v17,v21,v0,v1,v2,v3] (.node [v19,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by decide +kernel
def tree_5lllr : BinaryTree (List W) := (.node [v118,v54,v0,v2,v3,v5] (.node [v119,v0,v1,v2,v3,v4] (.node [v17,v46,v1,v2,v3,v4] (.node [v17,v0,v1,v68,v4,v120] (.node [v17,v0,v40,v2,v3,v4] (.node [v17,v43,v1,v2,v3,v4] .nil .nil) .nil) (.node [v17,v0,v1,v2,v3,v4] (.node [v17,v0,v1,v2,v3,v45] .nil .nil) .nil)) (.node [v121,v0,v1,v2,v3,v4] (.node [v122,v0,v1,v2,v3,v4] (.node [v123,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v124,v0,v1,v2,v3,v4] (.node [v125,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v126,v127,v1,v2,v3,v5] (.node [v128,v0,v1,v2,v129,v5] (.node [v130,v0,v1,v2,v3,v4] (.node [v131,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v126,v0,v1,v2,v74,v5] (.node [v132,v0,v133,v2,v3,v5] .nil .nil) .nil)) (.node [v126,v9,v1,v2,v3,v5] (.node [v126,v134,v1,v2,v3,v5] (.node [v126,v135,v1,v2,v3,v5] .nil .nil) .nil) (.node [v118,v136,v0,v2,v3,v5] (.node [v118,v137,v0,v2,v3,v5] .nil .nil) .nil)))) (.node [v10,v0,v138,v139,v3,v5] (.node [v140,v6,v0,v1,v3,v5] (.node [v141,v0,v1,v2,v3,v5] (.node [v118,v0,v142,v2,v3,v5] (.node [v118,v0,v143,v2,v3,v5] .nil .nil) .nil) (.node [v140,v144,v0,v1,v3,v5] (.node [v145,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v140,v0,v1,v146,v3,v5] (.node [v140,v0,v1,v147,v3,v5] (.node [v140,v0,v42,v2,v3,v5] .nil .nil) .nil) (.node [v148,v0,v1,v2,v3,v5] (.node [v149,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v150,v0,v1,v2,v151,v5] (.node [v150,v152,v0,v1,v2,v5] (.node [v150,v153,v0,v1,v2,v5] (.node [v10,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v150,v0,v1,v2,v154,v5] (.node [v150,v28,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v155,v0,v1,v2,v3,v5] (.node [v156,v0,v1,v2,v3,v5] (.node [v157,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v158,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v17,v41,v0,v2,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := (.node [v159,v0,v1,v2,v3,v5] (.node [v21,v0,v40,v2,v3,v5] (.node [v22,v0,v1,v32,v3,v5] (.node [v22,v30,v0,v1,v2,v5] (.node [v116,v25,v0,v1,v2,v3] (.node [v23,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v22,v36,v0,v1,v3,v5] (.node [v22,v31,v2,v3,v5,v117] .nil .nil) .nil)) (.node [v22,v0,v1,v2,v3,v5] (.node [v22,v0,v1,v2,v3,v81] (.node [v22,v0,v1,v2,v33,v5] .nil .nil) .nil) (.node [v21,v43,v1,v2,v3,v5] (.node [v21,v41,v0,v2,v3,v5] .nil .nil) .nil))) (.node [v160,v0,v1,v2,v3,v5] (.node [v21,v0,v1,v2,v3,v5] (.node [v21,v0,v1,v2,v3,v44] (.node [v21,v0,v1,v68,v5,v120] .nil .nil) .nil) (.node [v161,v0,v1,v2,v3,v5] (.node [v21,v46,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v162,v0,v1,v2,v3,v5] (.node [v163,v0,v1,v2,v3,v5] (.node [v164,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v165,v0,v1,v2,v3,v5] (.node [v166,v0,v1,v2,v3,v5] .nil .nil) .nil)))) (.node [v167,v168,v1,v2,v4,v78] (.node [v167,v0,v1,v2,v55,v5] (.node [v25,v0,v1,v2,v3,v4] (.node [v25,v0,v1,v2,v3,v169] (.node [v25,v0,v1,v2,v3] .nil .nil) .nil) (.node [v25,v0,v1,v2,v3,v170] (.node [v25,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v167,v171,v1,v2,v4,v5] (.node [v167,v172,v1,v2,v4,v5] (.node [v167,v0,v1,v2,v76,v5] .nil .nil) .nil) (.node [v167,v168,v1,v2,v4,v5] (.node [v167,v168,v1,v2,v77,v4] .nil .nil) .nil))) (.node [v173,v174,v0,v2,v60,v5] (.node [v173,v174,v0,v52,v2,v5] (.node [v175,v89,v1,v2,v3,v4] (.node [v167,v24,v1,v2,v4,v5] .nil .nil) .nil) (.node [v173,v174,v0,v2,v4,v5] (.node [v173,v174,v0,v2,v55,v5] .nil .nil) .nil)) (.node [v173,v0,v176,v2,v4,v5] (.node [v173,v13,v0,v2,v4,v5] (.node [v173,v174,v0,v2,v59,v5] .nil .nil) .nil) (.node [v177,v137,v0,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by decide +kernel
def tree_5llrr : BinaryTree (List W) := (.node [v29,v0,v1,v2,v4] (.node [v30,v0,v1,v2,v82,v5] (.node [v107,v29,v0,v1,v2,v4] (.node [v178,v0,v1,v2,v4,v5] (.node [v153,v0,v1,v2,v179,v5] (.node [v153,v180,v0,v1,v2,v5] .nil .nil) .nil) (.node [v8,v0,v1,v2,v4,v5] (.node [v8,v181,v1,v2,v182,v5] .nil .nil) .nil)) (.node [v30,v31,v2,v4,v5,v117] (.node [v183,v18,v0,v1,v4,v5] (.node [v183,v184,v0,v1,v4,v5] .nil .nil) .nil) (.node [v30,v0,v1,v32,v4,v5] (.node [v30,v36,v0,v1,v4,v5] .nil .nil) .nil))) (.node [v185,v0,v1,v2,v4,v5] (.node [v186,v0,v1,v2,v4,v5] (.node [v30,v0,v1,v2,v4,v5] (.node [v30,v0,v1,v2,v4,v81] .nil .nil) .nil) (.node [v187,v0,v1,v2,v4,v5] (.node [v188,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v189,v0,v1,v2,v4,v5] (.node [v190,v0,v1,v2,v4,v5] (.node [v191,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v29,v0,v1,v2,v3,v4] (.node [v29,v0,v1,v2,v192,v4] .nil .nil) .nil)))) (.node [v31,v32,v3,v4,v5,v117] (.node [v28,v0,v1,v2,v3,v5] (.node [v193,v0,v1,v2,v3,v5] (.node [v29,v0,v1,v2,v4,v194] (.node [v29,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v28,v0,v1,v2,v129,v5] (.node [v195,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v28,v0,v1,v2,v5] (.node [v28,v0,v1,v2,v196,v5] (.node [v28,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v31,v36,v3,v4,v5,v117] (.node [v197,v38,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v198,v0,v1,v48,v3,v4] (.node [v31,v2,v3,v82,v5,v117] (.node [v31,v2,v33,v4,v5,v117] (.node [v31,v2,v20,v3,v4,v5] .nil .nil) .nil) (.node [v31,v2,v3,v4,v5,v117] (.node [v31,v2,v3,v4,v81,v117] .nil .nil) .nil)) (.node [v198,v199,v1,v3,v4,v5] (.node [v198,v200,v1,v3,v4,v5] (.node [v198,v201,v1,v3,v4,v5] .nil .nil) .nil) (.node [v198,v15,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v153,v28,v0,v1,v2,v5] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v23,v202,v1,v2,v203,v5] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := (.node [v204,v0,v1,v3,v4,v5] (.node [v98,v0,v1,v3,v4,v205] (.node [v98,v34,v0,v1,v3,v4] (.node [v206,v0,v11,v3,v4,v5] (.node [v206,v207,v0,v3,v4,v72] (.node [v206,v207,v0,v3,v4,v5] .nil .nil) .nil) (.node [v144,v6,v0,v1,v3,v5] (.node [v206,v0,v208,v3,v4,v5] .nil .nil) .nil)) (.node [v98,v209,v0,v1,v3,v4] (.node [v98,v38,v89,v1,v3,v4] (.node [v98,v210,v0,v1,v3,v4] .nil .nil) .nil) (.node [v98,v0,v1,v63,v3,v4] (.node [v98,v35,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v36,v0,v1,v33,v4,v5] (.node [v26,v64,v1,v3,v4,v211] (.node [v212,v0,v1,v3,v4,v5] (.node [v98,v0,v1,v3,v4,v80] .nil .nil) .nil) (.node [v184,v18,v0,v1,v4,v5] (.node [v26,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v36,v0,v1,v3,v4,v5] (.node [v36,v0,v1,v3,v4,v81] (.node [v36,v0,v1,v3,v82,v5] .nil .nil) .nil) (.node [v213,v0,v1,v3,v4,v5] (.node [v214,v0,v1,v3,v4,v5] .nil .nil) .nil)))) (.node [v6,v0,v1,v3,v215,v5] (.node [v34,v0,v1,v3,v4] (.node [v216,v0,v1,v3,v4,v5] (.node [v217,v0,v1,v3,v4,v5] (.node [v218,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v34,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v57,v3,v4] .nil .nil) .nil)) (.node [v6,v0,v1,v219,v3,v5] (.node [v34,v0,v1,v3,v4,v220] (.node [v34,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v6,v0,v1,v3,v4,v5] (.node [v6,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v18,v0,v1,v3,v4,v5] (.node [v221,v0,v1,v2,v3,v5] (.node [v222,v0,v1,v2,v4,v5] (.node [v6,v0,v1,v3,v5] .nil .nil) .nil) (.node [v18,v0,v1,v2,v4,v5] (.node [v18,v0,v1,v68,v4,v5] .nil .nil) .nil)) (.node [v223,v0,v1,v2,v3,v4] (.node [v18,v0,v1,v4,v5,v120] (.node [v18,v0,v1,v4,v5] .nil .nil) .nil) (.node [v207,v0,v52,v2,v3,v5] (.node [v207,v0,v11,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by decide +kernel
def tree_5lrlr : BinaryTree (List W) := (.node [v224,v0,v2,v3,v4,v5] (.node [v38,v1,v225,v3,v4,v5] (.node [v38,v1,v79,v102,v3,v4] (.node [v38,v64,v1,v57,v3,v4] (.node [v207,v0,v226,v3,v4,v5] (.node [v207,v0,v227,v3,v4,v5] .nil .nil) .nil) (.node [v38,v15,v1,v3,v4,v5] (.node [v38,v0,v1,v48,v3,v4] .nil .nil) .nil)) (.node [v38,v1,v48,v3,v4] (.node [v38,v1,v48,v102,v3,v4] (.node [v38,v1,v2,v48,v3,v4] .nil .nil) .nil) (.node [v38,v1,v228,v3,v4,v5] (.node [v38,v1,v48,v3,v4,v5] .nil .nil) .nil))) (.node [v229,v0,v1,v3,v4,v5] (.node [v38,v1,v102,v3,v4,v5] (.node [v38,v1,v230,v3,v4,v5] (.node [v38,v1,v231,v3,v4,v5] .nil .nil) .nil) (.node [v232,v89,v1,v2,v3,v4] (.node [v38,v1,v102,v3,v4,v80] .nil .nil) .nil)) (.node [v174,v0,v2,v233,v4,v5] (.node [v174,v13,v0,v2,v4,v5] (.node [v234,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v137,v0,v2,v3,v235,v5] (.node [v137,v54,v0,v2,v3,v5] .nil .nil) .nil)))) (.node [v236,v0,v2,v3,v4,v5] (.node [v41,v43,v2,v3,v4,v5] (.node [v92,v47,v0,v2,v3,v4] (.node [v7,v0,v2,v3,v4,v5] (.node [v7,v0,v219,v3,v215,v5] .nil .nil) .nil) (.node [v237,v2,v20,v3,v4,v5] (.node [v237,v238,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v41,v0,v2,v3,v4,v44] (.node [v41,v0,v2,v3,v45,v5] (.node [v41,v0,v68,v4,v5,v120] .nil .nil) .nil) (.node [v41,v46,v2,v3,v4,v5] (.node [v41,v0,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v239,v0,v2,v3,v4,v5] (.node [v240,v0,v2,v3,v4,v5] (.node [v241,v0,v2,v3,v4,v5] (.node [v242,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v243,v0,v2,v3,v4,v5] (.node [v244,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v47,v0,v2,v3,v4] (.node [v47,v0,v1,v2,v3,v4] (.node [v47,v0,v245,v2,v3,v4] .nil .nil) .nil) (.node [v47,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v207,v0,v2,v67,v3,v5] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := (.node [v246,v1,v2,v3,v4,v5] (.node [v13,v0,v2,v3,v4,v5] (.node [v54,v0,v2,v3,v5] (.node [v54,v0,v1,v2,v3,v5] (.node [v54,v0,v133,v2,v3,v5] (.node [v247,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v54,v0,v2,v3,v248,v5] (.node [v54,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v249,v1,v2,v3,v4,v5] (.node [v250,v1,v2,v3,v4,v5] (.node [v251,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v4,v5] (.node [v13,v0,v112,v2,v4,v5] .nil .nil) .nil))) (.node [v202,v24,v1,v2,v4,v5] (.node [v252,v0,v1,v2,v3,v4] (.node [v13,v0,v2,v4,v5] (.node [v13,v0,v2,v113,v4,v5] .nil .nil) .nil) (.node [v202,v0,v1,v2,v76,v5] (.node [v202,v0,v1,v2,v55,v5] .nil .nil) .nil)) (.node [v202,v1,v2,v253,v4,v5] (.node [v202,v1,v2,v254,v4,v5] (.node [v202,v1,v2,v76,v203,v5] .nil .nil) .nil) (.node [v202,v1,v2,v203,v4,v5] (.node [v202,v1,v2,v255,v4,v5] .nil .nil) .nil)))) (.node [v64,v1,v63,v2,v3,v4] (.node [v181,v1,v2,v3,v256,v5] (.node [v181,v9,v1,v2,v3,v5] (.node [v181,v0,v1,v2,v74,v5] (.node [v257,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v181,v1,v2,v3,v254,v5] (.node [v181,v1,v2,v74,v182,v5] .nil .nil) .nil)) (.node [v258,v1,v2,v3,v4,v5] (.node [v259,v0,v1,v2,v129,v5] (.node [v181,v1,v2,v3,v182,v5] .nil .nil) .nil) (.node [v64,v27,v1,v2,v3,v4] (.node [v64,v0,v1,v63,v3,v4] .nil .nil) .nil))) (.node [v64,v1,v2,v3,v4,v260] (.node [v64,v1,v63,v3,v4,v211] (.node [v64,v1,v63,v3,v4,v5] (.node [v64,v1,v63,v3,v4] .nil .nil) .nil) (.node [v64,v1,v2,v3,v4,v80] (.node [v64,v1,v2,v228,v3,v4] .nil .nil) .nil)) (.node [v66,v1,v2,v3,v4,v5] (.node [v62,v1,v2,v3,v4,v211] (.node [v64,v1,v2,v3,v4,v211] .nil .nil) .nil) (.node [v35,v0,v1,v57,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by decide +kernel
def tree_5lrrr : BinaryTree (List W) := (.node [v261,v1,v2,v3,v4,v5] (.node [v43,v40,v2,v3,v4,v5] (.node [v35,v1,v2,v3,v4,v5] (.node [v35,v1,v57,v3,v4] (.node [v35,v1,v57,v2,v3,v4] (.node [v35,v245,v1,v2,v3,v4] .nil .nil) .nil) (.node [v35,v1,v57,v3,v4,v220] (.node [v35,v1,v57,v3,v4,v5] .nil .nil) .nil)) (.node [v262,v1,v2,v3,v4,v5] (.node [v35,v1,v2,v3,v4,v211] (.node [v35,v1,v2,v3,v4,v80] .nil .nil) .nil) (.node [v263,v1,v2,v3,v4,v5] (.node [v264,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v265,v1,v2,v3,v4,v5] (.node [v43,v1,v2,v3,v4,v44] (.node [v43,v1,v2,v3,v45,v5] (.node [v43,v1,v68,v4,v5,v120] .nil .nil) .nil) (.node [v266,v1,v2,v3,v4,v5] (.node [v43,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v267,v1,v2,v3,v4,v5] (.node [v268,v1,v2,v3,v4,v5] (.node [v269,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v270,v1,v2,v3,v4,v5] (.node [v271,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v272,v1,v2,v3,v5] (.node [v0,v11,v2,v3,v4,v5] (.node [v0,v273,v1,v2,v3,v4] (.node [v0,v274,v1,v2,v3,v4] (.node [v275,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v11,v1,v3,v4,v5] (.node [v0,v11,v138,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v276,v1,v2,v4,v5] (.node [v0,v11,v3,v4,v5] (.node [v0,v11,v139,v3,v4,v5] .nil .nil) .nil) (.node [v0,v277,v1,v2,v3,v5] (.node [v0,v278,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v0,v138,v279,v3,v4,v5] (.node [v0,v138,v67,v139,v3,v5] (.node [v0,v138,v2,v67,v3,v5] (.node [v0,v138,v52,v2,v3,v5] .nil .nil) .nil) (.node [v0,v138,v280,v3,v4,v5] (.node [v0,v138,v281,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v282,v1,v3,v4,v5] (.node [v0,v283,v1,v3,v4,v5] (.node [v0,v138,v139,v3,v4,v5] .nil .nil) .nil) (.node [v0,v9,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v35,v89,v1,v2,v3,v4] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v47,v0,v2,v3,v4,v284] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v206,v207,v0,v70,v3,v4] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := (.node [v0,v42,v2,v3,v4,v5] (.node [v0,v285,v2,v3,v4,v5] (.node [v0,v15,v1,v3,v4,v5] (.node [v0,v286,v2,v3,v4,v5] (.node [v0,v24,v1,v2,v4,v5] (.node [v0,v287,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v288,v1,v2,v3,v5] (.node [v0,v289,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v112,v2,v290,v4,v5] (.node [v0,v112,v2,v291,v4,v5] (.node [v0,v112,v2,v83,v113,v4] .nil .nil) .nil) (.node [v0,v292,v2,v3,v4,v5] (.node [v0,v112,v2,v113,v4,v5] .nil .nil) .nil))) (.node [v0,v133,v2,v3,v248,v5] (.node [v0,v133,v2,v293,v3,v5] (.node [v0,v133,v294,v2,v3,v5] (.node [v0,v133,v295,v2,v3,v5] .nil .nil) .nil) (.node [v0,v133,v2,v3,v296,v5] (.node [v0,v133,v2,v3,v297,v5] .nil .nil) .nil)) (.node [v0,v298,v2,v3,v4,v5] (.node [v0,v299,v2,v3,v4,v5] (.node [v0,v300,v2,v3,v248,v5] .nil .nil) .nil) (.node [v0,v42,v219,v3,v215,v5] (.node [v0,v42,v219,v2,v3,v5] .nil .nil) .nil)))) (.node [v0,v40,v2,v3,v45,v5] (.node [v0,v245,v2,v3,v4,v301] (.node [v0,v302,v2,v3,v4,v5] (.node [v0,v303,v2,v3,v4,v5] (.node [v0,v304,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v245,v2,v3,v305,v4] (.node [v0,v245,v306,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v307,v2,v3,v4,v5] (.node [v0,v308,v2,v3,v4,v5] (.node [v0,v245,v2,v3,v4,v284] .nil .nil) .nil) (.node [v0,v40,v68,v4,v5,v120] (.node [v0,v309,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v310,v2,v3,v4,v5] (.node [v0,v311,v2,v3,v4,v5] (.node [v0,v40,v2,v3,v4,v5] (.node [v0,v40,v2,v3,v4,v44] .nil .nil) .nil) (.node [v0,v312,v2,v3,v4,v5] (.node [v0,v313,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v314,v2,v3,v4,v5] (.node [v0,v315,v2,v3,v4,v5] (.node [v0,v316,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v317,v2,v3,v4,v5] (.node [v0,v318,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by decide +kernel
def tree_5rllr : BinaryTree (List W) := (.node [v0,v1,v219,v281,v3,v5] (.node [v0,v1,v319,v2,v3,v4] (.node [v0,v1,v320,v2,v4,v5] (.node [v0,v1,v52,v2,v3,v5] (.node [v0,v1,v321,v2,v3,v5] (.node [v0,v1,v322,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v323,v2,v3,v5] (.node [v0,v1,v324,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v325,v2,v3,v4] (.node [v0,v1,v326,v2,v3,v4] (.node [v0,v1,v327,v2,v4,v5] .nil .nil) .nil) (.node [v0,v1,v328,v2,v3,v4] (.node [v0,v1,v79,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v329,v2,v3,v5] (.node [v0,v1,v330,v2,v3,v4] (.node [v0,v1,v70,v2,v3,v4] (.node [v0,v1,v331,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v332,v2,v3,v5] (.node [v0,v1,v333,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v68,v45,v5,v120] (.node [v0,v1,v334,v2,v3,v4] (.node [v0,v1,v335,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v68,v4,v5,v120] (.node [v0,v1,v68,v4,v44,v120] .nil .nil) .nil)))) (.node [v0,v1,v63,v3,v4,v80] (.node [v0,v1,v57,v3,v4,v336] (.node [v0,v1,v337,v3,v4,v5] (.node [v0,v1,v219,v3,v215,v5] (.node [v0,v1,v219,v3,v338,v5] .nil .nil) .nil) (.node [v0,v1,v57,v3,v4,v80] (.node [v0,v1,v57,v225,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v65,v3,v4,v5] (.node [v0,v1,v69,v3,v4,v220] (.node [v0,v1,v57,v3,v4,v220] .nil .nil) .nil) (.node [v0,v1,v63,v3,v4,v5] (.node [v0,v1,v63,v192,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v32,v33,v4,v5] (.node [v0,v1,v339,v3,v4,v5] (.node [v0,v1,v340,v3,v4,v5] (.node [v0,v1,v63,v3,v4,v220] .nil .nil) .nil) (.node [v0,v1,v341,v2,v3,v4] (.node [v0,v1,v342,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v32,v3,v4,v5] (.node [v0,v1,v32,v3,v4,v81] (.node [v0,v1,v32,v3,v82,v5] .nil .nil) .nil) (.node [v0,v1,v343,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v344,v2,v3,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := (.node [v0,v1,v2,v129,v345,v5] (.node [v0,v1,v2,v50,v3,v4] (.node [v0,v1,v346,v3,v4,v5] (.node [v0,v1,v347,v3,v4,v5] (.node [v0,v1,v348,v3,v4,v5] (.node [v0,v1,v349,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v350,v3,v4,v5] (.node [v0,v1,v351,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v352,v3,v5] (.node [v0,v1,v2,v353,v3,v4] (.node [v0,v1,v354,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v355,v3,v4] (.node [v0,v1,v2,v356,v3,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v357,v3,v5] (.node [v0,v1,v2,v358,v3,v4] (.node [v0,v1,v2,v48,v3,v4] (.node [v0,v1,v2,v49,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v359,v3,v4] (.node [v0,v1,v2,v360,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v361,v3,v5] (.node [v0,v1,v2,v67,v3,v5] (.node [v0,v1,v2,v362,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v363,v3,v5] (.node [v0,v1,v2,v364,v3,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v192,v365,v4] (.node [v0,v1,v2,v366,v4,v5] (.node [v0,v1,v2,v129,v367,v5] (.node [v0,v1,v2,v129,v368,v5] (.node [v0,v1,v2,v129,v369,v5] .nil .nil) .nil) (.node [v0,v1,v2,v370,v196,v5] (.node [v0,v1,v2,v129,v196,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v371,v4,v5] (.node [v0,v1,v2,v74,v4,v5] (.node [v0,v1,v2,v372,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v373,v4,v5] (.node [v0,v1,v2,v374,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v375,v4,v5] (.node [v0,v1,v2,v192,v4,v194] (.node [v0,v1,v2,v192,v4,v376] (.node [v0,v1,v2,v192,v377,v4] .nil .nil) .nil) (.node [v0,v1,v2,v378,v4,v5] (.node [v0,v1,v2,v379,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v33,v4,v5] (.node [v0,v1,v2,v33,v4,v81] (.node [v0,v1,v2,v33,v82,v5] .nil .nil) .nil) (.node [v0,v1,v2,v380,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by decide +kernel
def tree_5rlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v381,v5] (.node [v0,v1,v2,v3,v382,v5] (.node [v0,v1,v2,v383,v4,v5] (.node [v0,v1,v2,v384,v4,v5] (.node [v0,v1,v2,v385,v4,v5] (.node [v0,v1,v2,v386,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v387,v4,v5] (.node [v0,v1,v2,v388,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v389,v5] (.node [v0,v1,v2,v390,v4,v5] (.node [v0,v1,v2,v391,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v55,v5] (.node [v0,v1,v2,v3,v392,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v393,v4] (.node [v0,v1,v2,v3,v394,v4] (.node [v0,v1,v2,v3,v395,v4] (.node [v0,v1,v2,v3,v396,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v397,v4] (.node [v0,v1,v2,v3,v77,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v398,v4] (.node [v0,v1,v2,v3,v399,v5] (.node [v0,v1,v2,v3,v400,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v401,v5] (.node [v0,v1,v2,v3,v402,v4] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v403,v5] (.node [v0,v1,v2,v3,v404,v4] (.node [v0,v1,v2,v3,v405,v5] (.node [v0,v1,v2,v3,v406,v5] (.node [v0,v1,v2,v3,v76,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v407,v4] (.node [v0,v1,v2,v3,v408,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v409,v4] (.node [v0,v1,v2,v3,v410,v4] (.node [v0,v1,v2,v3,v83,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v169,v170] (.node [v0,v1,v2,v3,v411,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v412,v5] (.node [v0,v1,v2,v3,v82,v5] (.node [v0,v1,v2,v3,v82,v81] (.node [v0,v1,v2,v3,v413,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v414,v5] (.node [v0,v1,v2,v3,v415,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v416,v5] (.node [v0,v1,v2,v3,v45,v5] (.node [v0,v1,v2,v3,v45,v44] .nil .nil) .nil) (.node [v0,v1,v2,v3,v417,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v2,v418,v4,v5] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v1,v419,v3,v4,v5] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v420] (.node [v0,v1,v2,v3,v4,v81] (.node [v0,v1,v2,v3,v421,v5] (.node [v0,v1,v2,v3,v422,v5] (.node [v0,v1,v2,v3,v423,v5] (.node [v0,v1,v2,v3,v424,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v425,v5] (.node [v0,v1,v2,v3,v426,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v427] (.node [v0,v1,v2,v3,v428,v5] (.node [v0,v1,v2,v3,v429,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v430] (.node [v0,v1,v2,v3,v4,v431] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v432] (.node [v0,v1,v2,v3,v4,v433] (.node [v0,v1,v2,v3,v4,v434] (.node [v0,v1,v2,v3,v4,v435] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v436] (.node [v0,v1,v2,v3,v4,v44] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v437] (.node [v0,v1,v2,v3,v4,v438] (.node [v0,v1,v2,v3,v4,v439] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v440] (.node [v0,v1,v2,v3,v4,v441] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v442] (.node [v0,v1,v2,v3,v4,v443] (.node [v0,v1,v2,v3,v4,v444] (.node [v0,v1,v2,v3,v4,v445] (.node [v0,v1,v2,v3,v4,v446] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v447] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v448] (.node [v0,v1,v2,v3,v4,v449] (.node [v0,v1,v2,v3,v4,v450] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v451] (.node [v0,v1,v2,v3,v4,v452] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v453] (.node [v0,v1,v2,v3,v4,v454] (.node [v0,v1,v2,v3,v4,v455] (.node [v0,v1,v2,v3,v4,v456] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v457] (.node [v0,v1,v2,v3,v4,v458] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v78] (.node [v0,v1,v2,v3,v4,v459] (.node [v0,v1,v2,v3,v4,v460] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v461] (.node [v0,v1,v2,v3,v4,v462] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by decide +kernel
def tree_5rrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v463,v5] (.node [v0,v1,v2,v3,v4,v464] (.node [v0,v1,v2,v3,v4,v465] (.node [v0,v1,v2,v3,v4,v466] (.node [v0,v1,v2,v3,v4,v467] (.node [v0,v1,v2,v3,v4,v468] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v469] (.node [v0,v1,v2,v3,v4,v470] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v80] (.node [v0,v1,v2,v3,v4,v471] (.node [v0,v1,v2,v3,v4,v72] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v472] (.node [v0,v1,v2,v3,v4,v473] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v474,v5] (.node [v0,v1,v2,v3,v475,v5] (.node [v0,v1,v2,v3,v4,v476] (.node [v0,v1,v2,v3,v4,v477] .nil .nil) .nil) (.node [v0,v1,v2,v3,v478,v5] (.node [v0,v1,v2,v3,v479,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v480,v5] (.node [v0,v1,v2,v3,v481,v5] (.node [v0,v1,v2,v3,v482,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v483,v5] (.node [v0,v1,v2,v3,v484,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v485,v5] (.node [v0,v1,v2,v3,v60,v5] (.node [v0,v1,v2,v3,v486,v5] (.node [v0,v1,v2,v3,v487,v5] (.node [v0,v1,v2,v3,v488,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v489,v5] (.node [v0,v1,v2,v3,v490,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v491,v5] (.node [v0,v1,v2,v3,v492,v5] (.node [v0,v1,v2,v3,v493,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v494,v5] (.node [v0,v1,v2,v3,v495,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v496,v5] (.node [v0,v1,v2,v3,v497,v5] (.node [v0,v1,v2,v3,v498,v5] (.node [v0,v1,v2,v3,v499,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v500,v5] (.node [v0,v1,v2,v3,v59,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v501,v4,v5] (.node [v0,v1,v2,v3,v502,v5] (.node [v0,v1,v2,v3,v503,v5] .nil .nil) .nil) (.node [v0,v1,v2,v504,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v505] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := (.node [v0,v1,v3,v4,v506,v5] (.node [v0,v1,v2,v4,v507,v5] (.node [v0,v1,v2,v508,v4,v5] (.node [v0,v1,v2,v509,v4,v5] (.node [v0,v1,v2,v510,v4,v5] (.node [v0,v1,v2,v511,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v512,v4,v5] (.node [v0,v1,v2,v513,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v514,v4,v5] (.node [v0,v1,v2,v515,v4,v5] (.node [v0,v1,v2,v516,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v517,v4,v5] (.node [v0,v1,v2,v518,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v519,v3,v4,v5] (.node [v0,v1,v520,v3,v4,v5] (.node [v0,v1,v521,v3,v4,v5] (.node [v0,v1,v522,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v523,v3,v4,v5] (.node [v0,v1,v524,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v525,v3,v4,v5] (.node [v0,v1,v526,v3,v4,v5] (.node [v0,v1,v527,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v528,v3,v4,v5] (.node [v0,v1,v529,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v2,v20,v3,v4,v5] (.node [v0,v530,v2,v3,v4,v5] (.node [v0,v531,v2,v3,v4,v5] (.node [v0,v532,v2,v3,v4,v5] (.node [v0,v533,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v534,v2,v3,v4,v5] (.node [v0,v535,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v536,v2,v3,v4,v5] (.node [v0,v537,v2,v3,v4,v5] (.node [v0,v538,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v539,v2,v3,v4,v5] (.node [v0,v540,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v541,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v542,v4,v5] (.node [v0,v2,v543,v3,v4,v5] (.node [v0,v2,v544,v3,v4,v5] .nil .nil) .nil) (.node [v545,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v4,v546,v5] .nil .nil) .nil)) (.node [v547,v1,v2,v3,v4,v5] (.node [v548,v1,v2,v3,v4,v5] (.node [v549,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v550,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by decide +kernel
def tree_5rrrr : BinaryTree (List W) := (.node [v46,v40,v2,v3,v4,v5] (.node [v9,v1,v2,v3,v5] (.node [v199,v1,v551,v3,v4,v5] (.node [v199,v15,v1,v3,v4,v5] (.node [v552,v1,v2,v3,v4,v5] (.node [v553,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v199,v1,v554,v3,v4,v5] (.node [v199,v1,v2,v48,v3,v4] .nil .nil) .nil)) (.node [v134,v9,v1,v2,v3,v5] (.node [v168,v1,v2,v555,v4,v5] (.node [v168,v24,v1,v2,v4,v5] .nil .nil) .nil) (.node [v9,v1,v2,v3,v182,v5] (.node [v9,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v27,v1,v2,v3,v4,v5] (.node [v89,v1,v2,v3,v4,v80] (.node [v89,v1,v63,v3,v4,v5] (.node [v89,v27,v1,v2,v3,v4] .nil .nil) .nil) (.node [v27,v1,v2,v3,v4] (.node [v89,v1,v2,v3,v4,v556] .nil .nil) .nil)) (.node [v37,v1,v57,v3,v4,v220] (.node [v557,v1,v2,v3,v4,v5] (.node [v27,v1,v2,v3,v4,v211] .nil .nil) .nil) (.node [v238,v2,v20,v3,v4,v5] (.node [v37,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v24,v1,v2,v203,v4,v5] (.node [v558,v1,v2,v3,v4,v5] (.node [v46,v1,v2,v3,v4,v44] (.node [v46,v1,v2,v3,v45,v5] (.node [v46,v1,v68,v4,v5,v120] .nil .nil) .nil) (.node [v559,v1,v2,v3,v4,v5] (.node [v46,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v560,v1,v2,v3,v4,v5] (.node [v561,v1,v2,v3,v4,v5] (.node [v562,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v24,v1,v2,v3,v4,v5] (.node [v563,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1,v2,v564,v3,v4,v5] (.node [v15,v1,v102,v3,v4,v5] (.node [v15,v1,v2,v3,v4,v5] (.node [v24,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1,v2,v20,v3,v4,v5] (.node [v15,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v2,v20,v3,v4,v5] (.node [v1,v2,v3,v4,v565,v5] (.node [v1,v2,v3,v566,v4,v5] .nil .nil) .nil) (.node [v2,v20,v3,v4,v5,v117] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v567,v1,v2,v3,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v568,v4,v5] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v3,v569,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v0,v27,v1,v2,v3,v4] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v570,v0,v1,v2,v3,v4,v5] (.node [v571,v0,v1,v2,v3,v4,v5] (.node [v572,v0,v1,v2,v3,v4,v5] (.node [v573,v0,v1,v2,v3,v4,v5] (.node [v574,v0,v1,v2,v3,v4,v5] (.node [v575,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v576,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v577,v0,v1,v2,v3,v4,v5] (.node [v578,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v579,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v580,v0,v1,v2,v3,v4,v5] (.node [v581,v0,v1,v2,v3,v4,v5] (.node [v582,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v583,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v584,v0,v1,v2,v3,v4,v5] (.node [v585,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v586,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v587,v0,v1,v2,v3,v4,v5] (.node [v588,v0,v1,v2,v3,v4,v5] (.node [v589,v0,v1,v2,v3,v4,v5] (.node [v88,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v590,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v591,v0,v1,v2,v3,v4,v5] (.node [v592,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v593,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v594,v0,v1,v2,v3,v4,v5] (.node [v595,v0,v1,v2,v3,v4,v5] (.node [v596,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v597,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v86,v94,v0,v1,v2,v3,v4] (.node [v86,v84,v0,v1,v2,v3,v4] .nil .nil) (.node [v86,v64,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v84,v92,v0,v1,v2,v3,v4] (.node [v598,v0,v1,v2,v3,v4,v5] (.node [v86,v0,v1,v2,v3,v4,v211] (.node [v86,v0,v1,v57,v2,v3,v4] (.node [v86,v0,v245,v1,v2,v3,v4] .nil .nil) (.node [v86,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v86,v89,v1,v2,v3,v4,v5] (.node [v86,v89,v1,v2,v3,v4] .nil .nil) (.node [v93,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v599,v0,v1,v2,v3,v4,v5] (.node [v600,v0,v1,v2,v3,v4,v5] (.node [v601,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v602,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v84,v104,v0,v1,v2,v3,v4] (.node [v603,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v84,v98,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v84,v0,v1,v2,v3,v4,v220] (.node [v84,v0,v245,v2,v3,v4,v5] (.node [v84,v92,v0,v2,v3,v4,v5] (.node [v84,v92,v0,v2,v3,v4] .nil .nil) (.node [v84,v64,v0,v1,v2,v3,v4] .nil .nil)) (.node [v84,v0,v1,v2,v3,v4,v5] (.node [v84,v0,v1,v2,v192,v3,v4] .nil .nil) (.node [v84,v0,v1,v2,v3,v4,v284] .nil .nil))) (.node [v94,v98,v0,v1,v2,v3,v4] (.node [v604,v0,v1,v2,v3,v4,v5] (.node [v605,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v94,v104,v0,v1,v2,v3,v4] .nil .nil)) (.node [v94,v98,v0,v1,v3,v4,v5] (.node [v94,v98,v0,v1,v3,v4] .nil .nil) (.node [v94,v64,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v86,v0,v89,v1,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v104,v0,v1,v2,v3,v4,v211] (.node [v104,v107,v0,v1,v2,v3,v4] (.node [v14,v0,v1,v2,v102,v3,v4] (.node [v94,v0,v1,v2,v3,v4,v5] (.node [v94,v0,v1,v2,v192,v3,v4] .nil .nil) (.node [v94,v0,v1,v2,v3,v4,v220] .nil .nil)) (.node [v14,v0,v1,v2,v3,v4,v5] (.node [v14,v0,v1,v2,v3,v4] .nil .nil) (.node [v606,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v104,v0,v245,v1,v2,v3,v4] (.node [v104,v107,v0,v1,v2,v4,v5] (.node [v104,v107,v0,v1,v2,v4] .nil .nil) (.node [v104,v0,v89,v1,v2,v3,v4] .nil .nil)) (.node [v104,v0,v1,v2,v192,v4,v5] (.node [v104,v0,v1,v57,v2,v3,v4] .nil .nil) (.node [v104,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v115,v0,v1,v2,v3,v169,v5] (.node [v12,v0,v1,v2,v3,v4,v5] (.node [v12,v0,v1,v2,v3,v113,v4] (.node [v104,v0,v1,v2,v3,v4,v194] .nil .nil) (.node [v12,v0,v1,v2,v3,v4] .nil .nil)) (.node [v115,v116,v0,v1,v2,v3,v4] (.node [v115,v116,v0,v1,v2,v3] .nil .nil) (.node [v115,v116,v0,v1,v2,v3,v5] .nil .nil))) (.node [v607,v0,v1,v2,v3,v4,v5] (.node [v115,v0,v1,v2,v3,v4,v170] (.node [v115,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v608,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v609,v0,v1,v2,v3,v4,v5] (.node [v610,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v611,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v132,v0,v1,v2,v3,v4,v5] (.node [v612,v0,v1,v2,v3,v4,v5] (.node [v17,v0,v1,v2,v3,v4] (.node [v19,v0,v1,v2,v3,v4,v5] (.node [v19,v0,v1,v2,v3,v4] .nil .nil) (.node [v19,v0,v1,v2,v3,v4,v117] .nil .nil)) (.node [v17,v0,v1,v2,v3,v4,v120] (.node [v17,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v128,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v613,v0,v1,v2,v3,v4,v5] (.node [v614,v0,v1,v2,v3,v4,v5] (.node [v615,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v616,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v617,v0,v1,v2,v3,v4,v5] (.node [v618,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v619,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v126,v150,v0,v1,v2,v3,v5] (.node [v620,v0,v1,v2,v3,v4,v5] (.node [v621,v0,v1,v2,v3,v4,v5] (.node [v622,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v623,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v624,v0,v1,v2,v3,v4,v5] (.node [v625,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v126,v118,v0,v1,v2,v3,v5] .nil .nil))) (.node [v126,v0,v1,v2,v129,v3,v5] (.node [v126,v0,v134,v1,v2,v3,v5] (.node [v126,v181,v1,v2,v3,v4,v5] .nil .nil) (.node [v126,v0,v133,v1,v2,v3,v5] .nil .nil)) (.node [v126,v0,v1,v2,v3,v182,v5] (.node [v126,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v126,v134,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v626,v0,v1,v2,v3,v4,v5] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v94,v0,v1,v57,v3,v4,v5] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v118,v0,v1,v219,v2,v3,v5] (.node [v627,v0,v1,v2,v3,v4,v5] (.node [v628,v0,v1,v2,v3,v4,v5] (.node [v629,v0,v1,v2,v3,v4,v5] (.node [v630,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v631,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v632,v0,v1,v2,v3,v4,v5] (.node [v633,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v634,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v118,v137,v0,v2,v3,v4,v5] (.node [v118,v153,v0,v1,v2,v3,v5] (.node [v118,v140,v0,v1,v2,v3,v5] .nil .nil) (.node [v118,v137,v0,v1,v2,v3,v5] .nil .nil)) (.node [v118,v181,v0,v1,v2,v3,v5] (.node [v118,v137,v0,v2,v3,v5] .nil .nil) (.node [v118,v0,v133,v2,v3,v4,v5] .nil .nil)))) (.node [v140,v144,v0,v1,v2,v3,v5] (.node [v635,v0,v1,v2,v3,v4,v5] (.node [v118,v0,v1,v2,v3,v248,v5] (.node [v118,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v118,v0,v1,v2,v3,v196,v5] .nil .nil)) (.node [v636,v0,v1,v2,v3,v4,v5] (.node [v637,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v140,v150,v0,v1,v2,v3,v5] .nil .nil))) (.node [v140,v0,v1,v219,v3,v4,v5] (.node [v140,v144,v0,v1,v3,v5] (.node [v140,v144,v0,v1,v3,v4,v5] .nil .nil) (.node [v140,v0,v133,v1,v2,v3,v5] .nil .nil)) (.node [v140,v0,v1,v2,v3,v4,v5] (.node [v140,v0,v1,v2,v129,v3,v5] .nil .nil) (.node [v140,v0,v1,v2,v3,v215,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v23,v0,v1,v2,v3,v203,v5] (.node [v150,v137,v0,v1,v2,v3,v5] (.node [v638,v0,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v139,v3,v5] .nil .nil) (.node [v10,v0,v1,v2,v3,v5] .nil .nil)) (.node [v150,v153,v0,v1,v2,v4,v5] (.node [v150,v153,v0,v1,v2,v3,v5] .nil .nil) (.node [v150,v153,v0,v1,v2,v5] .nil .nil))) (.node [v150,v0,v1,v2,v3,v4,v5] (.node [v150,v0,v1,v219,v2,v3,v5] (.node [v150,v181,v0,v1,v2,v3,v5] .nil .nil) (.node [v150,v0,v1,v2,v129,v4,v5] .nil .nil)) (.node [v150,v0,v1,v2,v3,v196,v5] (.node [v150,v0,v1,v2,v3,v248,v5] .nil .nil) (.node [v639,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v640,v0,v1,v2,v3,v4,v5] (.node [v116,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v5] (.node [v23,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v116,v0,v1,v2,v3,v169,v4] .nil .nil)) (.node [v641,v0,v1,v2,v3,v4,v5] (.node [v116,v0,v1,v2,v3,v5,v170] .nil .nil) (.node [v642,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v22,v0,v1,v2,v3,v5] (.node [v643,v0,v1,v2,v3,v4,v5] (.node [v644,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v22,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v645,v0,v1,v2,v3,v4,v5] (.node [v22,v0,v1,v2,v3,v5,v117] .nil .nil) (.node [v21,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v646,v0,v1,v2,v3,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v167,v153,v0,v1,v2,v4,v5] (.node [v647,v0,v1,v2,v3,v4,v5] (.node [v648,v0,v1,v2,v3,v4,v5] (.node [v649,v0,v1,v2,v3,v4,v5] (.node [v21,v0,v1,v2,v3,v5,v120] .nil .nil) (.node [v650,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v651,v0,v1,v2,v3,v4,v5] (.node [v652,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v653,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v654,v0,v1,v2,v3,v4,v5] (.node [v655,v0,v1,v2,v3,v4,v5] (.node [v656,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v657,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v658,v0,v1,v2,v3,v4,v5] (.node [v659,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v167,v173,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v167,v0,v1,v2,v203,v4,v5] (.node [v167,v0,v1,v2,v129,v4,v5] (.node [v167,v0,v168,v1,v2,v4,v5] (.node [v167,v202,v1,v2,v3,v4,v5] .nil .nil) (.node [v167,v0,v112,v1,v2,v4,v5] .nil .nil)) (.node [v167,v0,v1,v2,v3,v4,v5] (.node [v167,v0,v1,v2,v3,v77,v4] .nil .nil) (.node [v167,v0,v1,v2,v3,v4,v78] .nil .nil))) (.node [v660,v0,v1,v2,v3,v4,v5] (.node [v167,v168,v1,v2,v4,v5] (.node [v167,v168,v1,v2,v3,v4,v5] .nil .nil) (.node [v175,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v661,v0,v1,v2,v3,v4,v5] (.node [v662,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v663,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v153,v0,v1,v2,v3,v4,v5] (.node [v173,v0,v1,v2,v113,v4,v5] (.node [v173,v0,v112,v2,v3,v4,v5] (.node [v173,v174,v0,v2,v4,v5] (.node [v173,v174,v0,v2,v3,v4,v5] .nil .nil) (.node [v173,v202,v0,v1,v2,v4,v5] .nil .nil)) (.node [v173,v0,v1,v2,v3,v4,v5] (.node [v173,v0,v1,v2,v3,v55,v5] .nil .nil) (.node [v173,v0,v1,v2,v3,v60,v5] .nil .nil))) (.node [v664,v0,v1,v2,v3,v4,v5] (.node [v177,v0,v1,v2,v3,v4,v5] (.node [v665,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v666,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v153,v0,v133,v1,v2,v3,v5] (.node [v153,v202,v0,v1,v2,v4,v5] .nil .nil) (.node [v153,v0,v1,v2,v129,v3,v5] .nil .nil)))) (.node [v107,v0,v1,v2,v3,v4,v5] (.node [v8,v0,v1,v2,v4,v182,v5] (.node [v667,v0,v1,v2,v3,v4,v5] (.node [v153,v0,v1,v2,v4,v196,v5] .nil .nil) (.node [v8,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v668,v0,v1,v2,v3,v4,v5] (.node [v8,v0,v1,v2,v4,v5] .nil .nil) (.node [v107,v0,v1,v2,v192,v3,v4] .nil .nil))) (.node [v183,v184,v0,v1,v2,v4,v5] (.node [v669,v0,v1,v2,v3,v4,v5] (.node [v107,v0,v1,v2,v4,v5,v194] .nil .nil) (.node [v670,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v183,v184,v0,v1,v4,v5] (.node [v183,v184,v0,v1,v3,v4,v5] .nil .nil) (.node [v183,v0,v1,v68,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v173,v174,v0,v1,v2,v4,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v21,v0,v1,v2,v3,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v126,v134,v1,v2,v3,v5] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v671,v0,v1,v2,v3,v4,v5] (.node [v672,v0,v1,v2,v3,v4,v5] (.node [v30,v0,v1,v2,v3,v4,v5] (.node [v673,v0,v1,v2,v3,v4,v5] (.node [v674,v0,v1,v2,v3,v4,v5] (.node [v183,v0,v1,v2,v4,v5,v120] .nil .nil) .nil) (.node [v106,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v30,v0,v1,v2,v4,v5,v117] (.node [v30,v0,v1,v2,v4,v5] .nil .nil) (.node [v152,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v675,v0,v1,v2,v3,v4,v5] (.node [v676,v0,v1,v2,v3,v4,v5] (.node [v677,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v678,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v679,v0,v1,v2,v3,v4,v5] (.node [v680,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v681,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v682,v0,v1,v2,v3,v4,v5] (.node [v683,v0,v1,v2,v3,v4,v5] (.node [v684,v0,v1,v2,v3,v4,v5] (.node [v197,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v685,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v686,v0,v1,v2,v3,v4,v5] (.node [v687,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v688,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v31,v0,v2,v3,v4,v5,v117] (.node [v31,v0,v238,v2,v3,v4,v5] (.node [v31,v237,v1,v2,v3,v4,v5] .nil .nil) (.node [v31,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v31,v2,v3,v4,v5,v117] (.node [v31,v1,v2,v3,v4,v5,v117] .nil .nil) (.node [v689,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v198,v199,v1,v2,v3,v4,v5] (.node [v198,v206,v0,v1,v3,v4,v5] (.node [v690,v0,v1,v2,v3,v4,v5] (.node [v691,v0,v1,v2,v3,v4,v5] (.node [v692,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v693,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v694,v0,v1,v2,v3,v4,v5] (.node [v695,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v696,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v198,v0,v138,v1,v3,v4,v5] (.node [v198,v38,v1,v2,v3,v4,v5] (.node [v198,v98,v0,v1,v3,v4,v5] .nil .nil) (.node [v198,v0,v199,v1,v3,v4,v5] .nil .nil)) (.node [v198,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v57,v3,v4,v5] .nil .nil) (.node [v198,v0,v1,v102,v3,v4,v5] .nil .nil)))) (.node [v697,v0,v1,v2,v3,v4,v5] (.node [v698,v0,v1,v2,v3,v4,v5] (.node [v699,v0,v1,v2,v3,v4,v5] (.node [v198,v199,v1,v3,v4,v5] .nil .nil) (.node [v700,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v701,v0,v1,v2,v3,v4,v5] (.node [v702,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v703,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v206,v38,v0,v1,v3,v4,v5] (.node [v206,v207,v0,v2,v3,v4,v5] (.node [v206,v207,v0,v1,v3,v4,v5] .nil .nil) (.node [v206,v207,v0,v3,v4,v5] .nil .nil)) (.node [v206,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v138,v2,v3,v4,v5] .nil .nil) (.node [v206,v0,v1,v139,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v704,v0,v1,v2,v3,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v98,v0,v1,v2,v3,v4,v5] (.node [v144,v0,v1,v3,v4,v215,v5] (.node [v705,v0,v1,v2,v3,v4,v5] (.node [v706,v0,v1,v2,v3,v4,v5] (.node [v707,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v708,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v144,v0,v1,v219,v2,v3,v5] (.node [v709,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v144,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v98,v38,v0,v1,v3,v4,v5] (.node [v710,v0,v1,v2,v3,v4,v5] (.node [v711,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v712,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v98,v0,v245,v1,v2,v3,v4] (.node [v98,v0,v89,v1,v2,v3,v4] .nil .nil) (.node [v98,v0,v1,v57,v2,v3,v4] .nil .nil)))) (.node [v184,v0,v1,v3,v4,v5,v120] (.node [v26,v0,v1,v3,v4,v5] (.node [v98,v0,v1,v3,v4,v5,v220] (.node [v98,v0,v1,v2,v3,v4,v211] .nil .nil) (.node [v26,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v184,v0,v1,v68,v2,v4,v5] (.node [v26,v0,v1,v3,v4,v5,v211] .nil .nil) (.node [v184,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v36,v0,v1,v3,v4,v5] (.node [v713,v0,v1,v2,v3,v4,v5] (.node [v714,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v36,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v715,v0,v1,v2,v3,v4,v5] (.node [v36,v0,v1,v3,v4,v5,v117] .nil .nil) (.node [v716,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v207,v0,v112,v2,v3,v4,v5] (.node [v717,v0,v1,v2,v3,v4,v5] (.node [v718,v0,v1,v2,v3,v4,v5] (.node [v719,v0,v1,v2,v3,v4,v5] (.node [v720,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v721,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v722,v0,v1,v2,v3,v4,v5] (.node [v723,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v724,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v725,v0,v1,v2,v3,v4,v5] (.node [v726,v0,v1,v2,v3,v4,v5] (.node [v727,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v728,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v207,v137,v0,v2,v3,v4,v5] (.node [v207,v174,v0,v2,v3,v4,v5] .nil .nil) (.node [v207,v0,v138,v1,v3,v4,v5] .nil .nil)))) (.node [v729,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v2,v3,v4,v72] (.node [v207,v0,v1,v70,v2,v3,v4] (.node [v207,v0,v133,v2,v3,v4,v5] .nil .nil) (.node [v207,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v210,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v2,v139,v3,v4,v5] .nil .nil) (.node [v730,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v38,v0,v199,v1,v3,v4,v5] (.node [v38,v202,v1,v2,v3,v4,v5] (.node [v731,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v38,v64,v1,v2,v3,v4,v5] .nil .nil)) (.node [v38,v0,v1,v79,v2,v3,v4] (.node [v38,v0,v138,v1,v3,v4,v5] .nil .nil) (.node [v38,v0,v1,v57,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v732,v0,v1,v2,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v733,v0,v1,v2,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v734,v0,v1,v2,v3,v4,v5] (.node [v735,v0,v1,v2,v3,v4,v5] (.node [v38,v89,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v102,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4,v80] .nil .nil) (.node [v38,v168,v1,v2,v3,v4,v5] .nil .nil)) (.node [v38,v1,v102,v3,v4,v5] (.node [v38,v1,v2,v102,v3,v4,v5] .nil .nil) (.node [v736,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v737,v0,v1,v2,v3,v4,v5] (.node [v209,v0,v1,v2,v3,v4,v5] (.node [v232,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v738,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v739,v0,v1,v2,v3,v4,v5] (.node [v740,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v741,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v742,v0,v1,v2,v3,v4,v5] (.node [v174,v0,v1,v52,v2,v3,v5] (.node [v174,v0,v138,v2,v3,v4,v5] (.node [v743,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v174,v0,v112,v1,v2,v4,v5] .nil .nil)) (.node [v174,v0,v1,v2,v3,v59,v5] (.node [v174,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v174,v0,v2,v3,v113,v4,v5] .nil .nil))) (.node [v137,v0,v138,v2,v3,v4,v5] (.node [v744,v0,v1,v2,v3,v4,v5] (.node [v180,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v745,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v137,v0,v1,v2,v129,v3,v5] (.node [v137,v0,v133,v1,v2,v3,v5] .nil .nil) (.node [v137,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v746,v0,v1,v2,v3,v4,v5] (.node [v92,v0,v2,v3,v4,v5,v284] (.node [v7,v0,v2,v3,v4,v5] (.node [v7,v0,v1,v2,v3,v4,v5] (.node [v747,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v7,v0,v2,v3,v4,v215,v5] .nil .nil)) (.node [v92,v0,v245,v1,v2,v3,v4] (.node [v748,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v92,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v237,v0,v1,v2,v3,v4,v5] (.node [v749,v0,v1,v2,v3,v4,v5] (.node [v750,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v237,v0,v238,v2,v3,v4,v5] .nil .nil)) (.node [v237,v238,v1,v2,v3,v4,v5] (.node [v237,v0,v2,v3,v4,v5,v117] .nil .nil) (.node [v237,v238,v2,v3,v4,v5] .nil .nil)))) (.node [v751,v0,v1,v2,v3,v4,v5] (.node [v41,v0,v2,v3,v4,v5,v120] (.node [v41,v0,v1,v2,v3,v4,v5] (.node [v91,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v41,v0,v2,v3,v4,v5] .nil .nil)) (.node [v136,v0,v1,v2,v3,v4,v5] (.node [v752,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v753,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v754,v0,v1,v2,v3,v4,v5] (.node [v755,v0,v1,v2,v3,v4,v5] (.node [v756,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v757,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v758,v0,v1,v2,v3,v4,v5] (.node [v759,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v760,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v137,v0,v2,v3,v4,v248,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v761,v0,v1,v2,v3,v4,v5] (.node [v202,v199,v1,v2,v3,v4,v5] (.node [v202,v0,v112,v1,v2,v4,v5] (.node [v762,v0,v1,v2,v3,v4,v5] (.node [v763,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v202,v0,v168,v1,v2,v4,v5] .nil .nil)) (.node [v202,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v1,v2,v129,v4,v5] .nil .nil) (.node [v202,v0,v1,v2,v203,v4,v5] .nil .nil))) (.node [v764,v0,v1,v2,v3,v4,v5] (.node [v202,v1,v2,v203,v4,v5] (.node [v202,v1,v2,v3,v203,v4,v5] .nil .nil) (.node [v765,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v766,v0,v1,v2,v3,v4,v5] (.node [v767,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v768,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v181,v0,v1,v2,v3,v4,v5] (.node [v769,v0,v1,v2,v3,v4,v5] (.node [v770,v0,v1,v2,v3,v4,v5] (.node [v771,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v772,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v181,v0,v133,v1,v2,v3,v5] (.node [v181,v0,v134,v1,v2,v3,v5] .nil .nil) (.node [v181,v0,v1,v2,v129,v3,v5] .nil .nil))) (.node [v773,v0,v1,v2,v3,v4,v5] (.node [v181,v1,v2,v3,v4,v182,v5] (.node [v181,v0,v1,v2,v3,v182,v5] .nil .nil) (.node [v181,v1,v2,v3,v182,v5] .nil .nil)) (.node [v774,v0,v1,v2,v3,v4,v5] (.node [v775,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v776,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v777,v0,v1,v2,v3,v4,v5] (.node [v64,v0,v1,v2,v3,v4,v5] (.node [v259,v0,v1,v2,v3,v4,v5] (.node [v778,v0,v1,v2,v3,v4,v5] (.node [v779,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v780,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v64,v0,v245,v1,v2,v3,v4] (.node [v64,v0,v89,v1,v2,v3,v4] .nil .nil) (.node [v64,v0,v1,v57,v2,v3,v4] .nil .nil))) (.node [v64,v1,v2,v3,v4,v211] (.node [v64,v199,v1,v2,v3,v4,v5] (.node [v64,v0,v1,v2,v3,v4,v211] .nil .nil) (.node [v64,v1,v2,v3,v4,v5,v211] .nil .nil)) (.node [v781,v0,v1,v2,v3,v4,v5] (.node [v782,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v62,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v43,v0,v1,v2,v3,v4,v5] (.node [v35,v1,v2,v3,v4,v5] (.node [v783,v0,v1,v2,v3,v4,v5] (.node [v784,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v35,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v785,v0,v1,v2,v3,v4,v5] (.node [v35,v1,v2,v3,v4,v5,v220] .nil .nil) (.node [v786,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v787,v1,v2,v3,v4,v5] (.node [v43,v1,v2,v3,v4,v5,v120] (.node [v43,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v788,v1,v2,v3,v4,v5] (.node [v0,v789,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v790,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v791,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v792,v0,v1,v2,v3,v4,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v38,v0,v1,v2,v3,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v183,v0,v1,v2,v3,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v0,v793,v1,v2,v3,v4,v5] (.node [v0,v794,v1,v2,v3,v4,v5] (.node [v0,v795,v1,v2,v3,v4,v5] (.node [v0,v90,v1,v2,v3,v4,v5] (.node [v0,v796,v1,v2,v3,v4,v5] (.node [v0,v797,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v127,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v798,v1,v2,v3,v4,v5] (.node [v0,v799,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v135,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v800,v1,v2,v3,v4,v5] (.node [v0,v801,v1,v2,v3,v4,v5] (.node [v0,v172,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v802,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v803,v1,v2,v3,v4,v5] (.node [v0,v171,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v804,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v805,v1,v2,v3,v4,v5] (.node [v0,v201,v1,v2,v3,v4,v5] (.node [v0,v806,v1,v2,v3,v4,v5] (.node [v0,v807,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v808,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v809,v1,v2,v3,v4,v5] (.node [v0,v810,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v200,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v811,v1,v2,v3,v4,v5] (.node [v0,v812,v1,v2,v3,v4,v5] (.node [v0,v813,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v814,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v815,v1,v2,v3,v4,v5] (.node [v0,v199,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v816,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v0,v817,v1,v2,v3,v4,v5] (.node [v0,v818,v1,v2,v3,v4,v5] (.node [v0,v138,v1,v2,v3,v4,v5] (.node [v0,v138,v112,v2,v3,v4,v5] (.node [v0,v819,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v138,v133,v2,v3,v4,v5] .nil .nil)) (.node [v0,v138,v2,v139,v3,v4,v5] (.node [v0,v138,v1,v139,v3,v4,v5] .nil .nil) (.node [v0,v138,v139,v3,v4,v5] .nil .nil))) (.node [v0,v820,v1,v2,v3,v4,v5] (.node [v0,v821,v1,v2,v3,v4,v5] (.node [v0,v822,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v823,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v824,v1,v2,v3,v4,v5] (.node [v0,v825,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v826,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v134,v1,v2,v3,v4,v5] (.node [v0,v827,v1,v2,v3,v4,v5] (.node [v0,v828,v1,v2,v3,v4,v5] (.node [v0,v829,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v168,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v830,v1,v2,v3,v4,v5] (.node [v0,v831,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v832,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v89,v1,v2,v192,v3,v4] (.node [v0,v833,v1,v2,v3,v4,v5] (.node [v0,v834,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v835,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v89,v1,v2,v3,v4,v220] (.node [v0,v89,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v37,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v0,v836,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v837,v1,v2,v3,v4,v5] (.node [v0,v838,v1,v2,v3,v4,v5] (.node [v0,v839,v1,v2,v3,v4,v5] (.node [v0,v46,v1,v2,v3,v4,v5] (.node [v0,v840,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v841,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v842,v1,v2,v3,v4,v5] (.node [v0,v843,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v844,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v845,v1,v2,v3,v4,v5] (.node [v0,v846,v1,v2,v3,v4,v5] (.node [v0,v847,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v848,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v849,v1,v2,v3,v4,v5] (.node [v0,v850,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v851,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v852,v1,v2,v3,v4,v5] (.node [v0,v112,v1,v2,v113,v4,v5] (.node [v0,v853,v1,v2,v3,v4,v5] (.node [v0,v854,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v112,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v112,v2,v113,v4,v5] (.node [v0,v112,v2,v3,v113,v4,v5] .nil .nil) (.node [v0,v855,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v856,v1,v2,v3,v4,v5] (.node [v0,v857,v1,v2,v3,v4,v5] (.node [v0,v858,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v859,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v860,v1,v2,v3,v4,v5] (.node [v0,v861,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v862,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v42,v2,v3,v4,v5] (.node [v0,v863,v1,v2,v3,v4,v5] (.node [v0,v133,v1,v2,v3,v196,v5] (.node [v0,v133,v1,v2,v3,v4,v5] (.node [v0,v133,v1,v219,v2,v3,v5] .nil .nil) (.node [v0,v133,v1,v2,v3,v248,v5] .nil .nil)) (.node [v0,v133,v2,v3,v248,v5] (.node [v0,v133,v2,v3,v4,v248,v5] .nil .nil) (.node [v0,v864,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v865,v1,v2,v3,v4,v5] (.node [v0,v300,v1,v2,v3,v4,v5] (.node [v0,v866,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v867,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v42,v1,v2,v3,v4,v5] (.node [v0,v868,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v42,v2,v3,v4,v215,v5] .nil .nil)))) (.node [v0,v869,v1,v2,v3,v4,v5] (.node [v0,v245,v1,v2,v3,v4,v284] (.node [v0,v245,v1,v2,v192,v3,v4] (.node [v0,v870,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v245,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v245,v2,v3,v4,v5,v284] (.node [v0,v245,v1,v2,v3,v4,v220] .nil .nil) (.node [v0,v245,v2,v3,v4,v284] .nil .nil))) (.node [v0,v871,v1,v2,v3,v4,v5] (.node [v0,v872,v1,v2,v3,v4,v5] (.node [v0,v873,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v874,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v875,v1,v2,v3,v4,v5] (.node [v0,v876,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v877,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v878,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v0,v238,v1,v2,v3,v4,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v1,v879,v2,v3,v4,v5] (.node [v0,v1,v880,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] (.node [v0,v40,v2,v3,v4,v5] (.node [v0,v40,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v40,v2,v3,v4,v5,v120] .nil .nil)) (.node [v0,v1,v881,v2,v3,v4,v5] (.node [v0,v1,v882,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v883,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v97,v2,v3,v4,v5] (.node [v0,v1,v884,v2,v3,v4,v5] (.node [v0,v1,v85,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v885,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v886,v2,v3,v4,v5] (.node [v0,v1,v143,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v887,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v295,v2,v3,v4,v5] (.node [v0,v1,v888,v2,v3,v4,v5] (.node [v0,v1,v52,v2,v3,v4,v5] (.node [v0,v1,v142,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v52,v2,v3,v5] .nil .nil)) (.node [v0,v1,v889,v2,v3,v4,v5] (.node [v0,v1,v890,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v176,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v79,v2,v3,v4] (.node [v0,v1,v891,v2,v3,v4,v5] (.node [v0,v1,v892,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v893,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v894,v2,v3,v4,v5] (.node [v0,v1,v79,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v895,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v1,v896,v2,v3,v4,v5] (.node [v0,v1,v68,v2,v4,v5,v120] (.node [v0,v1,v897,v2,v3,v4,v5] (.node [v0,v1,v208,v2,v3,v4,v5] (.node [v0,v1,v70,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v306,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v898,v2,v3,v4,v5] (.node [v0,v1,v899,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v68,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v900,v2,v3,v4,v5] (.node [v0,v1,v68,v4,v5,v120] (.node [v0,v1,v68,v3,v4,v5,v120] .nil .nil) (.node [v0,v1,v901,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v902,v2,v3,v4,v5] (.node [v0,v1,v903,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v904,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v219,v3,v4,v215,v5] (.node [v0,v1,v905,v2,v3,v4,v5] (.node [v0,v1,v906,v2,v3,v4,v5] (.node [v0,v1,v907,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v908,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v219,v2,v3,v4,v5] (.node [v0,v1,v219,v2,v129,v3,v5] .nil .nil) (.node [v0,v1,v219,v2,v3,v215,v5] .nil .nil))) (.node [v0,v1,v909,v2,v3,v4,v5] (.node [v0,v1,v910,v2,v3,v4,v5] (.node [v0,v1,v219,v3,v215,v5] .nil .nil) (.node [v0,v1,v911,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v912,v2,v3,v4,v5] (.node [v0,v1,v913,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v914,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v1,v70,v2,v3,v4] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v915,v2,v3,v4,v5] (.node [v0,v1,v916,v2,v3,v4,v5] (.node [v0,v1,v57,v2,v3,v4,v5] (.node [v0,v1,v917,v2,v3,v4,v5] (.node [v0,v1,v294,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v57,v2,v192,v3,v4] .nil .nil)) (.node [v0,v1,v57,v3,v4,v5,v220] (.node [v0,v1,v57,v2,v3,v4,v220] .nil .nil) (.node [v0,v1,v57,v3,v4,v220] .nil .nil))) (.node [v0,v1,v63,v2,v3,v4,v5] (.node [v0,v1,v918,v2,v3,v4,v5] (.node [v0,v1,v919,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v69,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v63,v3,v4,v5,v211] (.node [v0,v1,v63,v3,v4,v5] .nil .nil) (.node [v0,v1,v920,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v921,v3,v4,v5] (.node [v0,v1,v32,v3,v4,v5] (.node [v0,v1,v922,v2,v3,v4,v5] (.node [v0,v1,v923,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v32,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v32,v3,v4,v5,v117] .nil .nil) (.node [v0,v1,v2,v924,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v925,v3,v4,v5] (.node [v0,v1,v2,v926,v3,v4,v5] (.node [v0,v1,v2,v927,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v101,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v100,v3,v4,v5] (.node [v0,v1,v2,v928,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v147,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v551,v3,v4,v5] (.node [v0,v1,v2,v929,v3,v4,v5] (.node [v0,v1,v2,v930,v3,v4,v5] (.node [v0,v1,v2,v931,v3,v4,v5] (.node [v0,v1,v2,v932,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v146,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v227,v3,v4,v5] (.node [v0,v1,v2,v933,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v934,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v935,v3,v4,v5] (.node [v0,v1,v2,v226,v3,v4,v5] (.node [v0,v1,v2,v936,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v937,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v554,v3,v4,v5] (.node [v0,v1,v2,v938,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v939,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v940,v3,v4,v5] (.node [v0,v1,v2,v941,v3,v4,v5] (.node [v0,v1,v2,v942,v3,v4,v5] (.node [v0,v1,v2,v943,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v944,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v945,v3,v4,v5] (.node [v0,v1,v2,v946,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v947,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v48,v3,v4] (.node [v0,v1,v2,v948,v3,v4,v5] (.node [v0,v1,v2,v949,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v48,v102,v3,v4] .nil .nil)) (.node [v0,v1,v2,v228,v3,v4,v5] (.node [v0,v1,v2,v48,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v225,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v2,v950,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v951,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v952,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v953,v3,v4,v5] (.node [v0,v1,v2,v293,v3,v4,v5] (.node [v0,v1,v2,v954,v3,v4,v5] (.node [v0,v1,v2,v102,v3,v4,v5] (.node [v0,v1,v2,v230,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v955,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v67,v3,v4,v5] (.node [v0,v1,v2,v67,v139,v3,v5] .nil .nil) (.node [v0,v1,v2,v67,v3,v5] .nil .nil))) (.node [v0,v1,v2,v956,v3,v4,v5] (.node [v0,v1,v2,v957,v3,v4,v5] (.node [v0,v1,v2,v281,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v958,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v279,v3,v4,v5] (.node [v0,v1,v2,v280,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v139,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v959,v3,v4,v5] (.node [v0,v1,v2,v129,v4,v196,v5] (.node [v0,v1,v2,v129,v3,v248,v5] (.node [v0,v1,v2,v129,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v129,v3,v196,v5] .nil .nil)) (.node [v0,v1,v2,v960,v3,v4,v5] (.node [v0,v1,v2,v129,v196,v5] .nil .nil) (.node [v0,v1,v2,v961,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v74,v4,v182,v5] (.node [v0,v1,v2,v370,v3,v4,v5] (.node [v0,v1,v2,v962,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v74,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v963,v3,v4,v5] (.node [v0,v1,v2,v74,v4,v5] .nil .nil) (.node [v0,v1,v2,v964,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v33,v4,v5] (.node [v0,v1,v2,v965,v3,v4,v5] (.node [v0,v1,v2,v192,v4,v5,v194] (.node [v0,v1,v2,v192,v3,v4,v211] (.node [v0,v1,v2,v192,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v192,v3,v4,v194] .nil .nil)) (.node [v0,v1,v2,v966,v3,v4,v5] (.node [v0,v1,v2,v192,v4,v194] .nil .nil) (.node [v0,v1,v2,v967,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v968,v3,v4,v5] (.node [v0,v1,v2,v969,v3,v4,v5] (.node [v0,v1,v2,v970,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v971,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v972,v3,v4,v5] (.node [v0,v1,v2,v973,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v33,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v974,v4,v5] (.node [v0,v1,v2,v3,v975,v4,v5] (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v33,v4,v5,v117] .nil .nil) (.node [v0,v1,v2,v3,v976,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v977,v4,v5] (.node [v0,v1,v2,v3,v978,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v108,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v979,v4,v5] (.node [v0,v1,v2,v3,v105,v4,v5] (.node [v0,v1,v2,v3,v980,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v154,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v981,v4,v5] (.node [v0,v1,v2,v3,v982,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v151,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v983,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v76,v4,v5] (.node [v0,v1,v2,v3,v984,v4,v5] (.node [v0,v1,v2,v3,v233,v4,v5] (.node [v0,v1,v2,v3,v985,v4,v5] (.node [v0,v1,v2,v3,v55,v5] .nil .nil) (.node [v0,v1,v2,v3,v986,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v345,v4,v5] (.node [v0,v1,v2,v3,v987,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v988,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v365,v4,v5] (.node [v0,v1,v2,v3,v77,v4,v5] (.node [v0,v1,v2,v3,v77,v4] .nil .nil) (.node [v0,v1,v2,v3,v555,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v989,v4,v5] (.node [v0,v1,v2,v3,v990,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v76,v203,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v255,v4,v5] (.node [v0,v1,v2,v3,v991,v4,v5] (.node [v0,v1,v2,v3,v254,v4,v5] (.node [v0,v1,v2,v3,v76,v5] .nil .nil) (.node [v0,v1,v2,v3,v369,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v992,v4,v5] (.node [v0,v1,v2,v3,v993,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v253,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v994,v4,v5] (.node [v0,v1,v2,v3,v995,v4,v5] (.node [v0,v1,v2,v3,v203,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v996,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v83,v4] (.node [v0,v1,v2,v3,v83,v113,v4] .nil .nil) (.node [v0,v1,v2,v3,v83,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v997,v4,v5] (.node [v0,v1,v2,v3,v169,v170] (.node [v0,v1,v2,v3,v113,v4,v5] (.node [v0,v1,v2,v3,v291,v4,v5] (.node [v0,v1,v2,v3,v377,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v290,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v169,v4,v170] (.node [v0,v1,v2,v3,v169,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v169,v5,v170] .nil .nil))) (.node [v0,v1,v2,v3,v998,v4,v5] (.node [v0,v1,v2,v3,v999,v4,v5] (.node [v0,v1,v2,v3,v1000,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1001,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1002,v4,v5] (.node [v0,v1,v2,v3,v1003,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1004,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1005,v5] (.node [v0,v1,v2,v3,v45,v4,v5] (.node [v0,v1,v2,v3,v82,v5] (.node [v0,v1,v2,v3,v82,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v82,v5,v117] .nil .nil)) (.node [v0,v1,v2,v3,v45,v5,v120] (.node [v0,v1,v2,v3,v45,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v179,v5] (.node [v0,v1,v2,v3,v4,v1006,v5] (.node [v0,v1,v2,v3,v4,v1007,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1008,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1009,v5] (.node [v0,v1,v2,v3,v4,v1010,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v60,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v305,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v55,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1011,v5] (.node [v0,v1,v2,v3,v4,v1012,v5] (.node [v0,v1,v2,v3,v4,v1013,v5] (.node [v0,v1,v2,v3,v4,v1014,v5] (.node [v0,v1,v2,v3,v4,v1015,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1016,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1017,v5] (.node [v0,v1,v2,v3,v4,v1018,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v235,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1019,v5] (.node [v0,v1,v2,v3,v4,v1020,v5] (.node [v0,v1,v2,v3,v4,v1021,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v59,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1022,v5] (.node [v0,v1,v2,v3,v4,v368,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1023,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v297,v5] (.node [v0,v1,v2,v3,v4,v1024,v5] (.node [v0,v1,v2,v3,v4,v182,v5] (.node [v0,v1,v2,v3,v4,v256,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1025,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1026,v5] (.node [v0,v1,v2,v3,v4,v1027,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1028,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1029,v5] (.node [v0,v1,v2,v3,v4,v1030,v5] (.node [v0,v1,v2,v3,v4,v1031,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1032,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v248,v5] (.node [v0,v1,v2,v3,v4,v296,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1033,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v44,v5] (.node [v0,v1,v2,v3,v4,v1034,v5] (.node [v0,v1,v2,v3,v4,v215,v5] (.node [v0,v1,v2,v3,v4,v1035,v5] (.node [v0,v1,v2,v3,v4,v1036,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v338,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1037,v5] (.node [v0,v1,v2,v3,v4,v1038,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1039,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v81] (.node [v0,v1,v2,v3,v4,v196,v5] (.node [v0,v1,v2,v3,v4,v367,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1040,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v81,v117] (.node [v0,v1,v2,v3,v4,v81,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v44] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1041] (.node [v0,v1,v2,v3,v4,v5,v1042] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v44,v120] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1043] (.node [v0,v1,v2,v3,v4,v5,v1044] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1045] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v205] (.node [v0,v1,v2,v3,v4,v5,v78] (.node [v0,v1,v2,v3,v4,v5,v1046] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1047] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1048] (.node [v0,v1,v2,v3,v4,v5,v1049] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1050] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1051,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1052] (.node [v0,v1,v2,v3,v4,v5,v260] (.node [v0,v1,v2,v3,v4,v5,v1053] (.node [v0,v1,v2,v3,v4,v5,v1054] (.node [v0,v1,v2,v3,v4,v5,v1055] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v72] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1056] (.node [v0,v1,v2,v3,v4,v5,v80] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1057] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1058] (.node [v0,v1,v2,v3,v4,v5,v556] (.node [v0,v1,v2,v3,v4,v5,v211] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1059] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1060] (.node [v0,v1,v2,v3,v4,v5,v1061] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1062] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1063] (.node [v0,v1,v2,v3,v4,v5,v1064] (.node [v0,v1,v2,v3,v4,v5,v284] (.node [v0,v1,v2,v3,v4,v5,v301] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1065] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v220] (.node [v0,v1,v2,v3,v4,v5,v336] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1066] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v170] (.node [v0,v1,v2,v3,v4,v5,v194] (.node [v0,v1,v2,v3,v4,v5,v376] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1067] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1068] (.node [v0,v1,v2,v3,v4,v5,v1069] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v117] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v72] (.node [v0,v1,v2,v3,v4,v5,v1070] (.node [v0,v1,v2,v3,v4,v5,v1071] (.node [v0,v1,v2,v3,v4,v5,v1072] (.node [v0,v1,v2,v3,v4,v5,v1073] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1074] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1075] (.node [v0,v1,v2,v3,v4,v5,v1076] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1077] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1078] (.node [v0,v1,v2,v3,v4,v5,v1079] (.node [v0,v1,v2,v3,v4,v5,v1080] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1081] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1082] (.node [v0,v1,v2,v3,v4,v5,v1083] .nil .nil) (.node [v0,v1,v2,v3,v4,v78] .nil .nil)))) (.node [v168,v1,v2,v3,v203,v4,v5] (.node [v0,v1,v2,v3,v59,v5] (.node [v0,v1,v2,v3,v4,v211,v220] (.node [v0,v1,v2,v3,v4,v80] .nil .nil) (.node [v0,v1,v2,v3,v60,v5] .nil .nil)) (.node [v199,v89,v1,v2,v3,v4,v5] (.node [v199,v168,v1,v2,v3,v4,v5] .nil .nil) (.node [v199,v1,v2,v102,v3,v4,v5] .nil .nil))) (.node [v37,v1,v2,v3,v4,v5,v220] (.node [v89,v1,v2,v3,v4,v5,v211] (.node [v134,v1,v2,v3,v4,v182,v5] .nil .nil) (.node [v37,v1,v2,v3,v4,v5] .nil .nil)) (.node [v46,v1,v2,v3,v4,v5] (.node [v238,v1,v2,v3,v4,v5,v117] .nil .nil) (.node [v46,v1,v2,v3,v4,v5,v120] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v120] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1084] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1085,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v2,v231,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v0,v87,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v31,v0,v1,v2,v3,v4,v5] (.node [v140,v0,v1,v2,v3,v4,v5] (.node [v104,v0,v1,v2,v3,v4,v5] (.node [v84,v0,v1,v2,v3,v4,v5] (.node [v86,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v94,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v126,v0,v1,v2,v3,v4,v5] (.node [v115,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v118,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v173,v0,v1,v2,v3,v4,v5] (.node [v116,v0,v1,v2,v3,v4,v5] (.node [v150,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v167,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v107,v0,v1,v2,v3,v4,v5] (.node [v153,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v183,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v174,v0,v1,v2,v3,v4,v5] (.node [v98,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v144,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v207,v0,v1,v2,v3,v4,v5] (.node [v184,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v38,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v202,v0,v1,v2,v3,v4,v5] (.node [v92,v0,v1,v2,v3,v4,v5] (.node [v137,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v237,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v64,v0,v1,v2,v3,v4,v5] (.node [v181,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v192,v3,v4,v5] (.node [v0,v245,v1,v2,v3,v4,v5] (.node [v0,v89,v1,v2,v3,v4,v5] (.node [v0,v168,v1,v2,v3,v4,v5] (.node [v0,v138,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v134,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v112,v1,v2,v3,v4,v5] (.node [v0,v238,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v133,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v102,v3,v4,v5] (.node [v0,v1,v219,v2,v3,v4,v5] (.node [v0,v1,v68,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v57,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v129,v3,v4,v5] (.node [v0,v1,v2,v139,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v211] (.node [v0,v1,v2,v3,v4,v182,v5] (.node [v0,v1,v2,v3,v113,v4,v5] (.node [v0,v1,v2,v3,v203,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v169,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v215,v5] (.node [v0,v1,v2,v3,v4,v248,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v196,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v170] (.node [v0,v1,v2,v3,v4,v5,v220] (.node [v0,v1,v2,v3,v4,v5,v284] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v194] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v120] (.node [v0,v1,v2,v3,v4,v5,v117] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v199,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [13, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123278

open PEqualNP.Outside.L_meta_123278 in
theorem PEqualNP.Outside.L_meta_123278 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4007717568 * 2 ^ 32 + 3969949824) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

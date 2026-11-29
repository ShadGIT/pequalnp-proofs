import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83615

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

abbrev W := BitVec 108
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 54 := ((x >>> 54) ^^^ x).setWidth 54
def cuts (ws : List W) : BitVec 54 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 54) ++ (0 : BitVec 54)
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

def differs (i : Fin 54) (w : W) : Prop :=
  w.getLsbD (54+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 54) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 54+i.val < 108 := by omega
  have hi' : i.val < 108 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 54) :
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
  change (cuts ws)[j] = (BitVec.allOnes 54)[j]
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
  · change reachable av (BitVec.allOnes 108 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 108)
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

private def bit (k : Fin 108) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 108) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 108) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#108)[k.val] = false; simp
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
    (row : ∀ j : Fin 108, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
    (width : ins.length = 6) (rejection : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z n ins.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0)) : n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ ins, holds ins.toFinset u := fun u hu =>
    .inr (.inr ⟨u,List.mem_toFinset.mpr hu,.inl rfl⟩)
  have evaluate (k : Fin 108) :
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
    (row : ∀ j : Fin 108, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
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

def v0 : W := 0x3f9c7e38ff8ffc9a61a8c2b61b6
def v1 : W := 0xc8ff8fff31f8fe215c16b8c5a2d
def v2 : W := 0xf0e3f3c7c1ff1dc28b4d1703743
def v3 : W := 0xff03fc07fe0fe3740ef01d682d8
def v4 : W := 0xfffc0007fff003eff0000fdec00
def v5 : W := 0xfffffff8000003ffb7fb6000000
def v6 : W := 0x389c7e38f18ffc8241088286126
def v7 : W := 0xffe3ffc7fffffc1008a41021291
def v8 : W := 0x7fffffc00480497b77f7
def v9 : W := 0xcf7f8dff3e70e158eae5d5b56f5
def v10 : W := 0x731f8fc00480498c5a2d
def v11 : W := 0xc0607e3f007fff7591a8cd68db6
def v12 : W := 0xfe00fc03ff0feb685bd0a6b59b
def v13 : W := 0xfffc0001ffe09bfef012b6ed8
def v14 : W := 0x1801c8a6108c296126
def v15 : W := 0xffff8ffffff003eff4122fdec00
def v16 : W := 0xf1ff3c03e0f1e2d7b4d18ddb43
def v17 : W := 0x37fc73f8cff71d5552e6a5ad8f5
def v18 : W := 0x37038ff8ce08fdceac16b71b62d
def v19 : W := 0x381c7c38f007e3e3d75bafc6d6e
def v20 : W := 0x73e70e000480495b56f5
def v21 : W := 0xc09f823f01801fee6f58dfde36e
def v22 : W := 0xf763f1c7ce7702bb3dbe7a73b9b
def v23 : W := 0x7fff8fc0048049fdfe2d
def v24 : W := 0x7f1fffc0048049fc7f6f
def v25 : W := 0x3fff8000ffc100ef6b0212fd
def v26 : W := 0x3f1c0000700100dbe702139b
def v27 : W := 0x7fffffc0048049dedafd
def v28 : W := 0x7fffffc0048049af7bbf
def v29 : W := 0x38df80000e0100ae5d0212f5
def v30 : W := 0x3fff8000ffc100bedd0213f7
def v31 : W := 0x3ffc0000ffc100ffd10213db
def v32 : W := 0x3fff8000ffc100dbef0213bf
def v33 : W := 0x9c023801801c8a6108c296126
def v34 : W := 0xf1c0c3fc1ff1e3d3cb67703743
def v35 : W := 0x3fffffff0001047fb6fdec00
def v36 : W := 0x3f007c00fe0fe01000a00020090
def v37 : W := 0x3700700731f8fddeebedd8c5a2d
def v38 : W := 0xc8ff8ff80000022114122000000
def v39 : W := 0xfc03f801801c8bf10be296126
def v40 : W := 0xc06381c0ff8fff65d653a2b61b6
def v41 : W := 0xffff8ffffe70036594122d48c00
def v42 : W := 0xfc023801f01c8bf108c296d26
def v43 : W := 0xfc03fffe0fe08bb90b7d682d8
def v44 : W := 0xfc03f801f01c8b710ee297927
def v45 : W := 0xfc03f801f01c8ae10dc297527
def v46 : W := 0xff000007fff0036440000fdec00
def v47 : W := 0xfffff80000009bb7fb6000000
def v48 : W := 0xfffc03fffff003eff10b6fdec00
def v49 : W := 0x89c0e383188fc0040008084024
def v50 : W := 0xf0e3f3c7c1ff1c82090c1203303
def v51 : W := 0xfffc0007fff002ab70000ad6800
def v52 : W := 0xfffffffffe0003ffb7fb6d48000
def v53 : W := 0xf0e3f3c7c1ff1c0008041001201
def v54 : W := 0xff03fc07fe0fe2300cb01860298
def v55 : W := 0xfffffff8fe0fe23114b22020090
def v56 : W := 0xf1c0007fff0022d70000fdec00
def v57 : W := 0xff63fdc7fe7fe2311cb63861a99
def v58 : W := 0xfffffff8fe0fe3ffb7fb6020090
def v59 : W := 0xfffffffffffffe315cb6b8e5abd
def v60 : W := 0xf1c0c383e00e23974b2e8f48bc
def v61 : W := 0xf1c0c383e00e23554b2a8ec8bc
def v62 : W := 0x30807200c18f1c8201080202102
def v63 : W := 0xc8ff8fff31f8fc0048049085225
def v64 : W := 0xfffc0007fff001cae0000796400
def v65 : W := 0xfffff3c7fff003eff3490fdec00
def v66 : W := 0xf1ffff80000023d37fb6000000
def v67 : W := 0xffffffffc1f003ffb7fb6702400
def v68 : W := 0xfffffff83e00e3ffb7fb6868098
def v69 : W := 0xffe00007fff003e680000f4a400
def v70 : W := 0xf0fff3f8000001cbb34b6000000
def v71 : W := 0xff03fc07fe0fe1500ae015202d0
def v72 : W := 0xfffffffffe0fe3751ef23d682d8
def v73 : W := 0x37007007fe0fe1540ae01d682d8
def v74 : W := 0x37000007fff001cee0000fdec00
def v75 : W := 0x37007000ce0701daa3e947325d2
def v76 : W := 0xc8fffff80000023117fb6000000
def v77 : W := 0xc0e3f3c701ff1c000b4d1001343
def v78 : W := 0xffff8ff8000003efb4122000000
def v79 : W := 0xc7e000070ff0000c20000018000
def v80 : W := 0xfffffff80000037516f22000000
def v81 : W := 0x37038ffffff001cee4122fdec00
def v82 : W := 0xf7e3f3c7cfff1dceab4d171b743
def v83 : W := 0x3f9c7e38ff8ffc1040a080a40b4
def v84 : W := 0xf0e3f3c7c1ff1d400a441501241
def v85 : W := 0xc8ff8ff8000002abb51b6000000
def v86 : W := 0xfffc0007fff0036550000dcc800
def v87 : W := 0x37fc73fffe0fe1551ae23d682d8
def v88 : W := 0xfffffff8ce0703ffb7fb65280d0
def v89 : W := 0xc06381c7007003651e563d49a49
def v90 : W := 0x3f007c00fe07e37406f00d680d8
def v91 : W := 0xfffffff8c00703ffb7fb6702542
def v92 : W := 0xf7e00007cff001cea000071a400
def v93 : W := 0xcffc00073ff0022d700008dc800
def v94 : W := 0xcfff8ff80000023d34b26000000
def v95 : W := 0xf8fffff8000003e3975b2000000
def v96 : W := 0xffe3ffc7ffffff740ef41d692d9
def v97 : W := 0xfffc7007fff703eff3490fded42
def v98 : W := 0xfffc0c3ffff0e3eff412afdec2c
def v99 : W := 0xfffc7c3ffff7e3eff75bafded6e
def v100 : W := 0xc0e383c701f81c0008041001201
def v101 : W := 0x381c7c3fc1ff1fe39f5f3703743
def v102 : W := 0xfffffff8ce0003ffb7fb671a400
def v103 : W := 0xc8038c073008e2200c101840208
def v104 : W := 0x3f1ff3c0fe0f1feffb4d1fdff43
def v105 : W := 0x3f007c00fe0fe15402e005280d0
def v106 : W := 0x3f007c07fe0fe01008a01d682d8
def v107 : W := 0x3f007c00fe0fe23404b00868098
def v108 : W := 0x3f03fc00fe0fe0100ef010202d8
def v109 : W := 0x3f9c7e38fe0fe01000a00020090
def v110 : W := 0xfffffff8ff8ffebb75bae2b61b6
def v111 : W := 0x3f9c0007fff0008a60000fdec00
def v112 : W := 0x3f607dc0fe7fe01110a62021891
def v113 : W := 0x3f9c7e38ff8ffc1000a00020090
def v114 : W := 0xfffffff8ff8ffffff7fbe2b61b6
def v115 : W := 0xc7e383c70ff81c1828a45031291
def v116 : W := 0xc8e38fc731f8fe200c141841209
def v117 : W := 0xc8638dc73078e2211c163841a09
def v118 : W := 0xc0fc7c0701ffe3fff0a00ffec90
def v119 : W := 0xc063fffffff00375d7fb6fdec00
def v120 : W := 0xc0ff83f8fe0fe3efb75b6020090
def v121 : W := 0xcfe38fc73ff0fdd28bed17237d3
def v122 : W := 0xc8ff8ff83008e22114122000000
def v123 : W := 0xc8638dc73078e2ab3d1e7a53b0b
def v124 : W := 0xc8ff8fff01f0022114122000000
def v125 : W := 0xffff8ffffff8ffeffc16bfdfe2d
def v126 : W := 0xf0e3f3c0f007e1c2c3498fc6d6e
def v127 : W := 0xf07ff1ffc07f0148ea45d595665
def v128 : W := 0xfffffff8fe0fe37516f225280d0
def v129 : W := 0xff60023ffe701f659108cd48d26
def v130 : W := 0xffff8fffcff003efb412271a400
def v131 : W := 0xfffc0000ce08ffefb804971b62d
def v132 : W := 0xff03fc00cff71f7446f485ad8f5
def v133 : W := 0xffff8fffce7003efb4122f5ac00
def v134 : W := 0xffff8ffffff003e794122f4a400
def v135 : W := 0xff1ffc3ffe0fe3751ef23d682d8
def v136 : W := 0xff9ffe3ffe0fe3740ef01d682d8
def v137 : W := 0xff63fdc001801f75d6f3a296126
def v138 : W := 0xfffffff8fe07e37516f22d680d8
def v139 : W := 0xfffffff8fe0fe37516f22020090
def v140 : W := 0xfffffff8fe0fe23514b22868098
def v141 : W := 0xffff8ffffe00036514122d48000
def v142 : W := 0xfffffc07ffffe3fffef01ffeed8
def v143 : W := 0xffff81c7fff003eff6532fdec00
def v144 : W := 0xfffffffffe0fe37514b22d68090
def v145 : W := 0xfffffff8fe0fe37596f32020090
def v146 : W := 0xffff81c7fff003eff4122fdec00
def v147 : W := 0xffff8c07fff003eff4100fdec00
def v148 : W := 0xffff83c7fff003eff0000fdec00
def v149 : W := 0xffff8ffffff003eff6532fdec00
def v150 : W := 0xfffffffffe0fe3759ef33d682d8
def v151 : W := 0xfffffc07fe0fe3751ef01d682d8
def v152 : W := 0xffffffff007003ffb7fb6d48c00
def v153 : W := 0xf0e3fffffff001d2c7fb6fdec00
def v154 : W := 0xf8fffffff1fffe215c16b8c5a2d
def v155 : W := 0xffe3ffc7fffffdd28bed17237d3
def v156 : W := 0xffffffffc1ff1ddaabed5703743
def v157 : W := 0xf8ffffffc1ff1dc28b4d1703743
def v158 : W := 0xffffffffcff003ffb7fb671a400
def v159 : W := 0xfffff3c7c1ff1dcaab4d1703743
def v160 : W := 0xfffffffffff003fff7fb6fdec00
def v161 : W := 0xf7fff3ffcff71e315cb6b8e5abd
def v162 : W := 0xfffff3c7ffff1dcaeb4d1797743
def v163 : W := 0xf8e3ffc7f1fffdc28b4d1703743
def v164 : W := 0x3f9c7e3fce77009a29ac5a73b9b
def v165 : W := 0xf8fffffff1ffffe3df5fbfc7f6f
def v166 : W := 0x3f9ffff80000009a27fb6000000
def v167 : W := 0xff007c07fe0fe37400a00d68090
def v168 : W := 0xc0ff83f8000003efb75b6000000
def v169 : W := 0xff03fc00fe0fe37406f00020090
def v170 : W := 0xff63fc07fe7fe3759ef01d68ed8
def v171 : W := 0xc06381c7007002211c163841a09
def v172 : W := 0xff63fdc7fe0fe3759ef33d682d8
def v173 : W := 0xff600007fe70036590000d48c00
def v174 : W := 0xfffc023ffff01feff108cfded26
def v175 : W := 0xfffffff8ff8ffc9a61a8c2b61b6
def v176 : W := 0xcf7c00073e70036df0000ddcc00
def v177 : W := 0xc8ff8ff80000036596532000000
def v178 : W := 0xcf7c00073e700148e0000594400
def v179 : W := 0xcf7f8df80000037db6f36000000
def v180 : W := 0xcf7f8df800000158a2e14000000
def v181 : W := 0xfffc7207ffff1feff1080fded02
def v182 : W := 0xfffffff8000001daa3e94000000
def v183 : W := 0xfffffff8c18f1fffb7fb6202102
def v184 : W := 0xf763f1c0ff8ffebb75bae2b61b6
def v185 : W := 0xff63fdc7fe7fe3748ef51d696d9
def v186 : W := 0xf8fffff8c18f1ea3151a2202102
def v187 : W := 0xfffffffffffffddaebedd7b77f7
def v188 : W := 0xf8ffffffc1ff1fe39f5f3703743
def v189 : W := 0xf7600007ce7003efb0000f5ac00
def v190 : W := 0xf7600007ce7002ab30000a52800
def v191 : W := 0xfffffff8ce0703ffb7fb6232192
def v192 : W := 0xfffffff8000002bb35ba6000000
def v193 : W := 0xff63fdc7fe7fe3751ef63d69ad9
def v194 : W := 0xfffc0e3ffff8ffeff0008fdec24
def v195 : W := 0xff8ffc00400082b61b6
def v196 : W := 0xc06381c00000036596532000000
def v197 : W := 0x3000e000400088c482c
def v198 : W := 0xf0e3f3c0c00701c283490702542
def v199 : W := 0x8fc000804900122d
def v200 : W := 0xfffc0000ce0003efb000071a400
def v201 : W := 0x8a21084212102
def v202 : W := 0x1801c0040008296126
def v203 : W := 0xff63fdc00000037596f32000000
def v204 : W := 0x1f01c0040048085825
def v205 : W := 0xff03fc00ce07037406f005280d0
def v206 : W := 0x1f8fc0048049085a2d
def v207 : W := 0xfe0fe00000000020090
def v208 : W := 0x3188fc0040008084024
def v209 : W := 0x3f9c7e3ffffffc9a69acdaf7bbf
def v210 : W := 0x3008fc00480498c5a2d
def v211 : W := 0x3188fc004804908522d
def v212 : W := 0x3f9c7e3ffffffc9a69acd7b77f7
def v213 : W := 0xff8ffc00480492b73f7
def v214 : W := 0xc06381c70070036596532d48c00
def v215 : W := 0xff8ffc00480492b73bf
def v216 : W := 0x701f01c00480498c5a2d
def v217 : W := 0x70070000008041841a09
def v218 : W := 0x3f9c7e38ce07009a21a84232192
def v219 : W := 0x7e38000ffc1009acd0213bf
def v220 : W := 0x731f00000400008c4800
def v221 : W := 0xfffc0007fff8ffeff8049fdfe2d
def v222 : W := 0x73008e00008001840208
def v223 : W := 0xff03fc07ffffff744ef49dedafd
def v224 : W := 0x701f81c0048049085a25
def v225 : W := 0x73070e000480498c5a2d
def v226 : W := 0x731f8fc0048049085225
def v227 : W := 0x7e38000ffc1001a8c0201b6
def v228 : W := 0xc06000070070036590000d48c00
def v229 : W := 0x3fc00000ffc100ef490212fd
def v230 : W := 0x3f3c0000f1c000b4d1001343
def v231 : W := 0xf1c00003e00022d700008dc800
def v232 : W := 0x38ff80008fc000c16b00122d
def v233 : W := 0x37000000ce0001cea000071a400
def v234 : W := 0x3fc00000fe0100ef010202d8
def v235 : W := 0xfc000001f0008bf0000296c00
def v236 : W := 0x9c023801f01c8a610cc297927
def v237 : W := 0x37007000000001dea3e94000000
def v238 : W := 0xc0038007000003640e501d48248
def v239 : W := 0xfc03f801f01c015006a085825
def v240 : W := 0x37007000ce07015402e005280d0
def v241 : W := 0xe003c001f01c82810d0203503
def v242 : W := 0xf000c003e00e23404b00868098
def v243 : W := 0x701f81c0008041001201
def v244 : W := 0xf0e3f3c7f1fffdc2cb4d9fc7f6f
def v245 : W := 0xfffffffffffffebb7dbefaf7bbf
def v246 : W := 0xf1c00073ff0022d700008dc800
def v247 : W := 0xf1c0c383e00e01860a0c0b40b4
def v248 : W := 0xc06381c7007001408a451501641
def v249 : W := 0x37007000ce0001dea3e9471a400
def v250 : W := 0x37007000c00701dea3e94702542
def v251 : W := 0x37007000ce07009a21a84232192
def v252 : W := 0x37007000ce0701dea3e945280d0
def v253 : W := 0x37007000ce0701dea3e94232192
def v254 : W := 0xff9ffe3fff8ffffe6ff8dffe3fe
def v255 : W := 0x3f007c07fe0fe01008a01860298
def v256 : W := 0xc8ff8fff007002211c163841a09
def v257 : W := 0xc8fc000731f00221500008c4800
def v258 : W := 0x3f9c0007fff0008a60000ad6800
def v259 : W := 0x3f9c0000ff80008a60000296000
def v260 : W := 0xfffc7e3ffffffffff1a8cffedb6
def v261 : W := 0xffffffffffffff755ef6bdedafd
def v262 : W := 0xc8ff8ff80008fe211c16b00122d
def v263 : W := 0xc8ff8ff83000e2215412a8c482c
def v264 : W := 0xc8ff8ff801f01e215416a085825
def v265 : W := 0xc8ff8ff83188fe215412a084024
def v266 : W := 0xf0e00007c1f001c280000702400
def v267 : W := 0xfffff3c7ffff1feffb4d1fdff43
def v268 : W := 0xc8ff8fff3008e2211c123840208
def v269 : W := 0xc8ff8fff01f81e211c163001201
def v270 : W := 0xc8ff8fff31f00221541228c4800
def v271 : W := 0xf003f007c00f01400a401500240
def v272 : W := 0xffe3ffc7fffffff68ffd1f6b7db
def v273 : W := 0xff000007fff0036440000dcc800
def v274 : W := 0xff000007fe00036400000d48000
def v275 : W := 0x81c0c383000e2215412a8c482c
def v276 : W := 0x30007000c00701c283490702542
def v277 : W := 0xfffc0007fff8ffeff0008fdec24
def v278 : W := 0xff03fc00fe0fe37406f005280d0
def v279 : W := 0xff03fc00fe07e37406f00d680d8
def v280 : W := 0xfffc0007cff003efb000071a400
def v281 : W := 0xfffc0007ce7003efb0000f5ac00
def v282 : W := 0xfffc0007fff0e3eff0008fdec2c
def v283 : W := 0xff03fc07ffffff740ef41d692d9
def v284 : W := 0xfffff3c7fff703eff3490fded42
def v285 : W := 0xff03fc07fe7fe3740ef41d69ad9
def v286 : W := 0x731f8fc0048049dcde2d
def v287 : W := 0xc8ff8ffffffffe215c16bdedafd
def v288 : W := 0xc8ff8ffffff8fe215c16bfdfe2d
def v289 : W := 0xc8ff8ffff1fffe215c16bfc7f6f
def v290 : W := 0xc8ff8ffffffffe215c16baf7bbf
def v291 : W := 0x731f8fc0048049ad7b2f
def v292 : W := 0x731f8fc0048049ac7f2f
def v293 : W := 0x731f8fc0048049dc5e6d
def v294 : W := 0x731f8fc0048049ad7e2d
def v295 : W := 0x731f8fc0048049dcda6d
def v296 : W := 0x7c1ff1c0008041703743
def v297 : W := 0xf1c0c380000023d34b26000000
def v298 : W := 0x731fffc00480498e5bbf
def v299 : W := 0x731fffc00480498c5b6f
def v300 : W := 0x731f8fe215c16b8c5a2d
def v301 : W := 0x731fffc00480498e5afd
def v302 : W := 0x73ff8fc00480498edabd
def v303 : W := 0x73ff8fc00480498dda2d
def v304 : W := 0x73ff8fc00480498f5abd
def v305 : W := 0xf1c0c383e00e23d34b26868098
def v306 : W := 0x7fe0fe00008001d682d8
def v307 : W := 0x7f1f8fc0048049fc7e2d
def v308 : W := 0x7c1ff1c0048049797767
def v309 : W := 0x7c1ff1c0048049787f67
def v310 : W := 0x7f1fffc0048049ac7b2f
def v311 : W := 0x7f1fffc0048049787767
def v312 : W := 0x7f1fffc0048049dc5a6d
def v313 : W := 0xfc03f80000008bb10b6000000
def v314 : W := 0x7fff0000040000fdec00
def v315 : W := 0x3fff80000001007fb6000000
def v316 : W := 0xc063fff80000037597fb6000000
def v317 : W := 0xf0e3fff8000001d287fb6000000
def v318 : W := 0x7fff8fc0048049dcda2d
def v319 : W := 0x7fff8fc0048049ad7a2d
def v320 : W := 0x7fffffc00480492b73b7
def v321 : W := 0x7fffffc00480498e5abd
def v322 : W := 0xf0e3f3c7fffffdc2cb4d97b77f7
def v323 : W := 0x7fffffc0048049fffefd
def v324 : W := 0x7fffffc0048049feffff
def v325 : W := 0x7fffffc0048049fdff6f
def v326 : W := 0x7fffffc0048049fff7ff
def v327 : W := 0x7fffffc0048049ff7fff
def v328 : W := 0x7fffffc0048049fffbff
def v329 : W := 0x7c00000fe01000a00020090
def v330 : W := 0xc0fc000701f003eff0000fdec00
def v331 : W := 0x7fffffc0048049fffff7
def v332 : W := 0x7fffffc0048049ffffbf
def v333 : W := 0x23800001c000108c000126
def v334 : W := 0x3f9ffff8ff8ffc9a6dbef2b73bf
def v335 : W := 0x3f9ffff8ff8ffc9a6bedd2b73f7
def v336 : W := 0x38ff80000000004122000000
def v337 : W := 0x7e38ff8ffc1041a8c2b61b6
def v338 : W := 0x7e38000ffc1009acd0213f7
def v339 : W := 0x38fff31f8fc004c16b8c5a2d
def v340 : W := 0xc8ffffff31fffe315dbef8e5bbf
def v341 : W := 0x37007000ce0701cea349071a542
def v342 : W := 0x38ff80008fc100cb6b0212bd
def v343 : W := 0xc8ffffff31fffe315ef6b8e5afd
def v344 : W := 0x38ff80008fc100cb6f0212bd
def v345 : W := 0xf1c0c383e00e22d7412a8dc82c
def v346 : W := 0xff03fffffe0fff740ef6bd692fd
def v347 : W := 0xf0e3ffffc1fffdd28bedd7237f7
def v348 : W := 0xf0e3ffc7c1fffdd28ffd17237db
def v349 : W := 0x3f3c0000f1c100bed50213d3
def v350 : W := 0x3f3c0000f1c100bed10213d3
def v351 : W := 0xfc03f801f0008bf10b6296c00
def v352 : W := 0xff03ffc7fe0fff740ffd1d693db
def v353 : W := 0x3fdc0000fe0100ef630212d9
def v354 : W := 0x3fc00000ffc100ef410213db
def v355 : W := 0x3fdc0000fe0100ef510212d9
def v356 : W := 0x3ffc0000ffc100ef410212d9
def v357 : W := 0x3ffc0000ffc100bed10213d3
def v358 : W := 0xf0e00007fff001c2c0000fdec00
def v359 : W := 0xc0600007fff00365d0000fdec00
def v360 : W := 0x3fff8000ffc1009acd0213b7
def v361 : W := 0x3fff8000ffc100cb6b0212bd
def v362 : W := 0x3f1c0000fe0003eff0000fdec00
def v363 : W := 0x3fff8000ffc100ffff0213bf
def v364 : W := 0x3fff8000ffc100ffef0213ff
def v365 : W := 0x3fff8000ffc100ffdd0213ff
def v366 : W := 0x3fff8000ffc100fffb0213ff
def v367 : W := 0x3fff8000ffc100fff70213db
def v368 : W := 0x3fff8000ffc100ffff0212fd
def v369 : W := 0x1c0038000000086000c094024
def v370 : W := 0xf063f1c7c07f01408a451501641
def v371 : W := 0xfffc0000000003efb0000000000
def v372 : W := 0x3fff8000ffc100ffff0213ff
def v373 : W := 0x3fff8000ffc100ffff0213f7
def v374 : W := 0x6001c00070000110062001801
def v375 : W := 0x1ffff80000001937fb6000000
def v376 : W := 0x1c00380000008a6108c296126
def v377 : W := 0x80020731f8fc00480498c5a2d
def v378 : W := 0x80020001801c8201080202102
def v379 : W := 0xf0fff3ffc1ff1dcaeb4dd797767
def v380 : W := 0x9c023801801c0040008084024
def v381 : W := 0xc8ff8fff31f8feab7d1efad7b2f
def v382 : W := 0x9c02380000008a21084000000
def v383 : W := 0xfffffff801801ffff7fbe296126
def v384 : W := 0x9ffff80000009a27fb6000000
def v385 : W := 0x3f007e38fe0ffc1001a8c0201b6
def v386 : W := 0x3f007c00fe0fe09a21a84232192
def v387 : W := 0x3f007c00ff8ffc1040a082b61b6
def v388 : W := 0x3f807e00ff8ffc9201a80222192
def v389 : W := 0x3f1c7c38fe0fe01860a0c0b40b4
def v390 : W := 0x9c00000180008a60000296000
def v391 : W := 0xc8ff8ff8000002ab351a6000000
def v392 : W := 0x3f9c7e38fe0fe09a21a84020090
def v393 : W := 0x3f9c7c00ff8fe09a60a002b6090
def v394 : W := 0x3f9c7e380000009a21a84000000
def v395 : W := 0xffffffff31f8fffffffff8c5a2d
def v396 : W := 0xf063f1c7c1ff1d408a451703743
def v397 : W := 0xf0e3f3c0000001c283490000000
def v398 : W := 0xffffffffc1ff1fffbfff7703743
def v399 : W := 0xf0e3f3c7c1ff1d408a451501641
def v400 : W := 0xff600007fe7003efb0000f5ac00
def v401 : W := 0xfffffffffe7003ffb7fb6d48c00
def v402 : W := 0xff7c0007fe70036df0000ddcc00
def v403 : W := 0xff600007fff00365d0000fdec00
def v404 : W := 0xff7ffdf80000037db6f36000000
def v405 : W := 0xffe00007fff003e790000f4ac00
def v406 : W := 0xfffc0007fe7003efb0000d48c00
def v407 : W := 0xfffffff80000037596f32000000
def v408 : W := 0xfffc0007fff00365d0000dccc00
def v409 : W := 0xfffffff8000003ffb7fb6212102
def v410 : W := 0xfffffff801801fffb7fb6202102
def v411 : W := 0xf0fff3f8000001caa3494000000
def v412 : W := 0xfffc0007fff003eff1084fded02
def v413 : W := 0xfffc023ffff003eff1084fdec00
def v414 : W := 0xfffc003ffff003eff000cfdec24
def v415 : W := 0xfffc0007fff01feff0008fded26
def v416 : W := 0xfffc0207fff01feff1080fded02
def v417 : W := 0xfffc023ffff01feff0008fdec24
def v418 : W := 0xf0fff3ffc1ff1dcaab4d5703743
def v419 : W := 0xf0e3f3c7c1ff1dcaab4d5713743
def v420 : W := 0x3ffc7ff8fffffc9ae1adc2b75b7
def v421 : W := 0x3ffc7e38fffffc9bf1a8c2b6db6
def v422 : W := 0x3ffc7ff8ff8ffc9bf1abe2b61b6
def v423 : W := 0x3ffc7ff8fffffc9b71aee2b79b7
def v424 : W := 0x9c023801801c8ae109c296126
def v425 : W := 0xc06381c7007003648e551d49649
def v426 : W := 0xc0638007007003659e501d48e48
def v427 : W := 0xc06381c7000003659e533d48248
def v428 : W := 0x9c023801801c8ae108c296526
def v429 : W := 0x9c023801801c8b710ae296926
def v430 : W := 0x9c023801801c8b7108c296926
def v431 : W := 0x9c023801801c8ae109c296526
def v432 : W := 0x9c023801801c8b710ae296126
def v433 : W := 0x9c023801f01c8a6108c296d26
def v434 : W := 0x9c023801881c8a6108c296126
def v435 : W := 0x9c023801f01c8a610cc297527
def v436 : W := 0x9c03f801801c8a610ee297127
def v437 : W := 0x9c03f801801c8a610be296126
def v438 : W := 0x9c0238ff8ffc8a6108c2b61b6
def v439 : W := 0x9c03f801801c8a610dc297127
def v440 : W := 0x9c7e38018ffc9a61a8c2b61b6
def v441 : W := 0xff000007fe0fe36408001d682d8
def v442 : W := 0xfc023801f01c8b7108c296926
def v443 : W := 0xfc023801801c8bf108c296126
def v444 : W := 0xfc023801f01c8ae108c296526
def v445 : W := 0xfc03f80000000110022000000
def v446 : W := 0xf000c07fe0fe2340cb01d682d8
def v447 : W := 0xfc03f801801c8b710ae296126
def v448 : W := 0xfc03f801801c8ae109c296126
def v449 : W := 0xff000007fe70036400000d48c00
def v450 : W := 0xfffc03fffff01feff10befded26
def v451 : W := 0xfc03f801f01c8a610cc297127
def v452 : W := 0xfc03f801f01c8bf10ee297d27
def v453 : W := 0xfc03f801f01c8bf10be296d26
def v454 : W := 0xfc03f801f01c8bf10dc297d27
def v455 : W := 0xfc03f801f01c8bf10fe297d27
def v456 : W := 0xfc03f801f01c8bf10fe297527
def v457 : W := 0xfc03f801f01c8bf10fa297d27
def v458 : W := 0xfc03f801f01c8bf10fe297927
def v459 : W := 0xff03fc000000037406f00000000
def v460 : W := 0xfc03ff31f8fc015806b8c5a2d
def v461 : W := 0xfff3f80000008bb34b6000000
def v462 : W := 0xff83f80000008bb75b6000000
def v463 : W := 0xfffffffffe0fe3ffbffb7d682d8
def v464 : W := 0xff8ff80000000114122000000
def v465 : W := 0xff8ff80000008bb51b6000000
def v466 : W := 0xfffff80000001117fb6000000
def v467 : W := 0x8000c0731f8fc00480498c5a2d
def v468 : W := 0x70000000e00001820a04030090
def v469 : W := 0x7000007fff0000c60000fdec00
def v470 : W := 0x8000c003008e00000000000000
def v471 : W := 0x81c0c380000022114122000000
def v472 : W := 0x8000c0731f8fe204c1498c5a2d
def v473 : W := 0x30007007c1ff1dc28b4d1703743
def v474 : W := 0x81f8ff80000022114122000000
def v475 : W := 0xcfff8fff3ff8fe397cb6f8f5abd
def v476 : W := 0xcfff8fff3ff8fe355cb6b8edabd
def v477 : W := 0x81c0c383000e23154b2e8e48bc
def v478 : W := 0x81c0c383000e23154b2a8e48bc
def v479 : W := 0x81c0c3f31f8fe215c16b8c5a2d
def v480 : W := 0x89c0e3801801c8a6108c296126
def v481 : W := 0x81ffff80000023117fb6000000
def v482 : W := 0x81f8ff83008fe215c16b8c5a2d
def v483 : W := 0x89c0e380000000000000000000
def v484 : W := 0xc0ff83ff01f01e215c16b8c5a2d
def v485 : W := 0xfffffffffffffc9a69acd2b73b7
def v486 : W := 0x89c7e38318ffc1041a8c0a41b6
def v487 : W := 0x89c0e383188fc8a6108c296126
def v488 : W := 0x89c0e3f31f8fc00480498c5a2d
def v489 : W := 0x89c0e38ff8ffc00400082b61b6
def v490 : W := 0x89ffff80000001007fb6000000
def v491 : W := 0x89f8ff83188fc004c16b08522d
def v492 : W := 0x89f8ff80000000004122000000
def v493 : W := 0xf000007fff0022440000fdec00
def v494 : W := 0xf1c00073e70022d70000ddcc00
def v495 : W := 0xf000c073ff8fe344cb498edabd
def v496 : W := 0xc0e383c701f81c82890d1203703
def v497 : W := 0xc0e383c701f01dc28b4d1703743
def v498 : W := 0xff1ffc3ffe0fe3755ef2bdecafc
def v499 : W := 0x3083f3c0c18f1c820b4d1203343
def v500 : W := 0xf1c00000000022d30000000000
def v501 : W := 0x3003f3c0c00f1dc28b4d1703743
def v502 : W := 0xf0e3f3c0000f1dc28b4d1001343
def v503 : W := 0xf1c0007fff0000860000fdec00
def v504 : W := 0xf0e00007c1ff1dc288041703743
def v505 : W := 0x30807207c1ff1c82090c1703743
def v506 : W := 0xf000c003e00e01000a00020090
def v507 : W := 0xf1c0c383e00e23154b2a8e48bc
def v508 : W := 0x3f9c7e38ff8ffebb75baeaf69be
def v509 : W := 0xf1c0c383e00e23d74b2e8ec8bc
def v510 : W := 0xf1c0c383e00e23d74b2a8fc8bc
def v511 : W := 0xf1c0c38ff8ffc1860a0c2b61b6
def v512 : W := 0xf1c0c383e00e23d74b2e8fc8b4
def v513 : W := 0xf1c0c383e00e23d74b2e8f48bc
def v514 : W := 0xf1c0c383e00e23d74b2e8fc8bc
def v515 : W := 0xf9c0e383f80fc9a61a8c2b61b6
def v516 : W := 0xf1f8df80000023d36f36000000
def v517 : W := 0xf1c7e383e0ffc1861a8c0b41b6
def v518 : W := 0xf1f8ff83e08fe2d7c16b8dda2d
def v519 : W := 0xf1f8ff80000023d34b26000000
def v520 : W := 0xf1ffff80000001827fb6000000
def v521 : W := 0xffffff8000002bfb7fb6000000
def v522 : W := 0xf9c0e383f88fc1860a0c0b40b4
def v523 : W := 0xffc0007fff002aff0000fdec00
def v524 : W := 0xf7e3f3c7cfff1ddaabed57337d3
def v525 : W := 0x30007000c00f000000000000000
def v526 : W := 0x30007007f1fffdc2cb4d9fc7f6f
def v527 : W := 0x30807e38c18ffc9201a8c2221b6
def v528 : W := 0x30807200ff8ffc82410882b61b6
def v529 : W := 0x30807207f1fffc82490c9ac7b2f
def v530 : W := 0x37000007fff0008a60000fdec00
def v531 : W := 0x309c7238c18f1c8a6108c296126
def v532 : W := 0x37000007ce7001cea0000f5ac00
def v533 : W := 0x37000007cff001cea000071a400
def v534 : W := 0x37000007fff0014440000fdec00
def v535 : W := 0x3f9c7e38ff8ffddae3e9c7b65f6
def v536 : W := 0x37007000ce07001000a00020090
def v537 : W := 0x37000007fff8fdcee8049fdfe2d
def v538 : W := 0xc0ff83ff01f81c015806b085a25
def v539 : W := 0x37007000ce0701d683e9072a5d2
def v540 : W := 0x37007000ff8ffc9a61a8c2b61b6
def v541 : W := 0x37007000ce0701dea3e9472a5d2
def v542 : W := 0xc8ff8ff80000022514122000000
def v543 : W := 0xfffffff8ce0703ffb7fb67325d2
def v544 : W := 0x37007000ce0701dea1a8473a592
def v545 : W := 0x37007000fe07e15402e00d680d8
def v546 : W := 0x37007000ce0701dea3e9473a592
def v547 : W := 0x37007000ce0701dea3e947325d2
def v548 : W := 0x37007000ce0701dea3e9473a5d2
def v549 : W := 0x37007000fe0fe01000a00020090
def v550 : W := 0x37007000fe0fe15402e005280d0
def v551 : W := 0x37007007fe0fe01008a01d682d8
def v552 : W := 0xc06381c00000022114122000000
def v553 : W := 0x37fc0007fff001cff0000fdec00
def v554 : W := 0x37007007fffffd544ae49dedafd
def v555 : W := 0x37007007fffffc9a69acdaf7bbf
def v556 : W := 0x37007007fffffddaebedd7b77f7
def v557 : W := 0x3703fc07fe0fe1540ef01d682d8
def v558 : W := 0x3703f3c0ce0f1dceab4d171b743
def v559 : W := 0x379c7238cf871c9a61a8c2b61b6
def v560 : W := 0x37fffff8000001dfb7fb6000000
def v561 : W := 0x3f000000fe00000000000000000
def v562 : W := 0xfffc7c07ffffe3fff0a00ffec90
def v563 : W := 0x3f9c0238ff801c8a6108c296126
def v564 : W := 0x3f007c000000001000a00000000
def v565 : W := 0x3f000007fff0000040000fdec00
def v566 : W := 0x3f007c00fe07e15402e005280d0
def v567 : W := 0x3f007c00fe07e01000a00020090
def v568 : W := 0x3f007c00fe07e23404b00868098
def v569 : W := 0xfffffff8fe07e3ffb7fb6d680d8
def v570 : W := 0xc0ff83f80000008bb10b6000000
def v571 : W := 0x3f007c07fffffc1048a498e5abd
def v572 : W := 0x3f9c7e3801801c9a61a8c296126
def v573 : W := 0x3f9c0e38ff88fc8a60008296024
def v574 : W := 0x3f9c7e38000ffc9a21a8c0201b6
def v575 : W := 0x3f9c7e38c18f1c9a21a84202102
def v576 : W := 0x3f9c7e383188fc9a61a8c084024
def v577 : W := 0xc0ff83f80000022114122000000
def v578 : W := 0xc0e3f3c701ff1dc28b4d1703743
def v579 : W := 0xffff83fffff003eff75b6fdec00
def v580 : W := 0xcffc00073ff003eff0000fdec00
def v581 : W := 0xc8ff8ff8000003efb75b6000000
def v582 : W := 0xc0fffff8000003ffb7fb6000000
def v583 : W := 0xc8ff8fff31f0fe215c16b8c5a2d
def v584 : W := 0xcfff8ff8000003ffb7fb6000000
def v585 : W := 0xf0e3f3c7c1f71dc28b4d1703743
def v586 : W := 0xf0fff3f8000003efb75b6000000
def v587 : W := 0xf7fff3f8000003ffb7fb6000000
def v588 : W := 0xf7fc0007cff003eff0000fdec00
def v589 : W := 0xc0ff8fff01f8fe215c16b8c5a2d
def v590 : W := 0xffe00007fff001c280000702400
def v591 : W := 0xfffc0007fff00221500008c4800
def v592 : W := 0xffff83f8000003efb75b6000000
def v593 : W := 0xfffffff80000023114b22000000
def v594 : W := 0xfffffff83008e3ffb7fb6000000
def v595 : W := 0xfffffff8000fe3ffb7fb6020090
def v596 : W := 0xfffffff83e00e3ffb7fb6020090
def v597 : W := 0xfffffff8c00f03ffb7fb6000000
def v598 : W := 0xfffffff8fe0003ffb7fb6000000
def v599 : W := 0xfffffff8ce0703ffb7fb6020090
def v600 : W := 0xffe3f3c7ffff1dc28b4d1703743
def v601 : W := 0xfffc7007ffff03eff0000fdec00
def v602 : W := 0xfffc0c07fff8e3eff0000fdec00
def v603 : W := 0x3f9c7e3fff8ffc9a69a8dffe3fe
def v604 : W := 0x3f9c7e38ff8ffdde63e8c7be1f6
def v605 : W := 0xffff8ffffff8fe215c16b8c5a2d
def v606 : W := 0x3f9c7e38ff8ffddee3e9c2b61b6
def v607 : W := 0x3f9c7e38ff8ffddee1a8c7be5b6
def v608 : W := 0x3f9c7e38ff8ffebe65b8cafe1be
def v609 : W := 0x3f9ffe38ff8ffc9a6ff8d2b63fe
def v610 : W := 0x3f9c7e3ffffffc9a61a8cffedb6
def v611 : W := 0xff9ffe3fff8fff744ef09dec2fc
def v612 : W := 0xc89f8e3f3188fe204c1098c422c
def v613 : W := 0xc06381c7007003659e573841a09
def v614 : W := 0xc06381c7007003659c163d49e09
def v615 : W := 0xc06381c7007003659e573501641
def v616 : W := 0xff9c7e3fff8ffffe61a8cffe1b6
def v617 : W := 0xff9ffe3fff8ffdda6be8d7b63f6
def v618 : W := 0xff9ffe38ff8ffffe67f8c2b61b6
def v619 : W := 0xff9ffe3fff8ffeba6db8daf63be
def v620 : W := 0x3f007c00fe0fe01004b00020098
def v621 : W := 0xfffffff8ff8ffddae3e9c2b61b6
def v622 : W := 0xfffc7e3ffffffddae1a8c7b65b6
def v623 : W := 0x3f007c00fe0fe01000a00868098
def v624 : W := 0x3f007c00fe0fe01000a005280d0
def v625 : W := 0x3f007c00fe0fe01002e000200d0
def v626 : W := 0x3f007c00fe0fe15400a00528090
def v627 : W := 0x3f007c00fe0fe01400a00028090
def v628 : W := 0x3f007c00fe0fe01008a010202d8
def v629 : W := 0x3f007c00fe0fe15002e005200d0
def v630 : W := 0xc0ff83f8000002abb51b6000000
def v631 : W := 0x3f007c00fe0fe15402e00020090
def v632 : W := 0x3f007c00fe0fe23400a00868090
def v633 : W := 0xfffffff8fe0fe3ffb7fb65280d0
def v634 : W := 0x3f007c00fe0fe23004b00860098
def v635 : W := 0xc0ff83f8000001cbb34b6000000
def v636 : W := 0x3f007c00fe0fe23404b00020090
def v637 : W := 0x3f007c07fe0fe01000a00d68090
def v638 : W := 0x3f007c00fe0fe37406f00d680d8
def v639 : W := 0xfffffff8fe0fe3ffb7fb6868098
def v640 : W := 0x3f007c07fe0fe01008a015202d0
def v641 : W := 0x3f007c07fe0fe3740ef01d682d8
def v642 : W := 0x3f007c07fe0fe1540ae01d682d8
def v643 : W := 0x3f007c07fe0fe2340cb01d682d8
def v644 : W := 0x3f03fc00fe0fe0100ae010202d0
def v645 : W := 0x3f03fc00fe0fe01006f00020090
def v646 : W := 0x3f03fc00fe0fe0100cb01020298
def v647 : W := 0xc06381c7007003619e573d41e49
def v648 : W := 0x3f9c00000000008a20000000000
def v649 : W := 0x3f1c0007fff003eff0000fdec00
def v650 : W := 0x3f03fc00fe0fe2340ef018682d8
def v651 : W := 0x3f03fc00fe0fe1540ef015282d8
def v652 : W := 0x3f03fc07fe0fe0100ef01d682d8
def v653 : W := 0x3f03fc00fe0fe3740ef01d682d8
def v654 : W := 0x3f1c7e38fe0ffc1861a8c0b41b6
def v655 : W := 0x3f1c7c38ff8ffc9a61a8c2b61b6
def v656 : W := 0x3f1c7c38ff8ffc1860a0c2b61b6
def v657 : W := 0x3f1ffff8000003ffb7fb6000000
def v658 : W := 0x3f1c7e38fe0ffc9a61a8c2b61b6
def v659 : W := 0x3f807e00ff8ffc1000a00020090
def v660 : W := 0xfffc7e3ffffffebb71a8caf69b6
def v661 : W := 0x3f9c0007fff0008a60000796400
def v662 : W := 0x3f9c0007fff002af70000fdec00
def v663 : W := 0x3f9c0007fff001cee0000fdec00
def v664 : W := 0x3f9c7200ff8f1c8a61080296102
def v665 : W := 0x3f9ffff8ff8ffc9a67fbe2b61b6
def v666 : W := 0x3f9c7e38fe0ffc9a21a8c0201b6
def v667 : W := 0x3f9c7e38ff8ffc1040a082b61b6
def v668 : W := 0x3ffc0007fff0008bf0000fdec00
def v669 : W := 0x3f9f8ff8ff88fc8a6c16b29722d
def v670 : W := 0x3f9c7e38ff8ffc9a21a84222192
def v671 : W := 0x3f9c7e38ff8ffc8a61088296126
def v672 : W := 0x3f9c7e38ff8ffc1860a0c0b40b4
def v673 : W := 0x3f9c7e38ff8ffc9241a882a61b6
def v674 : W := 0x3f9c7e38ff8ffc9a61a8c0a40b4
def v675 : W := 0x3f9c7e38ff8ffc9a60a082b60b4
def v676 : W := 0x3f9c7e3fc1ff1c9a29ac5703743
def v677 : W := 0x3f9ffff80000009a23e94000000
def v678 : W := 0x3f9ff3c0ff8f1c8a6b4d1297343
def v679 : W := 0x3f9ffff80000009a25ba6000000
def v680 : W := 0x3f9ffff8000001dea7fb6000000
def v681 : W := 0x3f9ffff8000002bf37fb6000000
def v682 : W := 0xc060000731f8ff65d8049dcde2d
def v683 : W := 0x3ffffff80000009bb7fb6000000
def v684 : W := 0xc060000731f8fe21580498c5a2d
def v685 : W := 0xc063f3c7c1ff1d408b4d1703743
def v686 : W := 0xc06381c731f8fe215c16b8c5a2d
def v687 : W := 0xc07f81f80000036db6536000000
def v688 : W := 0xc0e0000731f8fc00480498c5a2d
def v689 : W := 0xc0e0000701f0000000000000000
def v690 : W := 0xf8fffffff1fffea35d1ebac7b2f
def v691 : W := 0xc0e383c00000000000000000000
def v692 : W := 0xc8ffffff31fffe215f5fb8c5b6f
def v693 : W := 0xf8fffffff1fffdc2cb4d9787767
def v694 : W := 0xc0e383c731f8fc00480498c5a2d
def v695 : W := 0xf8fffffff1ffff615e56bdc5a6d
def v696 : W := 0xc0e3f3c701ff1c00090c1001303
def v697 : W := 0xc0e38fff01f8fc000c16b00122d
def v698 : W := 0xc0e3f3c701ff1c000a441001241
def v699 : W := 0xc0fc023f01f01feff108cfded26
def v700 : W := 0xc0e3f3c701ff1c828b4d1203743
def v701 : W := 0xc0e3f3c701ff1d408b4d1501743
def v702 : W := 0xc0e3f3c7c1ff1c000b4d1703743
def v703 : W := 0xc0ff83f80000000110022000000
def v704 : W := 0xc0ff83f80000036596532000000
def v705 : W := 0x3f9c7e38ff8ffc1041a8c0a41b6
def v706 : W := 0xc0ff8fff01f8fc015c16b085a2d
def v707 : W := 0xc0ff83f801801feff75be296126
def v708 : W := 0xc0ff83ff01f01eab7d1efad7b2f
def v709 : W := 0xc0ff83ff01f01dcaeb4dd797767
def v710 : W := 0xc0ff83ff01f81c8a690cd297327
def v711 : W := 0xc800000731f8fe20480498c5a2d
def v712 : W := 0xc76000070e70036db0000d58c00
def v713 : W := 0xc8038c000000022004100000000
def v714 : W := 0xc8038c0731f8fe204c1498c5a2d
def v715 : W := 0xc87f8df80000022114122000000
def v716 : W := 0xc87f8df80000036596532000000
def v717 : W := 0xc8fc00000000022110000000000
def v718 : W := 0xcfff8fff3ff8fe2d7c16b8dda2d
def v719 : W := 0xc8ff8ff80000000000000000000
def v720 : W := 0xc8fc0c3f31f0e2215412a8c482c
def v721 : W := 0xffff8ffffff8ff655c16bdcda2d
def v722 : W := 0xc8fc000731f8fe21580498c5a2d
def v723 : W := 0xc8fc0e3f31f8fe21500088c4824
def v724 : W := 0xc8fc7e3f31fffe3151a8c8e49b6
def v725 : W := 0xc8ff8ff801801eab751ae296126
def v726 : W := 0xf063f1c7c1ff1dc28b4d1703743
def v727 : W := 0xf7e00007fff001cee0000fdec00
def v728 : W := 0xf703f007fe0fe3740ef01d682d8
def v729 : W := 0xf703f007fe0fe1540ae01d682d8
def v730 : W := 0xf7600007fff003eff0000fdec00
def v731 : W := 0xff007007fe0fe3740ae01d682d8
def v732 : W := 0xff000007fff003eee0000fdec00
def v733 : W := 0xff03fc00fe0fe23004b00020090
def v734 : W := 0xffff8ffffff8feab7c16bad7a2d
def v735 : W := 0xfffc0c3ffff003eff4122fdec00
def v736 : W := 0xfffc03fffff003eff0022fdec00
def v737 : W := 0xfffc0e3ffff003eff0000fdec00
def v738 : W := 0xff03fffffe0fe3740ef23d682d8
def v739 : W := 0xff63fdc7fe0fe3751ef23d682d8
def v740 : W := 0xffffffff31f8febb7dbef8c5a2d
def v741 : W := 0xffe3ffc7fe0fe3740ef01d682d8
def v742 : W := 0xcfff8fff31f8fe3d7cb6f8c5a2d
def v743 : W := 0xc8ff8fff31f8ff65de57b8c5a2d
def v744 : W := 0xc8ff8fff31f8feabfd1ff8c5a2d
def v745 : W := 0xc8ffffff31f8fe315ffff8c5a2d
def v746 : W := 0xf8ffffff31f8ffe3df5fb8c5a2d
def v747 : W := 0xffff8fff31f8ffeffc16b8c5a2d
def v748 : W := 0xc8ff8ff80000022194132000000
def v749 : W := 0xffffffff31f8ff755ef6b8c5a2d
def v750 : W := 0xc8ff8ff800000221151b6000000
def v751 : W := 0xc8ff8ff80000022114122840808
def v752 : W := 0xc8ff8ff80000022116532000000
def v753 : W := 0xc8ff8ff8000002a3951b2000000
def v754 : W := 0xc8ff8ff80000022934126000000
def v755 : W := 0xc8ff8ff80000023114b26000000
def v756 : W := 0xc8ff8ff8000002abb4122000000
def v757 : W := 0xc8ff8ff80000036516522000000
def v758 : W := 0xffff8ffffff003eff51b6fdec00
def v759 : W := 0xc8ff8ff80000036196532000000
def v760 : W := 0xc8ff8ff80000036594122000000
def v761 : W := 0xc8ff8ff83000e22114122840008
def v762 : W := 0xc8ff8ff801881e2114122000000
def v763 : W := 0xc8ff8fff0070022114122840800
def v764 : W := 0xc8ff8fff0070036594122d48c00
def v765 : W := 0xc8ff8fff3000022114122840000
def v766 : W := 0xc8ff8fff01f8fe211c16b00122d
def v767 : W := 0xc8ff8fff31f8fc015806b085a25
def v768 : W := 0xc8ff8fff31f8fc00480498c5a2d
def v769 : W := 0xc8ff8fff31f8fc004c16b08522d
def v770 : W := 0xc8ff8fff31f8fe211c163841209
def v771 : W := 0xc8ff8fff31f8fe204c1498c522d
def v772 : W := 0xcf7c0007fff0036df0000fdec00
def v773 : W := 0xc8fffff80000023115ba6000000
def v774 : W := 0xc8ff8fff31f8fe215c16b085225
def v775 : W := 0xc8ff8fff31f8fe21580498c5a25
def v776 : W := 0xc8fffff800000221175b2000000
def v777 : W := 0xc8fffff80000023116f22000000
def v778 : W := 0xcf7c00073e70022d700008dc800
def v779 : W := 0xc8fffff80000037597fb6000000
def v780 : W := 0xc8fffff8000002bbb7fb6000000
def v781 : W := 0xcf6000073e70036590000d48c00
def v782 : W := 0xcf7f8df80000023d34b26000000
def v783 : W := 0xcffc00073ff00225500008cc800
def v784 : W := 0xcf7ffff80000037db7fb6000000
def v785 : W := 0xcffc00073ff00229700008d4800
def v786 : W := 0xcffc00073ff0036df0000ddcc00
def v787 : W := 0xcffc00073ff002aff0000adec00
def v788 : W := 0xcffc0007fff0022d70000fdec00
def v789 : W := 0xc8ff8fff31f8fe215412a8c4824
def v790 : W := 0xcfff8ff83e00e23514b22868098
def v791 : W := 0xcfff8ff80000023934b26000000
def v792 : W := 0xcfff8ff80000023514b22000000
def v793 : W := 0xcfff8ff80000037db6f36000000
def v794 : W := 0xcfff8ff8000002bfb5bb6000000
def v795 : W := 0xcffffff80000023d37fb6000000
def v796 : W := 0xf0e07207c1ff1dc281080702502
def v797 : W := 0xffe3f3c7ffff1fe68b4d1f4b743
def v798 : W := 0xf0e00007f1f8fdc2c8049fc7e2d
def v799 : W := 0xf0e07007c1f701c283490702542
def v800 : W := 0xf0e07e3fc1fffdd281a8c7225b6
def v801 : W := 0xf0fff3ffc1ff1dcbbb4f7703743
def v802 : W := 0xf0e3f3c701ff1dc28b4d1001343
def v803 : W := 0xf0e3f3c0c18f1dc283490202102
def v804 : W := 0xf0e3f3c0ff8ffdc2c34982b61b6
def v805 : W := 0xf0e3f3c7c1f001c283490702400
def v806 : W := 0xf0e3f3c7c1ff1c820b4d1203343
def v807 : W := 0xf0e3f3c7c1ff1c82090c1703743
def v808 : W := 0xf0e3f3c7c1ff1c82890d1203703
def v809 : W := 0xf0e3f3c7c1ff1dc20b4c1703343
def v810 : W := 0xf0e3f3c7c1ff1d400b4d1501343
def v811 : W := 0xf0e3f3c7c1ff1d400a441703743
def v812 : W := 0xf0e3f3c7c1ff1dc28b4d1203303
def v813 : W := 0xf0e3f3c7c1ff1dc2890c1703703
def v814 : W := 0xf0e3f3c7c1ff1dc283490702502
def v815 : W := 0xf0e3f3c7c1ff1dc28a441703641
def v816 : W := 0xf0fff3f8000001c3934b2000000
def v817 : W := 0xf0e3f3c7c1ff1dc28b4d1501241
def v818 : W := 0xcfff8ff80000022d34122000000
def v819 : W := 0xf7e00007cff003efb0000f5ac00
def v820 : W := 0xf7600007ce70036590000d48c00
def v821 : W := 0xf0fffff8000001dbb7fb6000000
def v822 : W := 0xfffff3fffff003eff34b6fdec00
def v823 : W := 0xf7600007ce7001cea000071a400
def v824 : W := 0xf7e00007cff001c68000070a400
def v825 : W := 0xffffffffce7003ffb7fb6f5ac00
def v826 : W := 0xf7e00007cff001caa0000712400
def v827 : W := 0xf8fffff8000001c283490000000
def v828 : W := 0xf7fff3f8000001dfb3eb6000000
def v829 : W := 0xf7fc0007cff001cff000079ec00
def v830 : W := 0xf8ff8ff8000003e394122000000
def v831 : W := 0xf8ff8fffc1f003e394122702400
def v832 : W := 0xfffffffffff003eff75b2fdec00
def v833 : W := 0xf8fffff80000036116522000000
def v834 : W := 0xf8fffff8000002a3151a2000000
def v835 : W := 0xf8fffff8000003ebb75b6000000
def v836 : W := 0xf8fffff8000003e7975b2000000
def v837 : W := 0xffe3fc07ffffe3f68ef01f6a6d8
def v838 : W := 0xf8fffff8c00703e3975b2702542
def v839 : W := 0xff03fc07ffffe3744ef01ffeed8
def v840 : W := 0xfffffc07ffffe3755ef01decad8
def v841 : W := 0xff000007fff0036400000f4a400
def v842 : W := 0xff007c07fe0fe15000a00520090
def v843 : W := 0xff000007fff8ff6448049dcda2d
def v844 : W := 0xff007c00fe0fe37400a00020090
def v845 : W := 0xff007c07fe07e37406f00d680d8
def v846 : W := 0xff007c07fe0fe37402e00d680d0
def v847 : W := 0xff007c07fe0fe23000a00860090
def v848 : W := 0xfffffffffe0fe3ffb7fb6d68090
def v849 : W := 0xff007c07fe0fe37408a01d682d8
def v850 : W := 0xff007c07fe0fe37404b00d68098
def v851 : W := 0xf8fffff8000003f397fb6000000
def v852 : W := 0xff03fc07fe07e3740ef01d682d8
def v853 : W := 0xff03fc003e00e37406f00868098
def v854 : W := 0xff03fc00fe0fe15002e00020090
def v855 : W := 0xff03fc00fe0fe3740ef010202d8
def v856 : W := 0xff03fc00fe0fe37406f00868098
def v857 : W := 0xff03fc07fe00037406f00d48000
def v858 : W := 0xff03fc07fe0fe01008a01020290
def v859 : W := 0xff03fc07fe0fe1500ef015202d8
def v860 : W := 0xff03fc07fe0fe1500ae01d682d8
def v861 : W := 0xff03fc07fe0fe1540ae015282d0
def v862 : W := 0xff03fc07fe0fe2300ef018602d8
def v863 : W := 0xff03fc07fe0fe2300cb01d682d8
def v864 : W := 0xff03fc07fe0fe3640e501d48248
def v865 : W := 0xff03fc07fe0fe2340cb01868298
def v866 : W := 0xff600007fe70036480000d48400
def v867 : W := 0xff03fc07fe0fe3740ef015202d0
def v868 : W := 0xff03fc07fe0fe3740ae01d682d0
def v869 : W := 0xff03fc07fe0fe37406f00d68090
def v870 : W := 0xff03fc07fe0fe3740cb01d68298
def v871 : W := 0xff1c0007fff0036d70000fdec00
def v872 : W := 0xff03fc07fe0fe3740ef01860298
def v873 : W := 0xff1ffff80000037d37fb6000000
def v874 : W := 0xff600007fe70036510000d48800
def v875 : W := 0xff7c0007fe7003eff0000fdec00
def v876 : W := 0xffe00007fff003e6c0000fdec00
def v877 : W := 0xff9c0007fff003ee60000fdec00
def v878 : W := 0xff7ffdf8000003ffb7fb6000000
def v879 : W := 0xff9ffff8000003fe27fb6000000
def v880 : W := 0xffe00007fff0036400000d48000
def v881 : W := 0xfffffffffff003ffb7fb6f4a400
def v882 : W := 0xffe00007fff003eea0000f5a400
def v883 : W := 0xfffc0007007003efb0000d48c00
def v884 : W := 0xff03fc07fe0fe3700ef01d602d8
def v885 : W := 0xff03f007fe0fe3640a401d682d8
def v886 : W := 0xfffc0007fff002ab70000fdec00
def v887 : W := 0xfffc0007c1f003efb0000702400
def v888 : W := 0xfffc00073ff003eff00008dc800
def v889 : W := 0xfffc0007fe0003efb0000d48000
def v890 : W := 0xfffc0007fff0008a60000296000
def v891 : W := 0xfffc0007fff001cee000079e400
def v892 : W := 0xfffc0007fff001cae0000fdec00
def v893 : W := 0xfffc0007fff001cbf0000796c00
def v894 : W := 0xfffc0007fff003e7d0000fcec00
def v895 : W := 0xfffc0007fff002af70000ade800
def v896 : W := 0xfffc0007fff002abf0000ad6c00
def v897 : W := 0xfffc0007fff0036550000fdec00
def v898 : W := 0xfffc0007fff0036d70000ddc800
def v899 : W := 0xfffc0007fff003efb0000f4a400
def v900 : W := 0xfffc0007fff003eee0000fde400
def v901 : W := 0xfffc0007fff003ebf0000fd6c00
def v902 : W := 0xfffc0007fff003ef70000fde800
def v903 : W := 0xfffc0007fff003eff0000ad6800
def v904 : W := 0xfffc0007fff003eff0000796400
def v905 : W := 0xfffffff8000001dea3e94000000
def v906 : W := 0xffff8ff8000003ffb4b26000000
def v907 : W := 0xffff8ff80000036514122000000
def v908 : W := 0xffff8df8000003ffb6f36000000
def v909 : W := 0xffff8ff8000002ab34122000000
def v910 : W := 0xffff8ff8000003efb51b6000000
def v911 : W := 0xffff8ff8000003efb6532000000
def v912 : W := 0xfffffff80000009a21a84000000
def v913 : W := 0xffff8ff8ce0003efb412271a400
def v914 : W := 0xfffff3f8000003efb34b6000000
def v915 : W := 0xfffffff8000001daa7fb6000000
def v916 : W := 0xfffffff8000001dbb3eb6000000
def v917 : W := 0xfffffff8000002bbb5bb6000000
def v918 : W := 0xfffffff8000002bb37fb6000000
def v919 : W := 0xfffffff8000002bf35ba6000000
def v920 : W := 0xfffffff80000037517fb6000000
def v921 : W := 0xfffffff8000003fbb7fb6000000
def v922 : W := 0xfffffff8000003efb75b2000000
def v923 : W := 0xfffffff80000037d36f26000000
def v924 : W := 0xfffffff8000003f797fb2000000
def v925 : W := 0xfffffff8000003ff37fa6000000
def v926 : W := 0xfffffff8000003fea7f94000000
def v927 : W := 0xfffc0007fff003eff0000dcc800
def v928 : W := 0xfffffff8000703ffb7fb6020192
def v929 : W := 0xfffffff8000003ffb7fb6508040
def v930 : W := 0xfffffff8000003ffb7fb6202502
def v931 : W := 0xfffffff8000003ffb6f22000000
def v932 : W := 0xfffffff8000003ffb5ba6000000
def v933 : W := 0xfffffff8000003ffb7fb6212400
def v934 : W := 0xfffffff8000003ffb7fb6500440
def v935 : W := 0xfffffff8000003ffb7fb6848800
def v936 : W := 0xfffffff8000003ffb7fb6840808
def v937 : W := 0xfffffff8000003ffb7fb6508400
def v938 : W := 0xfffffff8000003ffb7fb6848008
def v939 : W := 0xfffffff8000703ffb7fb6000142
def v940 : W := 0xfffffff80000e3ffb7fb6020098
def v941 : W := 0xfffffff8000703ffb7fb60200d0
def v942 : W := 0xfffffff80e0003ffb7fb6028090
def v943 : W := 0xfffffff8000f1fffb7fb6000102
def v944 : W := 0xfffffff8007003ffb7fb6000c00
def v945 : W := 0xfffffff801f003ffb7fb6202400
def v946 : W := 0xfffffff801881fffb7fb6000000
def v947 : W := 0xfffffff80e0003ffb7fb6018000
def v948 : W := 0xfffffff83e0003ffb7fb6848000
def v949 : W := 0xfffffff83000e3ffb7fb6840008
def v950 : W := 0xfffffff80e0003ffb7fb6030090
def v951 : W := 0xfffffff8ce0003ffb7fb6212000
def v952 : W := 0xfffffff8c00703ffb7fb6500040
def v953 : W := 0xfffffff8c00703ffb7fb6202102
def v954 : W := 0xfffffff8c18003ffb7fb6202000
def v955 : W := 0xfffffff8c18f1fffb7fb6702542
def v956 : W := 0xfffffff8ce0702bb35ba6232192
def v957 : W := 0xfffffff8ce0003ffb7fb6508000
def v958 : W := 0xfffffff8ce0701daa3e947325d2
def v959 : W := 0xfffffff8ce07037516f225280d0
def v960 : W := 0xfffffff8ce0703ffb7fb673a1d2
def v961 : W := 0xfffffff8ce0703ffb7fb672a5d2
def v962 : W := 0xfffffff8ce0703ffb7fb671a542
def v963 : W := 0xfffffff8ce0703ffb7fb673a592
def v964 : W := 0xfffffff8ce0703ffb7fb673a4d0
def v965 : W := 0xfffffff8cf8f1fffb7fb6232192
def v966 : W := 0xfffffff8fe0fe3ffb7fb6232192
def v967 : W := 0xfffffff8c00003ffb7fb6702400
def v968 : W := 0xfffffff8000003ffb3e94000000
def v969 : W := 0xfffc00073e7003eff0000ddcc00
def v970 : W := 0xfffffffffe00e3ffb7fb6d68098
def v971 : W := 0xffffffff007003ffb7fb6500400
def v972 : W := 0xffffffff000003ffb7fb6d48000
def v973 : W := 0xffffffff007003ffb7fb6840800
def v974 : W := 0xffffffff300003ffb7fb6840000
def v975 : W := 0xffffffff01f003ffb7fb6000000
def v976 : W := 0xffffffffc00003ffb7fb6500000
def v977 : W := 0xffffffffc1f703ffb7fb6702542
def v978 : W := 0xffffffffc1f003ffb7fb6f4ac00
def v979 : W := 0xffffffffc1ff1fffb7fb6702502
def v980 : W := 0xfffffffffe0003ffb7fb6f5a400
def v981 : W := 0xfffc0007fff003eff2400fdec40
def v982 : W := 0xfffffffffe0703ffb7fb6d680d0
def v983 : W := 0xfffc0007fff003eff1090fded02
def v984 : W := 0xfffc0007fff003eff1094fdec00
def v985 : W := 0xfffc0007fff003eff4122fdec00
def v986 : W := 0xfffc0007fff003eff2410fdec40
def v987 : W := 0xfffc0007fff003eff2410fdec00
def v988 : W := 0xfffc0007fff003eff4100fdec08
def v989 : W := 0xfffc0007fff003eff4122fdec08
def v990 : W := 0xfffc0007fff703eff0000fded42
def v991 : W := 0xfffc0007ffff1feff0000fded02
def v992 : W := 0xfffc003ffff003eff002afdec24
def v993 : W := 0xfffc003ffff003eff0026fdec00
def v994 : W := 0xfffc01c7fff003eff0032fdec00
def v995 : W := 0xfffc0207fff81feff0000fdec00
def v996 : W := 0xfffc03f8000003efb10b6000000
def v997 : W := 0xfffc03c7fff003eff1090fdec00
def v998 : W := 0xfffc0c07fff0e3eff4100fdec08
def v999 : W := 0xfffc0c3ffff0e3eff0008fdec24
def v1000 : W := 0xfffc7007fff703eff1080fded02
def v1001 : W := 0xfffc0e3ffff8ffeff412afdec2c
def v1002 : W := 0xfffc0e3ffff8ffeff108cfded26
def v1003 : W := 0xfffc7007fff003eff3490fdec00
def v1004 : W := 0xfffc7007fff703eff2400fdec40
def v1005 : W := 0xffff8007fff003eff6500fdec00
def v1006 : W := 0xfffc7207fff003eff1080fdec00
def v1007 : W := 0xfffc723fffff1feff108cfded26
def v1008 : W := 0xfffc7207ffff1feff3490fded42
def v1009 : W := 0xfffc7e3fffffffeff1088fded26
def v1010 : W := 0xffff81c7fff003eff2410fdec00
def v1011 : W := 0xffff81c0000003efb6532000000
def v1012 : W := 0xffff8ffffff0e3eff412afdec2c
def v1013 : W := 0xffff8ffffff8ffeff412afdec24
def v1014 : W := 0xfffff007fff003eff2400fdec00
def v1015 : W := 0xff03fc07fe0fe3751ef23d682d8
def v1016 : W := 0xfffff3c7c1ff1fefbb4d1703743
def v1017 : W := 0xfffff3c7fff003eff75b2fdec00
def v1018 : W := 0xfffff3c7ffff1feff3490fded02
def v1019 : W := 0xff03fc07fe0fe3748ef01d686d8
def v1020 : W := 0xff03fc07fe0fe3748ef11d686d8
def v1021 : W := 0xff03fc07fe0fe3748ef11d682d8
def v1022 : W := 0xff03fc07fe0fe3751ef01d68ad8
def v1023 : W := 0xff03fdc7fe0fe3740ef51d692d9
def v1024 : W := 0xff03fc07fe7fe3740ef01d68ed8
def v1025 : W := 0xff03fc07fe0fe3751ef23d68ad8
def v1026 : W := 0xff03fc07fe7fe3740ef41d696d9
def v1027 : W := 0xff03fc3ffe0fe3740ef27d682d8
def v1028 : W := 0xff03fdc7fe0fe3740ef33d682d8
def v1029 : W := 0xff03ffc7fe0fff740ef41d692d9
def v1030 : W := 0xff03fdc7fe0fe3740ef63d692d9
def v1031 : W := 0xfffff3c0000003efb3490000000
def v1032 : W := 0xff63fc07fe0fe3759ef01d682d8
def v1033 : W := 0xff607c07fe7fe37590a00d68c90
def v1034 : W := 0xff63fc07fe7fe3751ef01d68ad8
def v1035 : W := 0xff63fc07fe7fe3748ef01d686d8
def v1036 : W := 0xff63fdc0fe0fe37596f32020090
def v1037 : W := 0xff63fdc7fe0fe3748ef11d682d8
def v1038 : W := 0xff63fdc7fe7fe1508ae515216d1
def v1039 : W := 0xff63fdc7fe7fe3759ef73d69ad9
def v1040 : W := 0xff63fdc7fe7fe3759ef33d68ed8
def v1041 : W := 0xff63fdc7fe7fe3740ef41d692d9
def v1042 : W := 0xff63fdc7fe7fe3759ef63d69ed9
def v1043 : W := 0xff63fdc7fe7fe3759ef51d69ed9
def v1044 : W := 0xff63fdc7fe7fe3759ef73d696d9
def v1045 : W := 0xff83fe07ff8fff740ef01d682d8
def v1046 : W := 0xff63fdc7fe7fe3759ef73d69ed9
def v1047 : W := 0xffe3fc07ffffe3740ef01d682d8
def v1048 : W := 0xffe3ffc7ffffff748ef51d696d9
def v1049 : W := 0xffe3ffc7ffffff751ef63d69ad9
def v1050 : W := 0xffffffffffffff751ef63d692d9
def v1051 : W := 0xfffffffffe7fe3751ef63d69ad9
def v1052 : W := 0xf0e3f3c7c1ff1dcaab4d1713743
def v1053 : W := 0xf0e3f3c7c1ff1dc68b4d1703743
def v1054 : W := 0xf0e3f3c7c1ff1dc68b4d170b743
def v1055 : W := 0xf0e3f3c7c1ff1dcaab4d5703743
def v1056 : W := 0xf0e3f3c7cfff1dc28b4d171b743
def v1057 : W := 0xf7e3f3c7cfff1dcaab4d1713743
def v1058 : W := 0xf7e3f3c7cfff1dc68b4d170b743
def v1059 : W := 0xc8ff8fff31f8fe255c16b8cda2d
def v1060 : W := 0xc8ff8fff31f8fe255c16b8c5a2d
def v1061 : W := 0xcfff8fff3ff8fe255c16b8cda2d
def v1062 : W := 0xc8ff8fff3ff8fe215c16b8dda2d
def v1063 : W := 0x3f9c7e38ff8ffc9ae1a9c2b65b6
def v1064 : W := 0x3f9c7e38ff8ffc9ae1a8c2b65b6
def v1065 : W := 0x3f9c7e38ff8ffc9ae1a9c2b61b6
def v1066 : W := 0x3ffc7e38fffffc9ae1a8c2b65b6
def v1067 : W := 0x3f9c7e38fffffc9a61a8c2b6db6
def v1068 : W := 0x3ffc7ff8ff8ffc9ae1a9c2b61b6
def v1069 : W := 0xc06381c7007003659e573d49649
def v1070 : W := 0xc8ff8fff31f8ff655e56bdcda6d
def v1071 : W := 0xc06381c7007003659e563d49e49
def v1072 : W := 0xc06381c7007003659e573d49e49
def v1073 : W := 0xc06381c7007003659e573d49a49
def v1074 : W := 0xfffc7e3ffffffc9a61a8c2b61b6
def v1075 : W := 0xf7e3f3c7c1ff1dceab4d1703743
def v1076 : W := 0xfffffff8ff8fffffb7fb6222192
def v1077 : W := 0xffc00000080201b6
def v1078 : W := 0x14402400508040
def v1079 : W := 0x8281090202502
def v1080 : W := 0x0
def v1081 : W := 0x8aa0000212400
def v1082 : W := 0x14082410500440
def v1083 : W := 0x8aa1094000000
def v1084 : W := 0x22514122000000
def v1085 : W := 0x22114122840808
def v1086 : W := 0x14482410000000
def v1087 : W := 0x14480000508400
def v1088 : W := 0x22510000848800
def v1089 : W := 0x22404100848008
def v1090 : W := 0xf1c0008041001343
def v1091 : W := 0xfe000080010202d8
def v1092 : W := 0x3e00e00000000868098
def v1093 : W := 0x1f0000040000296c00
def v1094 : W := 0x1f01c0000040203503
def v1095 : W := 0x3e000000400008dc800
def v1096 : W := 0xce070000000005280d0
def v1097 : W := 0xc18f1c0000000202102
def v1098 : W := 0xc007000000000702542
def v1099 : W := 0x3e00e000400080b40b4
def v1100 : W := 0xce07000000000232192
def v1101 : W := 0xce0000000000071a400
def v1102 : W := 0xff80000040000296000
def v1103 : W := 0x70070000008041501641
def v1104 : W := 0x70070000000000d48c00
def v1105 : W := 0x70000000008001d48248
def v1106 : W := 0x7c1f0000000000702400
def v1107 : W := 0x7c00f000008001500240
def v1108 : W := 0x7fe00000000000d48000
def v1109 : W := 0x7ff8ffc0048009ffe3fe
def v1110 : W := 0x7fffffc0040008ffedb6
def v1111 : W := 0x7ffff1c0048041fdff43
def v1112 : W := 0x7fffffc0008041f6b7db
def v1113 : W := 0x7ffffe00048001ffeed8
def v1114 : W := 0xc380000e0000412a00002c
def v1115 : W := 0x3f800001c000006a001025
def v1116 : W := 0x3f800000000010b6000000
def v1117 : W := 0x3c000001c00010d0001103
def v1118 : W := 0xc380000001004b26000000
def v1119 : W := 0xc000000e01004b00020098
def v1120 : W := 0x70000007001002e000200d0
def v1121 : W := 0x70000000001003e94000000
def v1122 : W := 0xe380008fc0000008000024
def v1123 : W := 0xc380000e01000a0c0200b4
def v1124 : W := 0x70000007001001a84020192
def v1125 : W := 0x70000007000003490000142
def v1126 : W := 0x7200000f1c0001080000102
def v1127 : W := 0x7e380000001001a84000000
def v1128 : W := 0x381c0000000000c163001209
def v1129 : W := 0x38000000000000e501000248
def v1130 : W := 0x381c0000000000a451001241
def v1131 : W := 0x381c00000000006532000000
def v1132 : W := 0x38c000008e0000c101000208
def v1133 : W := 0x383c000081c0008041001201
def v1134 : W := 0x3f000000f00000a401000240
def v1135 : W := 0x3f3c00000000003490000000
def v1136 : W := 0x3fc000000001006f00000000
def v1137 : W := 0x3f3c7c1ff1c000b4d1703743
def v1138 : W := 0x3fc07fe0fe0100ef01d682d8
def v1139 : W := 0x3fe38000ffc100ff8d0203fe
def v1140 : W := 0x3fff8000fe0100ffb70202d8
def v1141 : W := 0x3fff8000f1c100fff7001343
def v1142 : W := 0x3fff80008fc100ffff00122d
def v1143 : W := 0x3fff8000ffc000f5fb00136f
def v1144 : W := 0x1c0038000000015002a084824
def v1145 : W := 0x1c00000000000970000094800
def v1146 : W := 0x6000000070000190000000c00
def v1147 : W := 0x1c00380000000930026000000
def v1148 : W := 0x6001c00070000080050001401
def v1149 : W := 0x6001c00000000190032000000
def v1150 : W := 0x80020001881c0000000000000
def v1151 : W := 0x3fff8000ffc1007fbe0201b6
def v1152 : W := 0xfc00000000008bb0000000000
def v1153 : W := 0xe003c001f01c0000040001001
def v1154 : W := 0xe003c00000008281090000000
def v1155 : W := 0xe0000001f0008280000202400
def v1156 : W := 0xe003c7c1ff1c82890d1703743
def v1157 : W := 0xe3f3c001ff1c828b4d1203743
def v1158 : W := 0xfc000001f0000150000084800
def v1159 : W := 0xfc0007fff0008bf0000fdec00
def v1160 : W := 0xfc03c001f01c8bf10d0297d03
def v1161 : W := 0xfc03f801f01c8bf10fe085825
def v1162 : W := 0xfc03f801f01c83d10fa287d27
def v1163 : W := 0xfc03f801f01c8bb10f6203503
def v1164 : W := 0xfc03f801f01c8bf006a297c25
def v1165 : W := 0x70000000000001c20a04000000
def v1166 : W := 0xff8ff801f8fc015c16b085a2d
def v1167 : W := 0x70000000e00001400a00028090
def v1168 : W := 0x70000000e00000c20000018000
def v1169 : W := 0x8000c003000e22004100840008
def v1170 : W := 0x81c000030000221500008c4800
def v1171 : W := 0x81c0c383000e00040008084024
def v1172 : W := 0x89c00003180000040000084000
def v1173 : W := 0x89c0e383188fe215412a8c482c
def v1174 : W := 0xf0000003e00022400000848000
def v1175 : W := 0x8fc0ff831f8fc015006a085825
def v1176 : W := 0x8fc0ff831f0fe215416a8c582d
def v1177 : W := 0xf000c000000023404b00000000
def v1178 : W := 0xf1c0c380000001820a04000000
def v1179 : W := 0xf1c00003e00000860000094000
def v1180 : W := 0xf03fc003e0fe2340ef018682d8
def v1181 : W := 0xf1c0c003e00e23d74b008fc898
def v1182 : W := 0xf1c0c383000e23d74b2e8c482c
def v1183 : W := 0xf1c0c383e00023d74b268dc800
def v1184 : W := 0xf1c0c383e00e23d70a0c8fc8b4
def v1185 : W := 0xf1c0c383e00e23c64b0c8fc0bc
def v1186 : W := 0xf1c0c383e00e23d74b2e0b40b4
def v1187 : W := 0x30007000000001c283490000000
def v1188 : W := 0xffc00003ff002aff0000adec00
def v1189 : W := 0x30000000c00001c280000702400
def v1190 : W := 0xffc0ff8000002bfb5bb6000000
def v1191 : W := 0x30007000c007014002400500040
def v1192 : W := 0x30007000c007008201080202102
def v1193 : W := 0x308072000000008201080000000
def v1194 : W := 0x30800000c180008200000202000
def v1195 : W := 0x30e073c0c1ff1c82810d0203503
def v1196 : W := 0x30807200c18f1dc283490702542
def v1197 : W := 0x30e073c0c1f71dc2834d0703543
def v1198 : W := 0x37000000ce00014400000508000
def v1199 : W := 0x37000000ce00008a20000212000
def v1200 : W := 0x37000000000001cea0000000000
def v1201 : W := 0x370070000000015402e00000000
def v1202 : W := 0x370070000000009a21a84000000
def v1203 : W := 0x37007000ce0701de23e8473a1d2
def v1204 : W := 0x37007e38ce0ffc9a21a8c2321b6
def v1205 : W := 0x37007000ce0701dea2e0073a4d0
def v1206 : W := 0x37fc73f8000001dfb3eb6000000
def v1207 : W := 0x37807200cf8f1c9a21a84232192
def v1208 : W := 0x3703fff8000001dea7fb6000000
def v1209 : W := 0x3703fc00ce0fe1540ef015282d8
def v1210 : W := 0x37fc0000cff001cff000079ec00
def v1211 : W := 0x3f1c7c38fe07e09a61a8c2b61b6
def v1212 : W := 0x3f1c7c38000003ffb7fb6000000
def v1213 : W := 0x3f9c0000ff8ffc8a600082b61b6
def v1214 : W := 0x3f9c0000ff8002af70000ade800
def v1215 : W := 0x3f9c0000ff8001cee000079e400
def v1216 : W := 0x3f9c0c38ff80e09a60a0c2b60b4
def v1217 : W := 0x3f9c7000ff87009a61a842b6192
def v1218 : W := 0x3f9c7e38000002bf35ba6000000
def v1219 : W := 0x3f9c7e38000001dea3e94000000
def v1220 : W := 0x3f9c7e383e00e09a61a8c0b40b4
def v1221 : W := 0x3f9c7e38ff80009a61a84296000
def v1222 : W := 0x3f9c7e38ff8ffebf75bae2b61b6
def v1223 : W := 0x3f9c7e38ff8ffebf71a8cafe9b6
def v1224 : W := 0xc0038007000002200c101840208
def v1225 : W := 0x3ffc0000fff0008bf0000296c00
def v1226 : W := 0x3ffc7ff80000009bb1ab6000000
def v1227 : W := 0xc00000070000036400000d48000
def v1228 : W := 0xc0038007000001400a401500240
def v1229 : W := 0xc00380000000036406500000000
def v1230 : W := 0xc06000000000036590000000000
def v1231 : W := 0xc00380070008000008001000200
def v1232 : W := 0xc003fc07000fe3740ef01d682d8
def v1233 : W := 0xc0038007fe0fe3640e501d682d8
def v1234 : W := 0xc06000070070022110000840800
def v1235 : W := 0xc06000070070014080000500400
def v1236 : W := 0xc06381c00000014082410000000
def v1237 : W := 0xc06381c70070000008041001201
def v1238 : W := 0xc0638fff0078fe211c16b841a2d
def v1239 : W := 0xc06381c7007003659a451d49e41
def v1240 : W := 0xc06381c7c1ff1d408a451703743
def v1241 : W := 0xc063f3c7007f1d408b4d1501743
def v1242 : W := 0xc0e383c701f81e211c163841a09
def v1243 : W := 0xc0e383c701f81d408a451501641
def v1244 : W := 0xc0e383c7c1ff1c0008041703743
def v1245 : W := 0xc80000073000022000000840000
def v1246 : W := 0xc803fc07300fe2300ef018602d8
def v1247 : W := 0xc8038c073008e3640e501d48248
def v1248 : W := 0xc8038fff3008fe200c16b84122d
def v1249 : W := 0xc8038c07fe0fe2200c101d682d8
def v1250 : W := 0xc87f8dff3070e2215c16b8c5a2d
def v1251 : W := 0xc81f8c3f3008e2215c12b8c4a2c
def v1252 : W := 0xc8fc000731f002abf0000ad6c00
def v1253 : W := 0xc8fc000731f00365d0000dccc00
def v1254 : W := 0xc8ff83c731f81e21580418c5a01
def v1255 : W := 0xc8fc03ff31f01e215006a8c5825
def v1256 : W := 0xc8fc0007fff0022150000fdec00
def v1257 : W := 0xc8ff81c731f002215c1638c5a09
def v1258 : W := 0xc8ff8c0731f8e2215c1018c4a08
def v1259 : W := 0xc8ff8fff31f8ff61de57bdc5e6d
def v1260 : W := 0xc8ff8fff31f8fea3dd1fbac7f2f
def v1261 : W := 0xc8ff8fff31f8feabfc16bad7e2d
def v1262 : W := 0xc8ff8fff31f8ff65dc16bdcde2d
def v1263 : W := 0xf0000007c000014000000500000
def v1264 : W := 0xcf038c073e00e3740ef01d682d8
def v1265 : W := 0xcf038c073e08e2340cb01868298
def v1266 : W := 0xf003fc07c00fe1500ef015202d8
def v1267 : W := 0xf003f007c00f01c28b491702742
def v1268 : W := 0xf003f0000000014002400000000
def v1269 : W := 0xf003f007fe0fe1400a401d682d8
def v1270 : W := 0xf003f007c1ff1d400a441703743
def v1271 : W := 0xf003f007c00f03640e501d48248
def v1272 : W := 0xf003f3c7c00f1d400b4d1501343
def v1273 : W := 0xf083f207c18f1dc20b481702342
def v1274 : W := 0xf063f1c7c07701c28b4d1703743
def v1275 : W := 0xf0e00000000001c280000000000
def v1276 : W := 0xf0e3f3c7c00f01c28b491500240
def v1277 : W := 0xf0e00007c1f003e790000f4ac00
def v1278 : W := 0xf0e003c7c1f01dc2810d0703503
def v1279 : W := 0xf0e3f007c1ff01c28a401702640
def v1280 : W := 0xf0e383c7c1f81dc288041703601
def v1281 : W := 0xf0e381c7c1f001c28a451703641
def v1282 : W := 0xf0e3f3c001f01dc2834d0203503
def v1283 : W := 0xf0e3f3c0000003e7975b2000000
def v1284 : W := 0xf0e3f3c7007001c28b4d1501641
def v1285 : W := 0xf0e3f3c701f81dc28b4d1001201
def v1286 : W := 0xf0e3f3c7c1ff1fe79f5f3703743
def v1287 : W := 0xf0e3f3c7c1ff1fe39f5f3f43f4b
def v1288 : W := 0xf0e3f3c7c1ff1fe79b4d1f4bf43
def v1289 : W := 0xf0e3f3c7c1ff1fe68f5d1f4b74b
def v1290 : W := 0xf0e3f3c7fffffdc28b4d1f6b7db
def v1291 : W := 0xf0e3f3c7ffff1dc2cb4d1fdff43
def v1292 : W := 0xf0e3ffffc1fffdc28f5fb70376f
def v1293 : W := 0xf0e3ffffc1ff1dd28fff7703743
def v1294 : W := 0xf0fc0007c1f001cbf0000796c00
def v1295 : W := 0xf703f007ce0703740ef01d682d8
def v1296 : W := 0xf0fff3ffc1ff1dc3db4fb787f67
def v1297 : W := 0xf703f007ce0f01540ae015282d0
def v1298 : W := 0xf763f1c0000003ffb7fb6000000
def v1299 : W := 0xf803fc07f00fe3600e501d40248
def v1300 : W := 0xf7e3f3c7c1ff1ddeabed5703743
def v1301 : W := 0xf7e3f3c0000001dea3e94000000
def v1302 : W := 0xf7e3f3c7cfff1dd68bed172b7d3
def v1303 : W := 0xf8ff8ffff1f8ffe3dc16bfc7e2d
def v1304 : W := 0xf8fc0007f1f003e3d0000fc6c00
def v1305 : W := 0xf8e3ffc7f1ffffe28f5d1f4374b
def v1306 : W := 0xf8fff3c7f1ff1fe3db4d1fc7f43
def v1307 : W := 0xff0000000000036400000000000
def v1308 : W := 0xff000007fe0003eea0000f5a400
def v1309 : W := 0xff000c07fe00e37404b00d68098
def v1310 : W := 0xff007007fe07037402e00d680d0
def v1311 : W := 0xf0fff3c7c1ff1dcbfb4d1797f43
def v1312 : W := 0xff038007fe0003640e501d48248
def v1313 : W := 0xff03f007fe0f03640a401d48240
def v1314 : W := 0xff038c07fe08e3640c101d48208
def v1315 : W := 0xff03fc00000fe3740ef010202d8
def v1316 : W := 0xff03fc00000003fea7f94000000
def v1317 : W := 0xff03fc073008e3740ef01840208
def v1318 : W := 0xff03fc07000003740ef01d48248
def v1319 : W := 0xff03fc07c00f03740ef01500240
def v1320 : W := 0xff03fc07fe0fe3fe2ff85f7a3da
def v1321 : W := 0xff03fc07fe0fe3f68ff91f6a7da
def v1322 : W := 0xff03fc07ff8fff744ef09ffe3fe
def v1323 : W := 0xff03fc07fe0fe3feaff95d682d8
def v1324 : W := 0xff03fc07fe0fe3feaef01f7a6d8
def v1325 : W := 0xff03fc07ffffff740ef41f6b7db
def v1326 : W := 0xff1c0007fe00036d70000ddc800
def v1327 : W := 0xff03fff80000037407fb6000000
def v1328 : W := 0xff03fe3ffe0fff740ff8dd683fe
def v1329 : W := 0xff03fffffe0fe3740ffb7d682d8
def v1330 : W := 0xff1ffc380000037d36f26000000
def v1331 : W := 0xff1ffc07fe0fe37d7ef01dfcad8
def v1332 : W := 0xff1ffc3ffe0fe37c6ef0ddfc2fc
def v1333 : W := 0xff9ffe38000003fe27f84000000
def v1334 : W := 0xff9c0007ff8003ee60000fde000
def v1335 : W := 0xff83fe07ff8ffff60ff81f6a3da
def v1336 : W := 0xff9ffc07ff8fe3fe6ef01ffe2d8
def v1337 : W := 0xff9ffe3ffe0fe3fe2ff85d682d8
def v1338 : W := 0xfffc000001f003eff0000296c00
def v1339 : W := 0xffe3ffc7fe0fe3f68ff91d682d8
def v1340 : W := 0xffe3ffc7c1ff1ff68ffd1703743
def v1341 : W := 0xffe3ffc0000003f687f90000000
def v1342 : W := 0xfffc0000ff8003eff0000296000
def v1343 : W := 0xfffc00003e0003eff00008dc800
def v1344 : W := 0xfffc000731f003eff00008c4800
def v1345 : W := 0xff1ffc3ffe0fe37d3ef27d682d8
def v1346 : W := 0xfffc7007fff003fff3e94fdec00
def v1347 : W := 0xfffc03c7fff01feff10d0fdfd03
def v1348 : W := 0xfffc0007ffffe3eff8001ffeed8
def v1349 : W := 0xfffc0007ffff1feff8041fdff43
def v1350 : W := 0xfffc0007ffffffeff0008ffedb6
def v1351 : W := 0xfffc0c3ffff003fff4b26fdec00
def v1352 : W := 0xfffc03fffff01feff006afdfc25
def v1353 : W := 0xfffc0c38000003ffb4b26000000
def v1354 : W := 0xfffc0c07fff0e3fff4b00ffec98
def v1355 : W := 0xfffc0c3ffff0e3fff0a0cffecb4
def v1356 : W := 0xfffc7000000003ffb3e94000000
def v1357 : W := 0xffff8007fff003effe501fdee48
def v1358 : W := 0xfffc7e38000003ffb1a84000000
def v1359 : W := 0xfffc7007fff703fff2e00ffecd0
def v1360 : W := 0xfffc7007fff703fff1a84ffed92
def v1361 : W := 0xfffc7e3ffff003fff1a84fdec00
def v1362 : W := 0xfffc7e38ff8ffffff1a8c2b61b6
def v1363 : W := 0xffff8c07fff8e3effc101fdee08
def v1364 : W := 0xffff81c7fff003effa451fdfe41
def v1365 : W := 0xffff83c7fff81feff8041fdfe01
def v1366 : W := 0xffff81c7fff003effc163fdfe09
def v1367 : W := 0xfffffc07fff003fff6f00fdec00
def v1368 : W := 0xfffff007ffff03effa401fdee40
def v1369 : W := 0xfffffc07fe0fe3ffbef01d682d8
def v1370 : W := 0xfffffc00000003ffb6f00000000
def v1371 : W := 0xfffffe3ffffffffffff8dffeffe
def v1372 : W := 0xffffffc7fffffffffffd1ffffdb
def v1373 : W := 0xfffffff801f01fffb7ff6203503
def v1374 : W := 0xfffffff8000f1fffbfff7001343
def v1375 : W := 0xfffffff80008ffffbffff00122d
def v1376 : W := 0xfffffff8000fffffb7fbe0201b6
def v1377 : W := 0xfffffff8000fe3ffbffb70202d8
def v1378 : W := 0xfffffff801f003fff7fb6296c00
def v1379 : W := 0xfffffff83e00e3fff7fbe0b40b4
def v1380 : W := 0xfffffff83188fffff7fbe084024
def v1381 : W := 0xfffffff83000e3fff7fbe8c482c
def v1382 : W := 0xfffffff801f01ffff7ffe085825
def v1383 : W := 0xfffffff83e0003fff7fb68dc800
def v1384 : W := 0xffffffff31f003fff7fb68c4800
def v1385 : W := 0xffffffff000003ffbffb7d48248
def v1386 : W := 0xfffffff8ff8003fff7fb6296000
def v1387 : W := 0xffffffff007003ffbfff7841a09
def v1388 : W := 0xffffffff007003ffbfff7501641
def v1389 : W := 0xffffffff3008e3ffbffb7840208
def v1390 : W := 0xffffffff01f81fffbfff7001201
def v1391 : W := 0xffffffffc00f03ffbffb7500240
def v1392 : W := 0xfffffffff1ffffffffffffc7f6f
def v1393 : W := 0xfffffffffffffff7dfffbfeffff
def v1394 : W := 0xfffffffffff8ffffffffffdfe2d
def v1395 : W := 0xffffffffff8ffffffffbfffe3fe
def v1396 : W := 0xffffffffffffe3fffffb7ffeed8
def v1397 : W := 0xffffffffffff1fffffff7fdff43
def v1398 : W := 0xffffffffffffffefff5fbfdff6f
def v1399 : W := 0xfffffffffffffffffbeddfffff7
def v1400 : W := 0xffffffffffffffff7ffeffffbff
def v1401 : W := 0xfffffffffffffffeeffddfff7ff
def v1402 : W := 0xfffffffffffffffbfffffff7fff
def v1403 : W := 0xfffffffffffffffff7fbeffedb6
def v1404 : W := 0xffffffffffffffffbfff7f6b7db
def v1405 : W := 0xfffffffffffffffffffff7b77f7
def v1406 : W := 0xfffffffffffffffffef6bfffefd
def v1407 : W := 0xfffffffffffffffffdbefffffbf
def v1408 : W := 0xfffffffffffffffffffffaf7bbf
def v1409 : W := 0xfffffffffffffffffffffdedafd

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 108, Nat.testBit (3939035336 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v6,v7,v4,v5] .nil .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4lll : BinaryTree (List W) := (.node [v8,v1,v9,v3,v4] (.node [v10,v11,v1,v2,v3] (.node [v10,v12,v0,v1,v4] (.node [v10,v13,v0,v1,v2] (.node [v14,v0,v1,v2,v15] .nil .nil) (.node [v10,v16,v0,v1,v3] .nil .nil)) (.node [v10,v17,v0,v2,v4] (.node [v10,v18,v0,v2,v3] .nil .nil) (.node [v10,v19,v0,v3,v4] .nil .nil))) (.node [v20,v1,v9,v3,v4] (.node [v10,v1,v9,v3,v4] (.node [v10,v21,v1,v2,v4] .nil .nil) (.node [v10,v2,v22,v3,v4] .nil .nil)) (.node [v23,v18,v0,v2,v3] (.node [v24,v19,v0,v3,v4] .nil .nil) .nil))) (.node [v25,v17,v0,v2,v5] (.node [v26,v2,v22,v3,v5] (.node [v27,v17,v0,v2,v4] (.node [v28,v2,v22,v3,v4] .nil .nil) (.node [v29,v1,v9,v3,v5] .nil .nil)) (.node [v30,v1,v9,v3,v5] (.node [v31,v12,v0,v1,v5] .nil .nil) (.node [v32,v2,v22,v3,v5] .nil .nil))) (.node [v33,v34,v0,v1,v4] (.node [v35,v36,v0,v1,v2] (.node [v35,v33,v0,v1,v2] .nil .nil) (.node [v35,v0,v1,v2,v3] .nil .nil)) (.node [v33,v37,v0,v2,v4] (.node [v33,v16,v0,v1,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := (.node [v13,v0,v38,v1,v2] (.node [v39,v40,v1,v2,v4] (.node [v33,v40,v1,v2,v4] (.node [v33,v0,v1,v2,v41] (.node [v33,v19,v0,v4,v5] .nil .nil) (.node [v33,v11,v1,v2,v5] .nil .nil)) (.node [v33,v2,v22,v4,v5] (.node [v33,v1,v9,v4,v5] .nil .nil) (.node [v42,v11,v1,v2,v5] .nil .nil))) (.node [v43,v0,v1,v2,v4] (.node [v44,v2,v22,v4,v5] (.node [v45,v1,v9,v4,v5] .nil .nil) (.node [v43,v0,v1,v2,v46] .nil .nil)) (.node [v13,v47,v0,v1,v2] (.node [v43,v0,v1,v2,v48] .nil .nil) .nil))) (.node [v49,v50,v3,v51,v5] (.node [v49,v36,v50,v4,v5] (.node [v13,v0,v1,v2,v52] (.node [v13,v0,v1,v2,v5] .nil .nil) (.node [v49,v36,v53,v4,v5] .nil .nil)) (.node [v49,v50,v54,v4,v5] (.node [v49,v1,v2,v4,v55] .nil .nil) .nil)) (.node [v56,v34,v0,v1,v3] (.node [v49,v2,v7,v4,v5] (.node [v49,v2,v57,v4,v5] .nil .nil) (.node [v49,v2,v4,v58,v59] .nil .nil)) (.node [v60,v22,v3,v4,v5] (.node [v61,v17,v0,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v33,v18,v0,v2,v5] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrl : BinaryTree (List W) := (.node [v62,v63,v3,v64,v5] (.node [v12,v0,v38,v1,v4] (.node [v16,v36,v0,v1,v5] (.node [v34,v0,v1,v3,v65] (.node [v34,v0,v1,v3,v4] .nil .nil) (.node [v16,v66,v0,v1,v3] .nil .nil)) (.node [v16,v0,v1,v3,v5] (.node [v16,v0,v38,v1,v3] .nil .nil) (.node [v16,v0,v1,v3,v67] .nil .nil))) (.node [v12,v0,v1,v4,v68] (.node [v12,v0,v1,v69,v5] (.node [v12,v0,v1,v70,v4] .nil .nil) (.node [v12,v0,v1,v4,v5] .nil .nil)) (.node [v62,v63,v71,v4,v5] (.node [v62,v36,v63,v4,v5] .nil .nil) .nil))) (.node [v37,v0,v2,v4,v72] (.node [v37,v73,v0,v2,v4] (.node [v74,v0,v1,v2,v55] (.node [v74,v37,v0,v2,v3] .nil .nil) (.node [v75,v9,v3,v4,v5] .nil .nil)) (.node [v37,v0,v2,v3,v4] (.node [v37,v36,v0,v2,v4] .nil .nil) (.node [v37,v0,v2,v3,v15] .nil .nil))) (.node [v18,v0,v76,v2,v3] (.node [v18,v0,v77,v3,v5] (.node [v18,v36,v0,v2,v5] .nil .nil) (.node [v18,v0,v38,v2,v3] .nil .nil)) (.node [v18,v0,v2,v3,v5] (.node [v18,v0,v2,v3,v78] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := (.node [v19,v0,v79,v3,v5] (.node [v17,v0,v2,v4,v80] (.node [v17,v0,v38,v2,v4] (.node [v81,v0,v1,v2,v3] (.node [v18,v0,v82,v3,v5] .nil .nil) (.node [v17,v83,v2,v4,v5] .nil .nil)) (.node [v17,v0,v84,v4,v5] (.node [v17,v0,v85,v2,v4] .nil .nil) (.node [v17,v0,v2,v86,v5] .nil .nil))) (.node [v87,v0,v1,v2,v4] (.node [v17,v0,v2,v4,v88] (.node [v17,v0,v2,v4,v5] .nil .nil) (.node [v17,v89,v2,v4,v5] .nil .nil)) (.node [v19,v36,v0,v4,v5] (.node [v19,v90,v0,v4,v5] .nil .nil) .nil))) (.node [v19,v0,v3,v4,v91] (.node [v19,v0,v92,v3,v5] (.node [v19,v0,v93,v3,v5] (.node [v19,v0,v38,v3,v4] .nil .nil) (.node [v19,v0,v94,v3,v4] .nil .nil)) (.node [v19,v0,v3,v4,v5] (.node [v19,v0,v95,v3,v4] .nil .nil) .nil)) (.node [v19,v0,v96,v4,v5] (.node [v19,v0,v3,v97,v5] (.node [v19,v0,v3,v98,v5] .nil .nil) (.node [v19,v0,v3,v99,v5] .nil .nil)) (.node [v6,v36,v100,v4,v5] (.node [v101,v0,v1,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v18,v0,v2,v3,v102] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v34,v36,v0,v1,v4] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rll : BinaryTree (List W) := (.node [v83,v103,v84,v4,v5] (.node [v104,v0,v1,v3,v5] (.node [v105,v2,v22,v4,v5] (.node [v36,v1,v9,v4,v5] (.node [v36,v40,v1,v2,v4] .nil .nil) (.node [v36,v2,v22,v4,v5] .nil .nil)) (.node [v106,v40,v1,v2,v4] (.node [v107,v1,v9,v4,v5] .nil .nil) (.node [v108,v11,v1,v2,v5] .nil .nil))) (.node [v109,v1,v2,v4,v110] (.node [v111,v40,v1,v2,v3] (.node [v112,v1,v2,v4,v5] .nil .nil) (.node [v109,v0,v1,v2,v15] .nil .nil)) (.node [v113,v1,v2,v4,v5] (.node [v109,v1,v2,v4,v114] .nil .nil) .nil))) (.node [v0,v115,v3,v4,v5] (.node [v83,v1,v2,v4,v58] (.node [v83,v116,v2,v4,v5] (.node [v83,v117,v2,v4,v5] .nil .nil) (.node [v83,v1,v2,v4,v68] .nil .nil)) (.node [v0,v118,v1,v2,v5] (.node [v0,v119,v1,v2,v3] .nil .nil) (.node [v0,v120,v1,v2,v4] .nil .nil))) (.node [v0,v1,v121,v4,v5] (.node [v0,v122,v2,v4,v59] (.node [v0,v123,v2,v4,v5] .nil .nil) (.node [v0,v124,v2,v3,v125] .nil .nil)) (.node [v0,v1,v126,v3,v4] (.node [v0,v1,v127,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := (.node [v0,v1,v2,v4,v128] (.node [v0,v1,v2,v129,v5] (.node [v0,v1,v2,v3,v130] (.node [v0,v1,v2,v3,v131] (.node [v0,v1,v2,v132,v4] .nil .nil) (.node [v0,v1,v2,v3,v133] .nil .nil)) (.node [v0,v1,v2,v3,v134] (.node [v0,v1,v2,v3,v41] .nil .nil) (.node [v0,v1,v2,v135,v15] .nil .nil))) (.node [v0,v1,v2,v4,v55] (.node [v0,v1,v2,v136,v15] (.node [v0,v1,v2,v137,v4] .nil .nil) (.node [v0,v1,v2,v4,v138] .nil .nil)) (.node [v0,v1,v2,v4,v139] (.node [v0,v1,v2,v4,v140] .nil .nil) .nil))) (.node [v0,v1,v2,v141,v142] (.node [v0,v1,v2,v143,v72] (.node [v0,v1,v2,v4,v144] (.node [v0,v1,v2,v4,v145] .nil .nil) (.node [v0,v1,v2,v146,v72] .nil .nil)) (.node [v0,v1,v2,v147,v72] (.node [v0,v1,v2,v148,v72] .nil .nil) .nil)) (.node [v0,v1,v2,v149,v150] (.node [v0,v1,v2,v15,v55] (.node [v0,v1,v2,v15,v151] .nil .nil) (.node [v0,v1,v2,v15,v72] .nil .nil)) (.node [v0,v1,v82,v3,v152] (.node [v0,v1,v2,v65,v72] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v0,v1,v2,v153,v3] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrl : BinaryTree (List W) := (.node [v11,v1,v2,v3,v152] (.node [v0,v154,v155,v4,v5] (.node [v0,v1,v3,v65,v156] (.node [v0,v1,v157,v3,v15] (.node [v0,v1,v82,v3,v158] .nil .nil) (.node [v0,v1,v3,v159,v160] .nil .nil)) (.node [v0,v2,v161,v4,v5] (.node [v0,v1,v3,v162,v67] .nil .nil) (.node [v0,v163,v4,v5,v59] .nil .nil))) (.node [v11,v38,v1,v2,v3] (.node [v164,v1,v2,v3,v4] (.node [v0,v165,v7,v4,v5] .nil .nil) (.node [v166,v11,v1,v2,v3] .nil .nil)) (.node [v11,v1,v2,v3,v5] (.node [v11,v1,v2,v167,v5] .nil .nil) .nil))) (.node [v21,v168,v1,v2,v4] (.node [v40,v1,v2,v3,v143] (.node [v40,v1,v2,v169,v4] (.node [v11,v1,v2,v170,v5] .nil .nil) (.node [v40,v1,v2,v3,v4] .nil .nil)) (.node [v171,v1,v2,v4,v55] (.node [v40,v1,v2,v172,v4] .nil .nil) .nil)) (.node [v21,v1,v2,v4,v58] (.node [v21,v1,v2,v173,v5] (.node [v21,v38,v1,v2,v4] .nil .nil) (.node [v21,v1,v2,v4,v5] .nil .nil)) (.node [v38,v1,v9,v3,v4] (.node [v21,v1,v2,v174,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := (.node [v1,v2,v4,v175,v72] (.node [v1,v9,v3,v64,v5] (.node [v1,v176,v9,v3,v5] (.node [v63,v9,v3,v4,v5] (.node [v177,v2,v22,v3,v4] .nil .nil) (.node [v1,v178,v9,v3,v5] .nil .nil)) (.node [v1,v179,v9,v3,v4] (.node [v1,v180,v9,v3,v4] .nil .nil) (.node [v1,v9,v71,v4,v5] .nil .nil))) (.node [v1,v9,v3,v181,v5] (.node [v1,v9,v3,v4,v5] (.node [v1,v9,v3,v4,v182] .nil .nil) (.node [v1,v9,v3,v4,v183] .nil .nil)) (.node [v1,v2,v184,v3,v4] (.node [v1,v9,v185,v4,v5] .nil .nil) .nil))) (.node [v2,v22,v54,v4,v5] (.node [v50,v22,v3,v4,v5] (.node [v1,v157,v3,v4,v110] (.node [v1,v186,v3,v4,v187] .nil .nil) (.node [v1,v188,v3,v4,v175] .nil .nil)) (.node [v2,v189,v22,v3,v5] (.node [v2,v190,v22,v3,v5] .nil .nil) .nil)) (.node [v2,v22,v3,v4,v191] (.node [v2,v22,v3,v4,v192] (.node [v2,v22,v3,v51,v5] .nil .nil) (.node [v2,v22,v3,v4,v5] .nil .nil)) (.node [v2,v22,v193,v4,v5] (.node [v2,v22,v3,v194,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v38,v2,v22,v3,v4] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v1,v82,v3,v67] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v36,v11,v1,v2,v5] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5llllll : BinaryTree (List W) := (.node [v195,v111,v196,v1,v2,v3] (.node [v197,v0,v1,v198,v3,v4] (.node [v14,v0,v38,v1,v2,v4] (.node [v199,v0,v1,v2,v3,v200] (.node [v201,v0,v117,v2,v4,v5] .nil .nil) (.node [v202,v0,v1,v2,v203,v4] .nil .nil)) (.node [v204,v0,v1,v2,v205,v4] (.node [v14,v0,v1,v2,v4,v5] .nil .nil) (.node [v206,v0,v1,v2,v3,v4] .nil .nil))) (.node [v207,v0,v168,v1,v2,v4] (.node [v208,v209,v1,v2,v3,v4] (.node [v210,v0,v1,v2,v3,v4] .nil .nil) (.node [v211,v0,v1,v2,v3,v4] .nil .nil)) (.node [v195,v36,v196,v1,v2,v4] (.node [v195,v33,v196,v1,v2,v4] .nil .nil) (.node [v195,v106,v196,v1,v2,v4] .nil .nil)))) (.node [v195,v196,v1,v2,v172,v4] (.node [v195,v212,v1,v2,v3,v4] (.node [v195,v0,v1,v2,v3,v15] (.node [v195,v0,v1,v2,v3,v143] .nil .nil) (.node [v195,v0,v1,v2,v3,v65] .nil .nil)) (.node [v195,v196,v1,v2,v3,v4] (.node [v195,v209,v1,v2,v3,v4] .nil .nil) (.node [v195,v196,v1,v2,v3,v143] .nil .nil))) (.node [v213,v0,v1,v2,v3,v4] (.node [v195,v214,v1,v2,v3,v4] (.node [v195,v40,v1,v2,v3,v4] .nil .nil) (.node [v215,v0,v1,v2,v3,v4] .nil .nil)) (.node [v216,v36,v0,v1,v2,v4] (.node [v217,v218,v1,v2,v3,v4] .nil .nil) (.node [v216,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllll : everyKey (rowOK 4 tree_4) tree_5llllll = true := by decide +kernel
def tree_5lllllr : BinaryTree (List W) := (.node [v10,v25,v0,v1,v2,v3] (.node [v10,v219,v0,v1,v2,v3] (.node [v220,v0,v1,v2,v3,v221] (.node [v222,v0,v1,v2,v223,v4] (.node [v224,v0,v1,v2,v3,v4] .nil .nil) (.node [v225,v0,v1,v2,v3,v4] .nil .nil)) (.node [v226,v0,v1,v2,v3,v4] (.node [v226,v0,v63,v2,v3,v4] .nil .nil) (.node [v10,v227,v228,v1,v2,v3] .nil .nil))) (.node [v10,v229,v0,v1,v2,v3] (.node [v10,v230,v231,v0,v1,v3] (.node [v10,v232,v233,v0,v2,v3] .nil .nil) (.node [v10,v234,v235,v0,v1,v2] .nil .nil)) (.node [v10,v30,v0,v1,v2,v3] (.node [v10,v31,v0,v1,v2,v3] .nil .nil) (.node [v10,v32,v0,v1,v2,v3] .nil .nil)))) (.node [v10,v236,v0,v1,v2,v4] (.node [v10,v33,v0,v1,v2,v173] (.node [v10,v33,v36,v1,v2,v4] (.node [v10,v33,v237,v0,v2,v4] .nil .nil) (.node [v10,v33,v0,v38,v2,v4] .nil .nil)) (.node [v10,v33,v0,v1,v2,v174] (.node [v10,v33,v0,v1,v2,v4] .nil .nil) (.node [v10,v33,v238,v1,v2,v4] .nil .nil))) (.node [v10,v239,v240,v0,v2,v4] (.node [v10,v42,v0,v1,v2,v4] (.node [v10,v241,v242,v0,v1,v4] .nil .nil) (.node [v10,v39,v0,v1,v2,v4] .nil .nil)) (.node [v10,v44,v0,v1,v2,v4] (.node [v10,v45,v0,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllr : everyKey (rowOK 4 tree_4) tree_5lllllr = true := by decide +kernel
def tree_5lllll : BinaryTree (List W) := .node [v243,v0,v1,v244,v3,v4] tree_5llllll tree_5lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by
  change (_ && everyKey _ tree_5llllll && everyKey _ tree_5lllllr) = true
  rw [ok_tree_5llllll, ok_tree_5lllllr]
  decide +kernel
def tree_5llllrl : BinaryTree (List W) := (.node [v10,v75,v0,v2,v3,v4] (.node [v10,v62,v1,v3,v4,v187] (.node [v10,v56,v0,v1,v2,v3] (.node [v10,v49,v2,v3,v4,v245] (.node [v10,v49,v36,v1,v2,v4] .nil .nil) (.node [v10,v246,v0,v1,v2,v3] .nil .nil)) (.node [v10,v61,v0,v1,v3,v4] (.node [v10,v247,v248,v1,v3,v4] .nil .nil) (.node [v10,v60,v0,v1,v3,v4] .nil .nil))) (.node [v10,v237,v0,v2,v3,v4] (.node [v10,v74,v0,v1,v2,v3] (.node [v10,v74,v0,v38,v2,v3] .nil .nil) (.node [v10,v237,v36,v0,v2,v4] .nil .nil)) (.node [v10,v249,v0,v2,v3,v4] (.node [v10,v250,v0,v2,v3,v4] .nil .nil) (.node [v10,v251,v171,v2,v3,v4] .nil .nil)))) (.node [v10,v36,v0,v1,v2,v4] (.node [v10,v73,v0,v38,v2,v4] (.node [v10,v252,v0,v2,v3,v4] (.node [v10,v253,v0,v2,v3,v4] .nil .nil) (.node [v10,v37,v0,v2,v3,v4] .nil .nil)) (.node [v10,v90,v0,v1,v2,v4] (.node [v10,v73,v0,v1,v2,v4] .nil .nil) (.node [v10,v36,v0,v38,v2,v4] .nil .nil))) (.node [v10,v107,v0,v1,v2,v4] (.node [v10,v36,v1,v2,v254,v4] (.node [v10,v36,v171,v1,v2,v4] .nil .nil) (.node [v10,v105,v0,v1,v2,v4] .nil .nil)) (.node [v10,v106,v0,v1,v2,v4] (.node [v10,v255,v0,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrl : everyKey (rowOK 4 tree_4) tree_5llllrl = true := by decide +kernel
def tree_5llllrr : BinaryTree (List W) := (.node [v10,v0,v256,v2,v3,v4] (.node [v10,v0,v257,v2,v3,v125] (.node [v10,v83,v1,v2,v3,v4] (.node [v10,v258,v0,v1,v2,v3] (.node [v10,v259,v1,v2,v3,v260] .nil .nil) (.node [v10,v111,v0,v1,v2,v3] .nil .nil)) (.node [v10,v0,v77,v1,v3,v4] (.node [v10,v0,v100,v165,v3,v4] .nil .nil) (.node [v10,v0,v103,v2,v4,v261] .nil .nil))) (.node [v10,v0,v262,v2,v3,v4] (.node [v10,v0,v38,v2,v3,v15] (.node [v10,v0,v38,v2,v3,v4] .nil .nil) (.node [v10,v0,v38,v2,v4,v72] .nil .nil)) (.node [v10,v0,v263,v2,v3,v4] (.node [v10,v0,v264,v2,v3,v4] .nil .nil) (.node [v10,v0,v265,v2,v3,v4] .nil .nil)))) (.node [v10,v0,v1,v266,v3,v267] (.node [v10,v0,v63,v2,v3,v4] (.node [v10,v0,v268,v2,v3,v4] (.node [v10,v0,v269,v2,v3,v4] .nil .nil) (.node [v10,v0,v270,v2,v3,v4] .nil .nil)) (.node [v10,v0,v1,v93,v2,v3] (.node [v10,v0,v1,v176,v2,v3] .nil .nil) (.node [v10,v0,v1,v271,v272,v4] .nil .nil))) (.node [v10,v0,v1,v2,v92,v3] (.node [v10,v0,v1,v84,v3,v4] (.node [v10,v0,v1,v50,v3,v4] .nil .nil) (.node [v10,v0,v1,v2,v189,v3] .nil .nil)) (.node [v10,v0,v1,v2,v273,v3] (.node [v10,v0,v1,v2,v274,v142] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrr : everyKey (rowOK 4 tree_4) tree_5llllrr = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := .node [v10,v108,v0,v1,v2,v4] tree_5llllrl tree_5llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by
  change (_ && everyKey _ tree_5llllrl && everyKey _ tree_5llllrr) = true
  rw [ok_tree_5llllrl, ok_tree_5llllrr]
  decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v10,v275,v276,v0,v3,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrll : BinaryTree (List W) := (.node [v10,v0,v1,v2,v3,v277] (.node [v10,v0,v1,v2,v3,v69] (.node [v10,v0,v1,v2,v278,v4] (.node [v10,v0,v1,v2,v279,v4] (.node [v10,v0,v1,v2,v167,v4] .nil .nil) (.node [v10,v0,v1,v2,v169,v4] .nil .nil)) (.node [v10,v0,v1,v2,v54,v4] (.node [v10,v0,v1,v2,v71,v4] .nil .nil) (.node [v10,v0,v1,v2,v3,v173] .nil .nil))) (.node [v10,v0,v1,v2,v3,v51] (.node [v10,v0,v1,v2,v3,v280] (.node [v10,v0,v1,v2,v3,v281] .nil .nil) (.node [v10,v0,v1,v2,v3,v64] .nil .nil)) (.node [v10,v0,v1,v2,v3,v4] (.node [v10,v0,v1,v2,v3,v86] .nil .nil) (.node [v10,v0,v1,v2,v3,v282] .nil .nil)))) (.node [v10,v0,v1,v2,v3,v15] (.node [v10,v0,v1,v2,v3,v194] (.node [v10,v0,v1,v2,v3,v48] (.node [v10,v0,v1,v2,v3,v174] .nil .nil) (.node [v10,v0,v1,v2,v3,v98] .nil .nil)) (.node [v10,v0,v1,v2,v3,v181] (.node [v10,v0,v1,v2,v3,v97] .nil .nil) (.node [v10,v0,v1,v2,v3,v143] .nil .nil))) (.node [v10,v0,v1,v2,v283,v4] (.node [v10,v0,v1,v2,v3,v284] (.node [v10,v0,v1,v2,v3,v65] .nil .nil) (.node [v10,v0,v1,v2,v285,v4] .nil .nil)) (.node [v10,v0,v1,v2,v172,v4] (.node [v10,v0,v1,v2,v170,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrll : everyKey (rowOK 4 tree_4) tree_5lllrll = true := by decide +kernel
def tree_5lllrlr : BinaryTree (List W) := (.node [v286,v0,v1,v2,v3,v4] (.node [v10,v0,v287,v2,v3,v4] (.node [v10,v0,v1,v82,v3,v4] (.node [v10,v0,v1,v2,v96,v4] (.node [v10,v0,v1,v2,v193,v4] .nil .nil) (.node [v10,v0,v1,v2,v4,v72] .nil .nil)) (.node [v10,v0,v288,v2,v3,v4] (.node [v10,v0,v289,v2,v3,v4] .nil .nil) (.node [v10,v0,v290,v2,v3,v4] .nil .nil))) (.node [v291,v0,v1,v2,v3,v4] (.node [v292,v0,v1,v2,v3,v4] (.node [v10,v89,v1,v2,v3,v4] .nil .nil) (.node [v291,v33,v0,v1,v2,v4] .nil .nil)) (.node [v293,v0,v1,v2,v3,v4] (.node [v294,v0,v1,v2,v3,v4] .nil .nil) (.node [v295,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v296,v33,v297,v0,v1,v4] (.node [v298,v0,v1,v2,v3,v4] (.node [v299,v0,v1,v2,v3,v4] (.node [v300,v0,v1,v2,v3,v4] .nil .nil) (.node [v301,v0,v1,v2,v3,v4] .nil .nil)) (.node [v302,v0,v1,v2,v3,v4] (.node [v303,v0,v1,v2,v3,v4] .nil .nil) (.node [v304,v0,v1,v2,v3,v4] .nil .nil))) (.node [v296,v34,v0,v1,v3,v4] (.node [v296,v297,v0,v1,v3,v4] (.node [v296,v297,v36,v0,v1,v4] .nil .nil) (.node [v296,v305,v0,v1,v3,v4] .nil .nil)) (.node [v296,v0,v1,v244,v3,v4] (.node [v296,v0,v1,v2,v4,v72] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlr : everyKey (rowOK 4 tree_4) tree_5lllrlr = true := by decide +kernel
def tree_5lllrl : BinaryTree (List W) := .node [v10,v0,v1,v2,v185,v4] tree_5lllrll tree_5lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by
  change (_ && everyKey _ tree_5lllrll && everyKey _ tree_5lllrlr) = true
  rw [ok_tree_5lllrll, ok_tree_5lllrlr]
  decide +kernel
def tree_5lllrrl : BinaryTree (List W) := (.node [v306,v83,v1,v2,v4,v5] (.node [v24,v33,v0,v1,v2,v4] (.node [v307,v0,v1,v2,v3,v4] (.node [v308,v33,v0,v1,v2,v4] (.node [v309,v0,v1,v2,v3,v4] .nil .nil) (.node [v308,v0,v1,v2,v3,v4] .nil .nil)) (.node [v310,v0,v1,v2,v3,v4] (.node [v311,v0,v1,v2,v3,v4] .nil .nil) (.node [v312,v0,v1,v2,v3,v4] .nil .nil))) (.node [v306,v313,v0,v1,v2,v46] (.node [v24,v0,v100,v165,v3,v4] (.node [v24,v36,v0,v1,v2,v4] .nil .nil) (.node [v24,v0,v1,v2,v3,v4] .nil .nil)) (.node [v306,v313,v0,v1,v2,v48] (.node [v306,v313,v0,v1,v2,v4] .nil .nil) (.node [v306,v43,v0,v1,v2,v4] .nil .nil)))) (.node [v314,v315,v0,v1,v2,v3] (.node [v306,v0,v1,v2,v4,v80] (.node [v306,v0,v85,v1,v2,v4] (.node [v306,v0,v168,v1,v2,v4] .nil .nil) (.node [v306,v0,v1,v2,v223,v4] .nil .nil)) (.node [v314,v315,v33,v0,v1,v2] (.node [v306,v0,v1,v2,v4,v72] .nil .nil) (.node [v314,v315,v36,v0,v1,v2] .nil .nil))) (.node [v314,v0,v1,v76,v2,v3] (.node [v314,v47,v0,v1,v2,v3] (.node [v314,v35,v0,v1,v2,v3] .nil .nil) (.node [v314,v0,v316,v1,v2,v3] .nil .nil)) (.node [v314,v0,v1,v2,v3,v221] (.node [v314,v0,v1,v2,v317,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrl : everyKey (rowOK 4 tree_4) tree_5lllrrl = true := by decide +kernel
def tree_5lllrrr : BinaryTree (List W) := (.node [v8,v0,v63,v2,v3,v4] (.node [v23,v0,v1,v2,v3,v4] (.node [v318,v0,v1,v2,v3,v4] (.node [v314,v0,v1,v82,v3,v5] (.node [v314,v0,v1,v2,v3,v15] .nil .nil) (.node [v319,v0,v1,v2,v3,v4] .nil .nil)) (.node [v23,v36,v0,v1,v2,v4] (.node [v23,v33,v0,v1,v2,v4] .nil .nil) (.node [v23,v0,v257,v2,v3,v125] .nil .nil))) (.node [v8,v45,v0,v1,v2,v4] (.node [v8,v30,v0,v1,v2,v3] (.node [v320,v0,v1,v2,v3,v4] .nil .nil) (.node [v8,v33,v0,v1,v2,v4] .nil .nil)) (.node [v8,v75,v0,v2,v3,v4] (.node [v8,v62,v1,v3,v4,v187] .nil .nil) (.node [v8,v36,v0,v1,v2,v4] .nil .nil)))) (.node [v28,v44,v0,v1,v2,v4] (.node [v321,v36,v0,v1,v2,v4] (.node [v8,v0,v1,v2,v3,v64] (.node [v8,v0,v1,v2,v71,v4] .nil .nil) (.node [v8,v0,v1,v2,v3,v4] .nil .nil)) (.node [v28,v32,v0,v1,v2,v3] (.node [v321,v0,v1,v2,v3,v4] .nil .nil) (.node [v28,v33,v0,v1,v2,v4] .nil .nil))) (.node [v28,v0,v1,v50,v3,v4] (.node [v28,v60,v0,v1,v3,v4] (.node [v28,v49,v2,v3,v4,v245] .nil .nil) (.node [v28,v36,v0,v1,v2,v4] .nil .nil)) (.node [v28,v0,v1,v2,v3,v51] (.node [v28,v0,v1,v2,v54,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrr : everyKey (rowOK 4 tree_4) tree_5lllrrr = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := .node [v314,v0,v1,v2,v3,v78] tree_5lllrrl tree_5lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by
  change (_ && everyKey _ tree_5lllrrl && everyKey _ tree_5lllrrr) = true
  rw [ok_tree_5lllrrl, ok_tree_5lllrrr]
  decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v296,v0,v1,v322,v3,v4] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v10,v0,v1,v2,v46,v3] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrlll : BinaryTree (List W) := (.node [v323,v0,v1,v2,v3,v4] (.node [v27,v0,v1,v2,v3,v86] (.node [v27,v36,v0,v1,v2,v4] (.node [v27,v33,v0,v1,v2,v4] (.node [v27,v25,v0,v1,v2,v3] .nil .nil) (.node [v27,v61,v0,v1,v3,v4] .nil .nil)) (.node [v27,v0,v103,v2,v4,v261] (.node [v27,v83,v1,v2,v3,v4] .nil .nil) (.node [v27,v0,v1,v84,v3,v4] .nil .nil))) (.node [v324,v0,v1,v2,v3,v4] (.node [v27,v89,v1,v2,v3,v4] (.node [v27,v0,v1,v2,v3,v4] .nil .nil) (.node [v325,v0,v1,v2,v3,v4] .nil .nil)) (.node [v326,v0,v1,v2,v3,v4] (.node [v327,v0,v1,v2,v3,v4] .nil .nil) (.node [v328,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v227,v0,v1,v2,v3,v152] (.node [v329,v0,v330,v1,v2,v5] (.node [v331,v0,v1,v2,v3,v4] (.node [v332,v0,v1,v2,v3,v4] .nil .nil) (.node [v333,v0,v1,v2,v173,v5] .nil .nil)) (.node [v227,v36,v228,v1,v2,v5] (.node [v227,v33,v228,v1,v2,v5] .nil .nil) (.node [v227,v108,v228,v1,v2,v5] .nil .nil))) (.node [v227,v334,v1,v2,v3,v5] (.node [v227,v166,v228,v1,v2,v3] (.node [v227,v0,v1,v2,v3,v67] .nil .nil) (.node [v227,v335,v1,v2,v3,v5] .nil .nil)) (.node [v227,v228,v1,v2,v3,v5] (.node [v227,v228,v38,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlll : everyKey (rowOK 4 tree_4) tree_5llrlll = true := by decide +kernel
def tree_5llrllr : BinaryTree (List W) := (.node [v232,v233,v0,v82,v3,v5] (.node [v336,v0,v1,v2,v4,v72] (.node [v219,v0,v1,v2,v3,v5] (.node [v227,v11,v1,v2,v3,v5] (.node [v227,v228,v1,v2,v170,v5] .nil .nil) (.node [v227,v214,v1,v2,v3,v5] .nil .nil)) (.node [v337,v0,v1,v2,v3,v160] (.node [v338,v0,v1,v2,v3,v5] .nil .nil) (.node [v336,v74,v0,v1,v2,v3] .nil .nil))) (.node [v232,v233,v0,v38,v2,v3] (.node [v232,v233,v36,v0,v2,v5] (.node [v232,v33,v233,v0,v2,v5] .nil .nil) (.node [v232,v233,v0,v77,v3,v5] .nil .nil)) (.node [v232,v233,v0,v2,v3,v5] (.node [v232,v233,v0,v76,v2,v3] .nil .nil) (.node [v232,v233,v0,v2,v3,v102] .nil .nil)))) (.node [v339,v0,v38,v2,v3,v4] (.node [v232,v0,v340,v2,v3,v5] (.node [v232,v18,v0,v2,v3,v5] (.node [v232,v341,v0,v2,v3,v5] .nil .nil) (.node [v232,v0,v1,v82,v3,v5] .nil .nil)) (.node [v342,v0,v1,v2,v3,v5] (.node [v232,v0,v343,v2,v3,v5] .nil .nil) (.node [v344,v0,v1,v2,v3,v5] .nil .nil))) (.node [v230,v231,v0,v1,v3,v5] (.node [v230,v231,v36,v0,v1,v5] (.node [v230,v33,v231,v0,v1,v5] .nil .nil) (.node [v230,v231,v0,v38,v1,v3] .nil .nil)) (.node [v230,v16,v0,v1,v3,v5] (.node [v230,v345,v0,v1,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllr : everyKey (rowOK 4 tree_4) tree_5llrllr = true := by decide +kernel
def tree_5llrll : BinaryTree (List W) := .node [v227,v228,v1,v2,v3,v152] tree_5llrlll tree_5llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by
  change (_ && everyKey _ tree_5llrlll && everyKey _ tree_5llrllr) = true
  rw [ok_tree_5llrlll, ok_tree_5llrllr]
  decide +kernel
def tree_5llrlrl : BinaryTree (List W) := (.node [v234,v0,v1,v2,v346,v5] (.node [v234,v235,v0,v1,v2,v5] (.node [v230,v0,v1,v82,v3,v5] (.node [v230,v0,v1,v347,v3,v5] (.node [v230,v0,v1,v348,v3,v5] .nil .nil) (.node [v230,v0,v1,v92,v3,v5] .nil .nil)) (.node [v349,v0,v1,v2,v3,v5] (.node [v350,v0,v1,v2,v3,v5] .nil .nil) (.node [v234,v235,v0,v38,v1,v2] .nil .nil))) (.node [v234,v0,v330,v1,v2,v5] (.node [v234,v351,v0,v1,v2,v5] (.node [v234,v42,v0,v1,v2,v5] .nil .nil) (.node [v234,v13,v0,v1,v2,v5] .nil .nil)) (.node [v234,v0,v1,v2,v3,v67] (.node [v234,v0,v1,v2,v3,v152] .nil .nil) (.node [v234,v0,v1,v2,v352,v5] .nil .nil)))) (.node [v353,v0,v1,v2,v193,v5] (.node [v229,v0,v1,v2,v3,v5] (.node [v234,v0,v1,v2,v170,v5] (.node [v234,v0,v1,v2,v173,v5] .nil .nil) (.node [v354,v0,v1,v2,v3,v5] .nil .nil)) (.node [v355,v0,v1,v2,v185,v5] (.node [v355,v0,v1,v2,v3,v5] .nil .nil) (.node [v353,v0,v1,v2,v3,v5] .nil .nil))) (.node [v356,v0,v1,v2,v96,v5] (.node [v357,v0,v1,v2,v3,v5] (.node [v357,v36,v0,v1,v2,v5] .nil .nil) (.node [v356,v0,v1,v2,v3,v5] .nil .nil)) (.node [v31,v36,v0,v1,v2,v5] (.node [v31,v33,v0,v1,v2,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrl : everyKey (rowOK 4 tree_4) tree_5llrlrl = true := by decide +kernel
def tree_5llrlrr : BinaryTree (List W) := (.node [v30,v0,v63,v2,v3,v5] (.node [v315,v0,v1,v2,v4,v72] (.node [v315,v74,v0,v1,v2,v3] (.node [v31,v0,v1,v2,v3,v5] (.node [v31,v0,v1,v271,v272,v5] .nil .nil) (.node [v315,v35,v0,v1,v2,v3] .nil .nil)) (.node [v315,v0,v1,v358,v2,v3] (.node [v315,v0,v359,v1,v2,v3] .nil .nil) (.node [v315,v0,v1,v2,v46,v3] .nil .nil))) (.node [v30,v62,v1,v3,v5,v187] (.node [v30,v33,v0,v1,v2,v5] (.node [v360,v0,v1,v2,v3,v5] .nil .nil) (.node [v30,v45,v0,v1,v2,v5] .nil .nil)) (.node [v30,v36,v0,v1,v2,v5] (.node [v30,v75,v0,v2,v3,v5] .nil .nil) (.node [v30,v0,v38,v1,v2,v3] .nil .nil)))) (.node [v32,v49,v2,v3,v5,v245] (.node [v361,v36,v0,v1,v2,v5] (.node [v30,v0,v1,v2,v3,v182] (.node [v30,v0,v1,v2,v71,v5] .nil .nil) (.node [v30,v0,v1,v2,v3,v5] .nil .nil)) (.node [v32,v33,v0,v1,v2,v5] (.node [v361,v0,v1,v2,v3,v5] .nil .nil) (.node [v32,v44,v0,v1,v2,v5] .nil .nil))) (.node [v32,v0,v1,v50,v3,v5] (.node [v32,v36,v0,v1,v2,v5] (.node [v32,v60,v0,v1,v3,v5] .nil .nil) (.node [v32,v0,v38,v1,v2,v3] .nil .nil)) (.node [v32,v0,v1,v2,v3,v192] (.node [v32,v0,v1,v2,v54,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrr : everyKey (rowOK 4 tree_4) tree_5llrlrr = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := .node [v31,v0,v38,v1,v2,v3] tree_5llrlrl tree_5llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by
  change (_ && everyKey _ tree_5llrlrl && everyKey _ tree_5llrlrr) = true
  rw [ok_tree_5llrlrl, ok_tree_5llrlrr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v230,v362,v0,v1,v3,v5] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrll : BinaryTree (List W) := (.node [v363,v0,v1,v2,v3,v5] (.node [v25,v0,v1,v2,v3,v80] (.node [v25,v83,v1,v2,v3,v5] (.node [v25,v61,v0,v1,v3,v5] (.node [v25,v33,v0,v1,v2,v5] .nil .nil) (.node [v25,v36,v0,v1,v2,v5] .nil .nil)) (.node [v25,v0,v38,v1,v2,v3] (.node [v25,v0,v103,v2,v5,v261] .nil .nil) (.node [v25,v0,v1,v84,v3,v5] .nil .nil))) (.node [v364,v0,v1,v2,v3,v5] (.node [v25,v89,v1,v2,v3,v5] (.node [v25,v0,v1,v2,v3,v5] .nil .nil) (.node [v365,v0,v1,v2,v3,v5] .nil .nil)) (.node [v366,v0,v1,v2,v3,v5] (.node [v367,v0,v1,v2,v3,v5] .nil .nil) (.node [v368,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v369,v0,v1,v370,v4,v5] (.node [v35,v0,v1,v2,v3,v371] (.node [v372,v0,v1,v2,v3,v5] (.node [v373,v0,v1,v2,v3,v5] .nil .nil) (.node [v35,v0,v1,v2,v3] .nil .nil)) (.node [v35,v0,v1,v2,v3,v5] (.node [v35,v0,v1,v2,v3,v4] .nil .nil) (.node [v35,v0,v1,v2,v3,v160] .nil .nil))) (.node [v374,v36,v1,v2,v4,v5] (.node [v375,v0,v1,v2,v3,v69] (.node [v376,v0,v1,v2,v4,v5] .nil .nil) (.node [v375,v0,v1,v2,v3,v4] .nil .nil)) (.node [v377,v0,v1,v2,v3,v4] (.node [v378,v0,v1,v379,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrll : everyKey (rowOK 4 tree_4) tree_5llrrll = true := by decide +kernel
def tree_5llrrlr : BinaryTree (List W) := (.node [v33,v74,v0,v38,v1,v2] (.node [v33,v275,v276,v0,v4,v5] (.node [v380,v0,v381,v2,v4,v5] (.node [v380,v36,v1,v2,v4,v5] (.node [v382,v0,v1,v2,v4,v383] .nil .nil) (.node [v380,v83,v1,v2,v4,v5] .nil .nil)) (.node [v33,v384,v0,v1,v2,v4] (.node [v33,v384,v0,v1,v2,v173] .nil .nil) (.node [v33,v47,v0,v1,v2,v4] .nil .nil))) (.node [v33,v61,v0,v1,v4,v5] (.node [v33,v56,v0,v1,v2,v5] (.node [v33,v49,v2,v4,v5,v245] .nil .nil) (.node [v33,v247,v248,v1,v4,v5] .nil .nil)) (.node [v33,v66,v0,v1,v2,v4] (.node [v33,v60,v0,v1,v4,v5] .nil .nil) (.node [v33,v62,v1,v4,v5,v187] .nil .nil)))) (.node [v33,v36,v1,v2,v4,v58] (.node [v33,v36,v168,v1,v2,v4] (.node [v33,v251,v171,v2,v4,v5] (.node [v33,v74,v0,v1,v2,v5] .nil .nil) (.node [v33,v75,v0,v2,v4,v5] .nil .nil)) (.node [v33,v36,v1,v2,v173,v5] (.node [v33,v36,v38,v1,v2,v4] .nil .nil) (.node [v33,v36,v1,v2,v4,v5] .nil .nil))) (.node [v33,v385,v1,v2,v4,v5] (.node [v33,v386,v1,v2,v4,v5] (.node [v33,v36,v1,v2,v174,v5] .nil .nil) (.node [v33,v387,v1,v2,v4,v5] .nil .nil)) (.node [v33,v388,v1,v2,v4,v5] (.node [v33,v389,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrlr : everyKey (rowOK 4 tree_4) tree_5llrrlr = true := by decide +kernel
def tree_5llrrl : BinaryTree (List W) := .node [v390,v0,v1,v2,v174,v5] tree_5llrrll tree_5llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by
  change (_ && everyKey _ tree_5llrrll && everyKey _ tree_5llrrlr) = true
  rw [ok_tree_5llrrll, ok_tree_5llrrlr]
  decide +kernel
def tree_5llrrrl : BinaryTree (List W) := (.node [v33,v0,v391,v1,v2,v4] (.node [v33,v0,v77,v1,v4,v5] (.node [v33,v392,v1,v2,v4,v5] (.node [v33,v393,v1,v2,v4,v5] (.node [v33,v111,v0,v1,v2,v5] .nil .nil) (.node [v33,v394,v1,v2,v4,v114] .nil .nil)) (.node [v33,v0,v166,v1,v2,v4] (.node [v33,v83,v1,v2,v4,v5] .nil .nil) (.node [v33,v0,v100,v165,v4,v5] .nil .nil))) (.node [v33,v0,v38,v1,v2,v4] (.node [v33,v0,v257,v2,v125,v5] (.node [v33,v0,v168,v1,v2,v4] .nil .nil) (.node [v33,v0,v38,v1,v2,v173] .nil .nil)) (.node [v33,v0,v38,v1,v2,v15] (.node [v33,v0,v38,v1,v2,v174] .nil .nil) (.node [v33,v0,v38,v2,v4,v395] .nil .nil)))) (.node [v33,v0,v1,v94,v2,v4] (.node [v33,v0,v1,v76,v2,v4] (.node [v33,v0,v177,v1,v2,v4] (.node [v33,v0,v85,v1,v2,v4] .nil .nil) (.node [v33,v0,v63,v2,v4,v5] .nil .nil)) (.node [v33,v0,v1,v179,v2,v4] (.node [v33,v0,v1,v176,v2,v5] .nil .nil) (.node [v33,v0,v1,v93,v2,v5] .nil .nil))) (.node [v33,v0,v1,v50,v4,v5] (.node [v33,v0,v1,v266,v267,v5] (.node [v33,v0,v1,v396,v4,v5] .nil .nil) (.node [v33,v0,v1,v397,v4,v398] .nil .nil)) (.node [v33,v0,v1,v399,v4,v5] (.node [v33,v0,v1,v84,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrl : everyKey (rowOK 4 tree_4) tree_5llrrrl = true := by decide +kernel
def tree_5llrrrr : BinaryTree (List W) := (.node [v33,v0,v1,v2,v64,v5] (.node [v33,v0,v1,v2,v400,v5] (.node [v33,v0,v1,v2,v95,v4] (.node [v33,v0,v1,v2,v189,v5] (.node [v33,v0,v1,v2,v70,v4] .nil .nil) (.node [v33,v0,v1,v2,v92,v5] .nil .nil)) (.node [v33,v0,v1,v2,v173,v5] (.node [v33,v0,v1,v2,v46,v5] .nil .nil) (.node [v33,v0,v1,v2,v173,v401] .nil .nil))) (.node [v33,v0,v1,v2,v69,v5] (.node [v33,v0,v1,v2,v402,v5] (.node [v33,v0,v1,v2,v403,v5] .nil .nil) (.node [v33,v0,v1,v2,v404,v4] .nil .nil)) (.node [v33,v0,v1,v2,v371,v160] (.node [v33,v0,v1,v2,v405,v5] .nil .nil) (.node [v33,v0,v1,v2,v406,v5] .nil .nil)))) (.node [v33,v0,v1,v2,v4,v407] (.node [v33,v0,v1,v2,v4,v78] (.node [v33,v0,v1,v2,v86,v5] (.node [v33,v0,v1,v2,v51,v5] .nil .nil) (.node [v33,v0,v1,v2,v408,v5] .nil .nil)) (.node [v33,v0,v1,v2,v4,v192] (.node [v33,v0,v1,v2,v4,v182] .nil .nil) (.node [v33,v0,v1,v2,v4,v80] .nil .nil))) (.node [v33,v0,v1,v2,v4,v68] (.node [v33,v0,v1,v2,v4,v409] (.node [v33,v0,v1,v2,v4,v5] .nil .nil) (.node [v33,v0,v1,v2,v4,v410] .nil .nil)) (.node [v33,v0,v1,v2,v4,v183] (.node [v33,v0,v1,v2,v4,v91] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrr : everyKey (rowOK 4 tree_4) tree_5llrrrr = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := .node [v33,v0,v1,v2,v411,v4] tree_5llrrrl tree_5llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by
  change (_ && everyKey _ tree_5llrrrl && everyKey _ tree_5llrrrr) = true
  rw [ok_tree_5llrrrl, ok_tree_5llrrrr]
  decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v33,v259,v1,v2,v260,v5] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v32,v0,v1,v2,v3,v5] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v28,v0,v1,v2,v3,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrllll : BinaryTree (List W) := (.node [v33,v0,v1,v2,v98,v5] (.node [v33,v0,v1,v2,v412,v5] (.node [v33,v0,v1,v2,v4,v152] (.node [v33,v0,v1,v2,v4,v88] (.node [v33,v0,v1,v2,v4,v191] .nil .nil) (.node [v33,v0,v1,v2,v4,v58] .nil .nil)) (.node [v33,v0,v1,v2,v4,v52] (.node [v33,v0,v1,v2,v4,v67] .nil .nil) (.node [v33,v0,v1,v2,v4,v401] .nil .nil))) (.node [v33,v0,v1,v2,v413,v5] (.node [v33,v0,v1,v2,v414,v5] (.node [v33,v0,v1,v2,v415,v5] .nil .nil) (.node [v33,v0,v1,v2,v416,v5] .nil .nil)) (.node [v33,v0,v1,v2,v174,v5] (.node [v33,v0,v1,v2,v417,v5] .nil .nil) (.node [v33,v0,v1,v2,v48,v5] .nil .nil)))) (.node [v33,v0,v1,v418,v4,v5] (.node [v33,v0,v1,v2,v143,v5] (.node [v33,v0,v1,v2,v97,v5] (.node [v33,v0,v1,v2,v194,v5] .nil .nil) (.node [v33,v0,v1,v2,v181,v5] .nil .nil)) (.node [v33,v0,v1,v2,v65,v5] (.node [v33,v0,v1,v2,v15,v5] .nil .nil) (.node [v33,v0,v1,v419,v4,v5] .nil .nil))) (.node [v33,v420,v1,v2,v4,v5] (.node [v33,v421,v1,v2,v4,v5] (.node [v33,v0,v1,v82,v4,v5] .nil .nil) (.node [v33,v422,v1,v2,v4,v5] .nil .nil)) (.node [v33,v238,v38,v1,v2,v4] (.node [v33,v423,v1,v2,v4,v5] .nil .nil) (.node [v33,v238,v1,v2,v173,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllll : everyKey (rowOK 4 tree_4) tree_5lrllll = true := by decide +kernel
def tree_5lrlllr : BinaryTree (List W) := (.node [v236,v0,v1,v2,v4,v5] (.node [v424,v0,v1,v2,v4,v5] (.node [v33,v425,v1,v2,v4,v5] (.node [v33,v426,v1,v2,v4,v5] (.node [v33,v238,v1,v2,v174,v5] .nil .nil) (.node [v33,v427,v1,v2,v4,v5] .nil .nil)) (.node [v33,v21,v1,v2,v4,v5] (.node [v33,v89,v1,v2,v4,v5] .nil .nil) (.node [v428,v0,v1,v2,v4,v5] .nil .nil))) (.node [v429,v0,v1,v2,v4,v5] (.node [v430,v0,v1,v2,v4,v5] (.node [v431,v0,v1,v2,v4,v5] .nil .nil) (.node [v432,v0,v1,v2,v4,v5] .nil .nil)) (.node [v433,v0,v1,v2,v4,v5] (.node [v434,v0,v1,v2,v4,v5] .nil .nil) (.node [v435,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v384,v0,v1,v2,v3,v4] (.node [v436,v0,v1,v2,v4,v5] (.node [v437,v0,v1,v2,v4,v5] (.node [v438,v36,v1,v2,v4,v5] .nil .nil) (.node [v439,v0,v1,v2,v4,v5] .nil .nil)) (.node [v440,v228,v1,v2,v3,v5] (.node [v440,v36,v1,v2,v4,v5] .nil .nil) (.node [v384,v0,v1,v2,v3,v173] .nil .nil))) (.node [v241,v242,v0,v1,v4,v68] (.node [v241,v242,v0,v1,v70,v4] (.node [v241,v242,v0,v38,v1,v4] .nil .nil) (.node [v241,v242,v0,v1,v4,v5] .nil .nil)) (.node [v241,v0,v1,v379,v4,v5] (.node [v241,v12,v0,v1,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllr : everyKey (rowOK 4 tree_4) tree_5lrlllr = true := by decide +kernel
def tree_5lrlll : BinaryTree (List W) := .node [v33,v238,v1,v2,v4,v5] tree_5lrllll tree_5lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by
  change (_ && everyKey _ tree_5lrllll && everyKey _ tree_5lrlllr) = true
  rw [ok_tree_5lrllll, ok_tree_5lrlllr]
  decide +kernel
def tree_5lrllrl : BinaryTree (List W) := (.node [v313,v0,v1,v2,v441,v4] (.node [v42,v0,v1,v2,v4,v5] (.node [v442,v0,v1,v2,v4,v5] (.node [v443,v0,v1,v2,v4,v5] (.node [v235,v0,v1,v2,v174,v5] .nil .nil) (.node [v444,v0,v1,v2,v4,v5] .nil .nil)) (.node [v42,v0,v38,v1,v2,v4] (.node [v42,v259,v1,v2,v260,v5] .nil .nil) (.node [v42,v0,v1,v2,v274,v5] .nil .nil))) (.node [v313,v43,v0,v1,v2,v4] (.node [v445,v73,v0,v1,v2,v4] (.node [v42,v0,v1,v2,v174,v5] .nil .nil) (.node [v445,v0,v1,v2,v3,v15] .nil .nil)) (.node [v313,v73,v0,v1,v2,v4] (.node [v313,v446,v0,v1,v2,v4] .nil .nil) (.node [v313,v106,v0,v1,v2,v4] .nil .nil)))) (.node [v447,v0,v38,v1,v2,v4] (.node [v313,v0,v1,v2,v3,v65] (.node [v313,v0,v1,v2,v3,v143] (.node [v313,v0,v1,v2,v169,v4] .nil .nil) (.node [v313,v0,v1,v2,v3,v15] .nil .nil)) (.node [v313,v0,v1,v2,v4,v58] (.node [v313,v0,v1,v2,v4,v383] .nil .nil) (.node [v448,v0,v1,v2,v4,v5] .nil .nil))) (.node [v39,v0,v1,v2,v449,v5] (.node [v39,v394,v1,v2,v4,v114] (.node [v447,v0,v1,v2,v4,v5] .nil .nil) (.node [v39,v0,v38,v1,v2,v4] .nil .nil)) (.node [v39,v0,v1,v2,v450,v5] (.node [v39,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrl : everyKey (rowOK 4 tree_4) tree_5lrllrl = true := by decide +kernel
def tree_5lrllrr : BinaryTree (List W) := (.node [v44,v60,v0,v1,v4,v5] (.node [v45,v62,v1,v4,v5,v187] (.node [v239,v17,v0,v2,v4,v5] (.node [v239,v240,v0,v2,v4,v5] (.node [v239,v240,v0,v85,v2,v4] .nil .nil) (.node [v239,v240,v0,v2,v4,v88] .nil .nil)) (.node [v239,v0,v381,v2,v4,v5] (.node [v239,v83,v1,v2,v4,v5] .nil .nil) (.node [v451,v0,v1,v2,v4,v5] .nil .nil))) (.node [v45,v0,v1,v2,v64,v5] (.node [v45,v0,v38,v1,v2,v4] (.node [v45,v75,v0,v2,v4,v5] .nil .nil) (.node [v45,v0,v63,v2,v4,v5] .nil .nil)) (.node [v45,v0,v1,v2,v4,v5] (.node [v45,v0,v1,v2,v4,v182] .nil .nil) (.node [v44,v49,v2,v4,v5,v245] .nil .nil)))) (.node [v452,v0,v1,v2,v4,v5] (.node [v44,v0,v1,v2,v4,v192] (.node [v44,v0,v1,v50,v4,v5] (.node [v44,v0,v38,v1,v2,v4] .nil .nil) (.node [v44,v0,v1,v2,v51,v5] .nil .nil)) (.node [v453,v0,v1,v2,v4,v5] (.node [v44,v0,v1,v2,v4,v5] .nil .nil) (.node [v454,v0,v1,v2,v4,v5] .nil .nil))) (.node [v455,v0,v1,v2,v4,v5] (.node [v456,v0,v1,v2,v4,v5] (.node [v457,v0,v1,v2,v4,v5] .nil .nil) (.node [v458,v0,v1,v2,v4,v5] .nil .nil)) (.node [v43,v0,v1,v2,v459,v4] (.node [v460,v0,v38,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrr : everyKey (rowOK 4 tree_4) tree_5lrllrr = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := .node [v239,v240,v0,v38,v2,v4] tree_5lrllrl tree_5lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by
  change (_ && everyKey _ tree_5lrllrl && everyKey _ tree_5lrllrr) = true
  rw [ok_tree_5lrllrl, ok_tree_5lrllrr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v235,v13,v0,v1,v2,v5] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrll : BinaryTree (List W) := (.node [v47,v0,v1,v2,v274,v142] (.node [v461,v0,v1,v2,v3,v4] (.node [v462,v0,v1,v2,v167,v4] (.node [v43,v0,v1,v2,v4,v5] (.node [v43,v0,v1,v2,v4] .nil .nil) (.node [v43,v0,v1,v2,v4,v463] .nil .nil)) (.node [v464,v0,v1,v2,v3,v4] (.node [v462,v0,v1,v2,v3,v4] .nil .nil) (.node [v465,v0,v1,v2,v3,v4] .nil .nil))) (.node [v13,v0,v1,v2,v142,v5] (.node [v13,v0,v1,v2,v3,v5] (.node [v13,v0,v1,v2,v274,v5] .nil .nil) (.node [v13,v0,v1,v2,v4,v5] .nil .nil)) (.node [v466,v0,v1,v2,v3,v4] (.node [v13,v0,v1,v2,v5] .nil .nil) (.node [v47,v36,v0,v1,v2,v4] .nil .nil)))) (.node [v467,v36,v0,v1,v2,v4] (.node [v468,v0,v100,v3,v4,v5] (.node [v47,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v46,v3] .nil .nil) (.node [v47,v0,v1,v2,v3,v160] .nil .nil)) (.node [v469,v0,v1,v2,v3,v5] (.node [v469,v0,v1,v2,v95,v3] .nil .nil) (.node [v470,v0,v2,v4,v5,v59] .nil .nil))) (.node [v471,v0,v1,v2,v3,v15] (.node [v472,v0,v1,v2,v3,v4] (.node [v467,v0,v1,v2,v3,v4] .nil .nil) (.node [v471,v473,v0,v1,v3,v4] .nil .nil)) (.node [v275,v276,v0,v38,v3,v4] (.node [v275,v276,v36,v0,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrll : everyKey (rowOK 4 tree_4) tree_5lrlrll = true := by decide +kernel
def tree_5lrlrlr : BinaryTree (List W) := (.node [v474,v0,v1,v2,v3,v4] (.node [v275,v19,v0,v3,v4,v5] (.node [v275,v276,v0,v3,v4,v91] (.node [v275,v276,v0,v92,v3,v5] (.node [v275,v276,v0,v94,v3,v4] .nil .nil) (.node [v275,v276,v0,v3,v4,v5] .nil .nil)) (.node [v275,v276,v0,v3,v97,v5] (.node [v275,v276,v0,v3,v98,v5] .nil .nil) (.node [v275,v341,v0,v3,v4,v5] .nil .nil))) (.node [v275,v0,v475,v3,v4,v5] (.node [v275,v0,v1,v3,v181,v5] (.node [v275,v0,v1,v3,v97,v5] .nil .nil) (.node [v275,v0,v476,v3,v4,v5] .nil .nil)) (.node [v477,v0,v1,v3,v4,v5] (.node [v478,v0,v1,v3,v4,v5] .nil .nil) (.node [v479,v0,v38,v2,v3,v4] .nil .nil)))) (.node [v480,v0,v1,v2,v4,v5] (.node [v481,v0,v1,v2,v3,v4] (.node [v482,v0,v1,v3,v267,v5] (.node [v482,v233,v0,v2,v3,v5] .nil .nil) (.node [v481,v0,v1,v2,v92,v3] .nil .nil)) (.node [v483,v1,v2,v3,v4,v110] (.node [v483,v0,v1,v2,v3,v15] .nil .nil) (.node [v480,v0,v38,v1,v2,v4] .nil .nil))) (.node [v49,v36,v100,v2,v4,v5] (.node [v49,v276,v36,v2,v4,v5] (.node [v49,v60,v3,v4,v5,v245] .nil .nil) (.node [v49,v36,v171,v2,v4,v5] .nil .nil)) (.node [v49,v36,v484,v2,v4,v5] (.node [v49,v36,v168,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlr : everyKey (rowOK 4 tree_4) tree_5lrlrlr = true := by decide +kernel
def tree_5lrlrl : BinaryTree (List W) := .node [v275,v276,v0,v93,v3,v5] tree_5lrlrll tree_5lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by
  change (_ && everyKey _ tree_5lrlrll && everyKey _ tree_5lrlrlr) = true
  rw [ok_tree_5lrlrll, ok_tree_5lrlrlr]
  decide +kernel
def tree_5lrlrrl : BinaryTree (List W) := (.node [v49,v2,v3,v4,v5,v485] (.node [v49,v38,v2,v3,v4,v245] (.node [v49,v36,v1,v2,v194,v5] (.node [v49,v36,v1,v2,v4,v5] (.node [v49,v36,v1,v2,v189,v5] .nil .nil) (.node [v49,v36,v1,v2,v4,v58] .nil .nil)) (.node [v49,v36,v2,v4,v5,v245] (.node [v49,v36,v2,v4,v5,v59] .nil .nil) (.node [v49,v0,v50,v3,v4,v5] .nil .nil))) (.node [v49,v2,v22,v3,v4,v5] (.node [v49,v50,v3,v4,v5,v245] (.node [v49,v1,v2,v54,v4,v5] .nil .nil) (.node [v49,v2,v189,v3,v5,v245] .nil .nil)) (.node [v49,v2,v3,v51,v5,v245] (.node [v49,v2,v54,v4,v5,v245] .nil .nil) (.node [v49,v2,v3,v4,v192,v245] .nil .nil)))) (.node [v486,v228,v1,v2,v3,v5] (.node [v487,v36,v1,v2,v4,v5] (.node [v49,v2,v3,v4,v5,v245] (.node [v49,v2,v3,v4,v5,v59] .nil .nil) (.node [v49,v2,v3,v194,v5,v245] .nil .nil)) (.node [v488,v0,v38,v2,v3,v4] (.node [v489,v36,v1,v2,v4,v5] .nil .nil) (.node [v486,v36,v1,v2,v4,v5] .nil .nil))) (.node [v490,v0,v1,v2,v3,v4] (.node [v491,v233,v0,v2,v3,v5] (.node [v492,v0,v1,v2,v3,v4] .nil .nil) (.node [v490,v0,v1,v2,v189,v3] .nil .nil)) (.node [v493,v0,v1,v2,v3,v5] (.node [v493,v0,v1,v2,v70,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrl : everyKey (rowOK 4 tree_4) tree_5lrlrrl = true := by decide +kernel
def tree_5lrlrrr : BinaryTree (List W) := (.node [v494,v0,v1,v2,v3,v5] (.node [v495,v0,v1,v2,v3,v4] (.node [v242,v0,v496,v1,v4,v5] (.node [v242,v83,v1,v2,v4,v5] (.node [v242,v12,v0,v1,v4,v5] .nil .nil) (.node [v242,v0,v497,v1,v4,v5] .nil .nil)) (.node [v242,v0,v1,v498,v4,v5] (.node [v242,v0,v1,v84,v4,v5] .nil .nil) (.node [v242,v0,v1,v96,v4,v5] .nil .nil))) (.node [v231,v499,v0,v1,v3,v5] (.node [v231,v16,v0,v1,v3,v5] (.node [v500,v0,v1,v2,v3,v160] .nil .nil) (.node [v231,v501,v0,v1,v3,v5] .nil .nil)) (.node [v231,v0,v1,v2,v3,v152] (.node [v231,v0,v1,v502,v3,v5] .nil .nil) (.node [v231,v0,v1,v2,v3,v67] .nil .nil)))) (.node [v297,v473,v0,v1,v3,v4] (.node [v56,v0,v38,v1,v2,v3] (.node [v503,v0,v1,v2,v3,v5] (.node [v246,v0,v1,v2,v3,v5] .nil .nil) (.node [v56,v36,v0,v1,v2,v5] .nil .nil)) (.node [v56,v0,v1,v2,v3,v5] (.node [v56,v0,v1,v397,v3,v398] .nil .nil) (.node [v297,v34,v0,v1,v3,v4] .nil .nil))) (.node [v297,v0,v1,v2,v3,v15] (.node [v297,v0,v1,v504,v3,v4] (.node [v297,v505,v0,v1,v3,v4] .nil .nil) (.node [v297,v0,v1,v2,v3,v143] .nil .nil)) (.node [v247,v36,v248,v1,v4,v5] (.node [v297,v0,v1,v2,v3,v65] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrr : everyKey (rowOK 4 tree_4) tree_5lrlrrr = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := .node [v506,v0,v497,v1,v4,v5] tree_5lrlrrl tree_5lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by
  change (_ && everyKey _ tree_5lrlrrl && everyKey _ tree_5lrlrrr) = true
  rw [ok_tree_5lrlrrl, ok_tree_5lrlrrr]
  decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v49,v36,v38,v1,v2,v4] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v43,v0,v1,v2,v3,v4] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrlll : BinaryTree (List W) := (.node [v61,v89,v1,v3,v4,v5] (.node [v507,v0,v1,v3,v4,v5] (.node [v247,v248,v1,v3,v4,v5] (.node [v247,v508,v1,v3,v4,v5] (.node [v247,v0,v63,v3,v4,v5] .nil .nil) (.node [v247,v248,v38,v1,v3,v4] .nil .nil)) (.node [v247,v1,v9,v3,v4,v5] (.node [v247,v248,v1,v185,v4,v5] .nil .nil) (.node [v507,v36,v0,v1,v4,v5] .nil .nil))) (.node [v61,v0,v38,v1,v3,v4] (.node [v61,v83,v1,v3,v4,v5] (.node [v61,v36,v0,v1,v4,v5] .nil .nil) (.node [v61,v0,v103,v4,v5,v261] .nil .nil)) (.node [v61,v0,v1,v3,v4,v80] (.node [v61,v0,v1,v3,v86,v5] .nil .nil) (.node [v61,v0,v1,v3,v4,v5] .nil .nil)))) (.node [v509,v0,v1,v3,v4,v5] (.node [v60,v0,v1,v3,v51,v5] (.node [v60,v0,v38,v1,v3,v4] (.node [v60,v36,v0,v1,v4,v5] .nil .nil) (.node [v60,v0,v1,v54,v4,v5] .nil .nil)) (.node [v60,v0,v1,v3,v4,v5] (.node [v60,v0,v1,v3,v4,v192] .nil .nil) (.node [v510,v0,v1,v3,v4,v5] .nil .nil))) (.node [v511,v36,v1,v2,v4,v5] (.node [v512,v0,v1,v3,v4,v5] (.node [v513,v0,v1,v3,v4,v5] .nil .nil) (.node [v514,v0,v1,v3,v4,v5] .nil .nil)) (.node [v34,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v397,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlll : everyKey (rowOK 4 tree_4) tree_5lrrlll = true := by decide +kernel
def tree_5lrrllr : BinaryTree (List W) := (.node [v515,v36,v1,v2,v4,v5] (.node [v16,v0,v1,v2,v3,v5] (.node [v516,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v3,v4,v398] (.node [v34,v0,v1,v3,v4,v5] .nil .nil) (.node [v517,v36,v1,v2,v4,v5] .nil .nil)) (.node [v518,v0,v1,v2,v3,v5] (.node [v519,v0,v1,v2,v3,v4] .nil .nil) (.node [v16,v0,v1,v266,v3,v5] .nil .nil))) (.node [v520,v0,v1,v2,v3,v4] (.node [v16,v0,v1,v3,v267,v5] (.node [v16,v0,v1,v3,v4,v5] .nil .nil) (.node [v16,v0,v1,v3,v5] .nil .nil)) (.node [v66,v0,v1,v266,v3,v267] (.node [v66,v36,v0,v1,v2,v4] .nil .nil) (.node [v66,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v521,v0,v1,v2,v3,v4] (.node [v12,v0,v1,v3,v4,v5] (.node [v12,v0,v1,v271,v4,v5] (.node [v522,v36,v1,v2,v4,v5] .nil .nil) (.node [v12,v0,v1,v2,v4,v5] .nil .nil)) (.node [v12,v0,v1,v4,v5] (.node [v12,v0,v1,v272,v4,v5] .nil .nil) (.node [v523,v0,v1,v2,v3,v5] .nil .nil))) (.node [v473,v0,v1,v2,v4,v72] (.node [v276,v0,v524,v3,v4,v5] (.node [v276,v19,v0,v3,v4,v5] .nil .nil) (.node [v525,v0,v1,v155,v4,v5] .nil .nil)) (.node [v62,v75,v3,v4,v5,v187] (.node [v526,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllr : everyKey (rowOK 4 tree_4) tree_5lrrllr = true := by decide +kernel
def tree_5lrrll : BinaryTree (List W) := .node [v34,v0,v1,v3,v4] tree_5lrrlll tree_5lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by
  change (_ && everyKey _ tree_5lrrlll && everyKey _ tree_5lrrllr) = true
  rw [ok_tree_5lrrlll, ok_tree_5lrrllr]
  decide +kernel
def tree_5lrrlrl : BinaryTree (List W) := (.node [v527,v228,v1,v2,v3,v5] (.node [v62,v1,v3,v64,v5,v187] (.node [v62,v1,v176,v3,v5,v187] (.node [v62,v38,v1,v3,v4,v187] (.node [v62,v0,v63,v3,v4,v5] .nil .nil) (.node [v62,v63,v3,v4,v5,v187] .nil .nil)) (.node [v62,v1,v9,v3,v4,v5] (.node [v62,v1,v179,v3,v4,v187] .nil .nil) (.node [v62,v1,v71,v4,v5,v187] .nil .nil))) (.node [v62,v1,v3,v4,v183,v187] (.node [v62,v1,v3,v4,v5,v485] (.node [v62,v1,v3,v4,v182,v187] .nil .nil) (.node [v62,v1,v3,v4,v5,v187] .nil .nil)) (.node [v528,v196,v1,v2,v3,v4] (.node [v62,v1,v3,v181,v5,v187] .nil .nil) (.node [v529,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v530,v0,v177,v1,v2,v3] (.node [v233,v0,v1,v2,v3,v152] (.node [v233,v18,v0,v2,v3,v5] (.node [v531,v36,v1,v2,v4,v5] .nil .nil) (.node [v233,v0,v262,v2,v3,v5] .nil .nil)) (.node [v532,v0,v1,v2,v3,v5] (.node [v233,v0,v1,v2,v3,v67] .nil .nil) (.node [v533,v0,v1,v2,v3,v5] .nil .nil))) (.node [v74,v73,v0,v38,v1,v2] (.node [v534,v0,v85,v1,v2,v3] (.node [v530,v0,v1,v2,v3,v5] .nil .nil) (.node [v534,v0,v1,v2,v3,v5] .nil .nil)) (.node [v74,v36,v0,v38,v1,v2] (.node [v74,v73,v0,v1,v2,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrl : everyKey (rowOK 4 tree_4) tree_5lrrlrl = true := by decide +kernel
def tree_5lrrlrr : BinaryTree (List W) := (.node [v251,v535,v2,v3,v4,v5] (.node [v74,v0,v1,v2,v5,v72] (.node [v74,v0,v1,v76,v2,v3] (.node [v74,v0,v38,v1,v2,v72] (.node [v74,v0,v38,v1,v2,v3] .nil .nil) (.node [v74,v0,v38,v2,v3,v395] .nil .nil)) (.node [v74,v0,v1,v2,v3,v5] (.node [v74,v0,v1,v2,v3,v15] .nil .nil) (.node [v74,v0,v1,v2,v3,v160] .nil .nil))) (.node [v536,v0,v1,v2,v4,v58] (.node [v237,v37,v0,v2,v3,v4] (.node [v537,v0,v1,v2,v3,v4] .nil .nil) (.node [v536,v0,v484,v2,v4,v5] .nil .nil)) (.node [v251,v105,v171,v2,v4,v5] (.node [v251,v36,v171,v2,v4,v5] .nil .nil) (.node [v251,v0,v50,v3,v4,v5] .nil .nil)))) (.node [v240,v0,v484,v2,v4,v5] (.node [v251,v171,v2,v3,v4,v191] (.node [v251,v171,v177,v2,v3,v4] (.node [v251,v171,v38,v2,v3,v4] .nil .nil) (.node [v251,v171,v2,v3,v4,v5] .nil .nil)) (.node [v251,v2,v22,v3,v4,v5] (.node [v251,v171,v2,v193,v4,v5] .nil .nil) (.node [v240,v17,v0,v2,v4,v5] .nil .nil))) (.node [v240,v0,v1,v2,v4,v58] (.node [v240,v0,v264,v2,v4,v5] (.node [v240,v0,v538,v2,v4,v5] .nil .nil) (.node [v240,v0,v1,v2,v4,v68] .nil .nil)) (.node [v75,v36,v0,v2,v4,v5] (.node [v539,v0,v38,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrr : everyKey (rowOK 4 tree_4) tree_5lrrlrr = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := .node [v74,v36,v0,v1,v2,v5] tree_5lrrlrl tree_5lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by
  change (_ && everyKey _ tree_5lrrlrl && everyKey _ tree_5lrrlrr) = true
  rw [ok_tree_5lrrlrl, ok_tree_5lrrlrr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v62,v36,v1,v4,v5,v187] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrll : BinaryTree (List W) := (.node [v540,v0,v1,v2,v3,v15] (.node [v541,v0,v2,v3,v4,v5] (.node [v75,v0,v2,v3,v4,v182] (.node [v75,v0,v2,v71,v4,v5] (.node [v75,v0,v542,v2,v3,v4] .nil .nil) (.node [v75,v0,v2,v3,v64,v5] .nil .nil)) (.node [v75,v0,v2,v3,v4,v543] (.node [v75,v0,v2,v3,v4,v5] .nil .nil) (.node [v544,v0,v38,v2,v3,v4] .nil .nil))) (.node [v545,v0,v1,v2,v4,v5] (.node [v546,v0,v2,v3,v4,v5] (.node [v547,v0,v2,v3,v4,v5] .nil .nil) (.node [v548,v0,v2,v3,v4,v5] .nil .nil)) (.node [v549,v0,v1,v2,v4,v5] (.node [v549,v0,v38,v1,v2,v4] .nil .nil) (.node [v550,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v551,v0,v177,v1,v2,v4] (.node [v37,v0,v1,v2,v3,v4] (.node [v540,v196,v1,v2,v3,v4] (.node [v540,v552,v1,v2,v3,v4] .nil .nil) (.node [v37,v0,v38,v2,v3,v4] .nil .nil)) (.node [v37,v0,v2,v3,v4,v5] (.node [v37,v0,v2,v3,v4] .nil .nil) (.node [v37,v0,v2,v3,v4,v395] .nil .nil))) (.node [v73,v0,v38,v2,v4,v395] (.node [v73,v0,v38,v1,v2,v4] (.node [v551,v0,v1,v2,v4,v5] .nil .nil) (.node [v73,v0,v38,v1,v2,v15] .nil .nil)) (.node [v73,v0,v1,v2,v4,v5] (.node [v73,v0,v85,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrll : everyKey (rowOK 4 tree_4) tree_5lrrrll = true := by decide +kernel
def tree_5lrrrlr : BinaryTree (List W) := (.node [v553,v0,v1,v2,v3,v5] (.node [v18,v0,v2,v3,v4,v5] (.node [v554,v0,v1,v2,v3,v4] (.node [v73,v0,v1,v2,v15,v5] (.node [v73,v0,v1,v2,v4,v463] .nil .nil) (.node [v555,v0,v1,v2,v3,v4] .nil .nil)) (.node [v18,v0,v257,v2,v3,v5] (.node [v556,v0,v1,v2,v3,v4] .nil .nil) (.node [v18,v0,v1,v2,v3,v5] .nil .nil))) (.node [v557,v0,v38,v1,v2,v4] (.node [v18,v0,v2,v3,v5] (.node [v18,v0,v2,v3,v125,v5] .nil .nil) (.node [v558,v0,v1,v2,v3,v5] .nil .nil)) (.node [v559,v36,v1,v2,v4,v5] (.node [v557,v0,v1,v2,v4,v5] .nil .nil) (.node [v553,v0,v38,v1,v2,v3] .nil .nil)))) (.node [v19,v0,v1,v3,v4,v5] (.node [v17,v0,v2,v4,v5] (.node [v17,v0,v1,v2,v4,v5] (.node [v17,v0,v103,v2,v4,v5] .nil .nil) (.node [v17,v0,v2,v3,v4,v5] .nil .nil)) (.node [v560,v0,v1,v2,v3,v4] (.node [v17,v0,v2,v4,v5,v261] .nil .nil) (.node [v19,v0,v100,v3,v4,v5] .nil .nil))) (.node [v6,v36,v1,v2,v4,v5] (.node [v19,v0,v165,v3,v4,v5] (.node [v19,v0,v2,v3,v4,v5] .nil .nil) (.node [v19,v0,v3,v4,v5] .nil .nil)) (.node [v561,v0,v1,v2,v562,v5] (.node [v6,v0,v100,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrlr : everyKey (rowOK 4 tree_4) tree_5lrrrlr = true := by decide +kernel
def tree_5lrrrl : BinaryTree (List W) := .node [v73,v0,v1,v2,v4,v72] tree_5lrrrll tree_5lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by
  change (_ && everyKey _ tree_5lrrrll && everyKey _ tree_5lrrrlr) = true
  rw [ok_tree_5lrrrll, ok_tree_5lrrrlr]
  decide +kernel
def tree_5lrrrrl : BinaryTree (List W) := (.node [v36,v563,v1,v2,v4,v5] (.node [v90,v0,v100,v165,v4,v5] (.node [v564,v0,v1,v2,v4,v58] (.node [v565,v0,v168,v1,v2,v3] (.node [v565,v36,v0,v1,v2,v5] .nil .nil) (.node [v565,v0,v1,v2,v3,v5] .nil .nil)) (.node [v566,v0,v1,v2,v4,v5] (.node [v567,v0,v1,v2,v4,v5] .nil .nil) (.node [v568,v0,v1,v2,v4,v5] .nil .nil))) (.node [v90,v0,v1,v2,v4,v569] (.node [v90,v0,v38,v1,v2,v4] (.node [v90,v0,v570,v1,v2,v4] .nil .nil) (.node [v90,v0,v1,v2,v4,v5] .nil .nil)) (.node [v36,v259,v1,v2,v260,v5] (.node [v36,v571,v0,v1,v2,v4] .nil .nil) (.node [v36,v111,v0,v1,v2,v5] .nil .nil)))) (.node [v36,v0,v166,v1,v2,v4] (.node [v36,v572,v1,v2,v4,v5] (.node [v36,v394,v1,v2,v4,v114] (.node [v36,v573,v1,v2,v4,v5] .nil .nil) (.node [v36,v574,v1,v2,v4,v5] .nil .nil)) (.node [v36,v575,v1,v2,v4,v5] (.node [v36,v576,v1,v2,v4,v5] .nil .nil) (.node [v36,v83,v1,v2,v4,v5] .nil .nil))) (.node [v36,v0,v577,v1,v2,v4] (.node [v36,v0,v77,v1,v4,v5] (.node [v36,v0,v100,v165,v4,v5] .nil .nil) (.node [v36,v0,v578,v1,v4,v5] .nil .nil)) (.node [v36,v0,v168,v1,v2,v579] (.node [v36,v0,v168,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrrl = true := by decide +kernel
def tree_5lrrrrr : BinaryTree (List W) := (.node [v36,v0,v1,v580,v2,v5] (.node [v36,v0,v581,v1,v2,v4] (.node [v36,v0,v38,v1,v2,v15] (.node [v36,v0,v257,v2,v125,v5] (.node [v36,v0,v582,v1,v2,v4] .nil .nil) (.node [v36,v0,v38,v1,v2,v4] .nil .nil)) (.node [v36,v0,v85,v1,v2,v4] (.node [v36,v0,v38,v2,v4,v395] .nil .nil) (.node [v36,v0,v177,v1,v2,v4] .nil .nil))) (.node [v36,v0,v1,v76,v2,v4] (.node [v36,v0,v583,v2,v4,v5] (.node [v36,v0,v122,v1,v2,v4] .nil .nil) (.node [v36,v0,v63,v2,v4,v5] .nil .nil)) (.node [v36,v0,v1,v179,v2,v4] (.node [v36,v0,v1,v176,v2,v5] .nil .nil) (.node [v36,v0,v1,v93,v2,v5] .nil .nil)))) (.node [v36,v0,v1,v84,v4,v5] (.node [v36,v0,v1,v397,v4,v398] (.node [v36,v0,v1,v584,v2,v4] (.node [v36,v0,v1,v94,v2,v4] .nil .nil) (.node [v36,v0,v1,v266,v267,v5] .nil .nil)) (.node [v36,v0,v1,v53,v4,v5] (.node [v36,v0,v1,v585,v4,v5] .nil .nil) (.node [v36,v0,v1,v50,v4,v5] .nil .nil))) (.node [v36,v0,v1,v2,v92,v5] (.node [v36,v0,v1,v2,v586,v4] (.node [v36,v0,v1,v2,v70,v4] .nil .nil) (.node [v36,v0,v1,v2,v189,v5] .nil .nil)) (.node [v36,v0,v1,v2,v587,v4] (.node [v36,v0,v1,v2,v588,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrrr = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := .node [v36,v0,v589,v2,v4,v5] tree_5lrrrrl tree_5lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by
  change (_ && everyKey _ tree_5lrrrrl && everyKey _ tree_5lrrrrr) = true
  rw [ok_tree_5lrrrrl, ok_tree_5lrrrrr]
  decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v565,v36,v0,v168,v1,v2] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v75,v0,v38,v2,v3,v4] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v247,v107,v248,v1,v4,v5] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v33,v0,v1,v2,v4,v102] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rlllll : BinaryTree (List W) := (.node [v36,v0,v1,v2,v4,v5] (.node [v36,v0,v1,v2,v51,v5] (.node [v36,v0,v1,v2,v69,v5] (.node [v36,v0,v1,v2,v173,v5] (.node [v36,v0,v1,v2,v46,v5] .nil .nil) (.node [v36,v0,v1,v2,v590,v5] .nil .nil)) (.node [v36,v0,v1,v2,v64,v5] (.node [v36,v0,v1,v2,v371,v160] .nil .nil) (.node [v36,v0,v1,v2,v591,v5] .nil .nil))) (.node [v36,v0,v1,v2,v4,v182] (.node [v36,v0,v1,v2,v4,v592] (.node [v36,v0,v1,v2,v86,v5] .nil .nil) (.node [v36,v0,v1,v2,v4,v78] .nil .nil)) (.node [v36,v0,v1,v2,v4,v192] (.node [v36,v0,v1,v2,v4,v593] .nil .nil) (.node [v36,v0,v1,v2,v4,v80] .nil .nil)))) (.node [v36,v0,v1,v2,v4,v102] (.node [v36,v0,v1,v2,v4,v68] (.node [v36,v0,v1,v2,v4,v594] (.node [v36,v0,v1,v2,v4,v595] .nil .nil) (.node [v36,v0,v1,v2,v4,v596] .nil .nil)) (.node [v36,v0,v1,v2,v4,v597] (.node [v36,v0,v1,v2,v4,v91] .nil .nil) (.node [v36,v0,v1,v2,v4,v183] .nil .nil))) (.node [v36,v0,v1,v2,v4,v598] (.node [v36,v0,v1,v2,v4,v191] (.node [v36,v0,v1,v2,v4,v599] .nil .nil) (.node [v36,v0,v1,v2,v4,v88] .nil .nil)) (.node [v36,v0,v1,v2,v4,v58] (.node [v36,v0,v1,v2,v4,v55] .nil .nil) (.node [v36,v0,v1,v2,v4,v152] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllll : everyKey (rowOK 4 tree_4) tree_5rlllll = true := by decide +kernel
def tree_5rllllr : BinaryTree (List W) := (.node [v36,v0,v1,v600,v4,v5] (.node [v36,v0,v1,v2,v601,v5] (.node [v36,v0,v1,v2,v602,v5] (.node [v36,v0,v1,v2,v174,v5] (.node [v36,v0,v1,v2,v4,v52] .nil .nil) (.node [v36,v0,v1,v2,v48,v5] .nil .nil)) (.node [v36,v0,v1,v2,v194,v5] (.node [v36,v0,v1,v2,v98,v5] .nil .nil) (.node [v36,v0,v1,v2,v97,v5] .nil .nil))) (.node [v36,v0,v1,v2,v15,v5] (.node [v36,v0,v1,v2,v143,v5] (.node [v36,v0,v1,v2,v181,v5] .nil .nil) (.node [v36,v0,v1,v2,v579,v5] .nil .nil)) (.node [v36,v0,v1,v82,v4,v5] (.node [v36,v0,v1,v2,v65,v5] .nil .nil) (.node [v36,v0,v1,v163,v4,v5] .nil .nil)))) (.node [v36,v603,v1,v2,v4,v5] (.node [v36,v604,v1,v2,v4,v5] (.node [v36,v0,v2,v4,v605,v5] (.node [v36,v0,v2,v154,v4,v5] .nil .nil) (.node [v36,v535,v1,v2,v4,v5] .nil .nil)) (.node [v36,v606,v1,v2,v4,v5] (.node [v36,v607,v1,v2,v4,v5] .nil .nil) (.node [v36,v608,v1,v2,v4,v5] .nil .nil))) (.node [v36,v171,v38,v1,v2,v4] (.node [v36,v609,v1,v2,v4,v5] (.node [v36,v610,v1,v2,v4,v5] .nil .nil) (.node [v36,v171,v168,v1,v2,v4] .nil .nil)) (.node [v36,v171,v1,v2,v4,v58] (.node [v36,v171,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllr : everyKey (rowOK 4 tree_4) tree_5rllllr = true := by decide +kernel
def tree_5rllll : BinaryTree (List W) := .node [v36,v0,v1,v2,v4,v67] tree_5rlllll tree_5rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by
  change (_ && everyKey _ tree_5rlllll && everyKey _ tree_5rllllr) = true
  rw [ok_tree_5rlllll, ok_tree_5rllllr]
  decide +kernel
def tree_5rlllrl : BinaryTree (List W) := (.node [v36,v1,v2,v611,v4,v5] (.node [v36,v612,v1,v2,v4,v5] (.node [v36,v613,v1,v2,v4,v5] (.node [v36,v614,v1,v2,v4,v5] (.node [v36,v89,v1,v2,v4,v5] .nil .nil) (.node [v36,v615,v1,v2,v4,v5] .nil .nil)) (.node [v36,v168,v1,v2,v254,v4] (.node [v36,v21,v1,v2,v4,v5] .nil .nil) (.node [v36,v117,v1,v2,v4,v5] .nil .nil))) (.node [v36,v1,v2,v616,v4,v5] (.node [v36,v1,v2,v57,v4,v5] (.node [v36,v38,v1,v2,v254,v4] .nil .nil) (.node [v36,v1,v2,v193,v4,v5] .nil .nil)) (.node [v36,v1,v2,v617,v4,v5] (.node [v36,v1,v2,v618,v4,v5] .nil .nil) (.node [v36,v1,v2,v619,v4,v5] .nil .nil)))) (.node [v620,v0,v1,v2,v4,v5] (.node [v36,v1,v2,v4,v5,v621] (.node [v36,v1,v2,v254,v4,v58] (.node [v36,v1,v2,v254,v4,v5] .nil .nil) (.node [v36,v1,v2,v4,v622,v5] .nil .nil)) (.node [v623,v0,v1,v2,v4,v5] (.node [v624,v0,v1,v2,v4,v5] .nil .nil) (.node [v625,v0,v1,v2,v4,v5] .nil .nil))) (.node [v626,v0,v1,v2,v4,v5] (.node [v627,v0,v1,v2,v4,v5] (.node [v628,v0,v1,v2,v4,v5] .nil .nil) (.node [v629,v0,v1,v2,v4,v5] .nil .nil)) (.node [v105,v0,v630,v1,v2,v4] (.node [v631,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrl : everyKey (rowOK 4 tree_4) tree_5rlllrl = true := by decide +kernel
def tree_5rlllrr : BinaryTree (List W) := (.node [v106,v0,v168,v1,v2,v4] (.node [v107,v0,v1,v2,v4,v5] (.node [v632,v0,v1,v2,v4,v5] (.node [v105,v0,v1,v2,v4,v633] (.node [v105,v0,v1,v2,v4,v5] .nil .nil) (.node [v634,v0,v1,v2,v4,v5] .nil .nil)) (.node [v107,v0,v635,v1,v2,v4] (.node [v636,v0,v1,v2,v4,v5] .nil .nil) (.node [v107,v0,v38,v1,v2,v4] .nil .nil))) (.node [v637,v0,v1,v2,v4,v5] (.node [v638,v0,v1,v2,v4,v5] (.node [v107,v0,v1,v2,v4,v639] .nil .nil) (.node [v387,v196,v1,v2,v3,v4] .nil .nil)) (.node [v255,v0,v1,v2,v4,v5] (.node [v640,v0,v1,v2,v4,v5] .nil .nil) (.node [v106,v111,v0,v1,v2,v5] .nil .nil)))) (.node [v641,v0,v38,v1,v2,v4] (.node [v106,v0,v1,v2,v143,v5] (.node [v106,v0,v1,v2,v4,v5] (.node [v106,v0,v38,v1,v2,v4] .nil .nil) (.node [v106,v0,v1,v2,v4,v463] .nil .nil)) (.node [v642,v0,v1,v2,v4,v5] (.node [v642,v0,v38,v1,v2,v4] .nil .nil) (.node [v643,v0,v1,v2,v4,v5] .nil .nil))) (.node [v644,v0,v1,v2,v4,v5] (.node [v571,v0,v1,v2,v3,v4] (.node [v641,v0,v1,v2,v4,v5] .nil .nil) (.node [v645,v0,v1,v2,v4,v5] .nil .nil)) (.node [v108,v0,v166,v1,v2,v4] (.node [v646,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrr : everyKey (rowOK 4 tree_4) tree_5rlllrr = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := .node [v105,v0,v38,v1,v2,v4] tree_5rlllrl tree_5rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by
  change (_ && everyKey _ tree_5rlllrl && everyKey _ tree_5rlllrr) = true
  rw [ok_tree_5rlllrl, ok_tree_5rlllrr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v36,v647,v1,v2,v4,v5] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrll : BinaryTree (List W) := (.node [v648,v0,v1,v2,v3,v160] (.node [v649,v0,v1,v2,v3,v5] (.node [v650,v0,v1,v2,v4,v5] (.node [v108,v0,v1,v2,v4,v152] (.node [v108,v0,v1,v2,v4,v5] .nil .nil) (.node [v651,v0,v1,v2,v4,v5] .nil .nil)) (.node [v652,v0,v1,v2,v4,v5] (.node [v653,v0,v1,v2,v4,v5] .nil .nil) (.node [v649,v0,v38,v1,v2,v3] .nil .nil))) (.node [v654,v1,v2,v3,v4,v5] (.node [v655,v38,v1,v2,v3,v4] (.node [v656,v1,v2,v3,v4,v5] .nil .nil) (.node [v655,v1,v2,v3,v4,v5] .nil .nil)) (.node [v657,v0,v1,v2,v3,v4] (.node [v658,v1,v2,v3,v4,v5] .nil .nil) (.node [v659,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v259,v1,v2,v3,v660,v5] (.node [v259,v11,v1,v2,v3,v5] (.node [v259,v0,v1,v2,v3,v67] (.node [v259,v0,v1,v2,v3,v152] .nil .nil) (.node [v259,v610,v1,v2,v3,v5] .nil .nil)) (.node [v259,v1,v2,v167,v260,v5] (.node [v259,v38,v1,v2,v3,v260] .nil .nil) (.node [v259,v1,v2,v3,v622,v5] .nil .nil))) (.node [v111,v0,v38,v1,v2,v3] (.node [v661,v0,v1,v2,v3,v5] (.node [v259,v1,v2,v3,v260,v5] .nil .nil) (.node [v258,v0,v1,v2,v3,v5] .nil .nil)) (.node [v111,v0,v1,v2,v172,v5] (.node [v111,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrll : everyKey (rowOK 4 tree_4) tree_5rllrll = true := by decide +kernel
def tree_5rllrlr : BinaryTree (List W) := (.node [v218,v1,v2,v3,v4,v114] (.node [v394,v0,v1,v2,v3,v65] (.node [v573,v1,v2,v3,v260,v5] (.node [v662,v0,v1,v2,v3,v5] (.node [v663,v0,v1,v2,v3,v5] .nil .nil) (.node [v563,v1,v2,v3,v260,v5] .nil .nil)) (.node [v394,v0,v1,v2,v3,v143] (.node [v664,v1,v2,v3,v260,v5] .nil .nil) (.node [v394,v0,v1,v2,v3,v15] .nil .nil))) (.node [v394,v1,v2,v3,v4,v621] (.node [v394,v40,v1,v2,v3,v4] (.node [v394,v665,v1,v2,v3,v4] .nil .nil) (.node [v394,v1,v2,v169,v4,v114] .nil .nil)) (.node [v394,v1,v2,v3,v4,v114] (.node [v394,v1,v2,v3,v4,v110] .nil .nil) (.node [v575,v1,v2,v3,v4,v114] .nil .nil)))) (.node [v83,v1,v84,v3,v4,v5] (.node [v666,v1,v2,v3,v4,v5] (.node [v109,v0,v1,v2,v4,v5] (.node [v109,v0,v38,v1,v2,v4] .nil .nil) (.node [v392,v1,v2,v3,v4,v114] .nil .nil)) (.node [v83,v103,v2,v4,v5,v261] (.node [v83,v103,v1,v2,v4,v5] .nil .nil) (.node [v83,v38,v1,v2,v3,v4] .nil .nil))) (.node [v83,v1,v2,v272,v4,v5] (.node [v83,v1,v2,v3,v4,v80] (.node [v83,v1,v2,v3,v86,v5] .nil .nil) (.node [v83,v1,v2,v3,v4,v5] .nil .nil)) (.node [v667,v1,v2,v3,v4,v5] (.node [v83,v1,v2,v4,v5,v463] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlr : everyKey (rowOK 4 tree_4) tree_5rllrlr = true := by decide +kernel
def tree_5rllrl : BinaryTree (List W) := .node [v663,v0,v38,v1,v2,v3] tree_5rllrll tree_5rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by
  change (_ && everyKey _ tree_5rllrll && everyKey _ tree_5rllrlr) = true
  rw [ok_tree_5rllrll, ok_tree_5rllrlr]
  decide +kernel
def tree_5rllrrl : BinaryTree (List W) := (.node [v0,v668,v1,v2,v3,v5] (.node [v0,v669,v1,v2,v3,v5] (.node [v670,v1,v2,v3,v4,v5] (.node [v671,v1,v2,v3,v4,v5] (.node [v672,v1,v2,v3,v4,v5] .nil .nil) (.node [v673,v1,v2,v3,v4,v5] .nil .nil)) (.node [v674,v1,v2,v3,v4,v5] (.node [v675,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v676,v1,v2,v3,v4] .nil .nil))) (.node [v0,v166,v1,v2,v3,v4] (.node [v0,v677,v1,v2,v3,v4] (.node [v0,v678,v1,v2,v3,v5] .nil .nil) (.node [v0,v679,v1,v2,v3,v4] .nil .nil)) (.node [v0,v680,v1,v2,v3,v4] (.node [v0,v166,v1,v2,v170,v4] .nil .nil) (.node [v0,v681,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v40,v1,v2,v3,v4] (.node [v0,v682,v1,v2,v3,v4] (.node [v0,v228,v1,v82,v3,v5] (.node [v0,v683,v1,v2,v3,v4] .nil .nil) (.node [v0,v684,v1,v2,v3,v4] .nil .nil)) (.node [v0,v552,v1,v2,v4,v72] (.node [v0,v11,v1,v2,v3,v5] .nil .nil) (.node [v0,v196,v1,v2,v4,v72] .nil .nil))) (.node [v0,v21,v1,v2,v4,v5] (.node [v0,v685,v1,v3,v4,v5] (.node [v0,v686,v38,v2,v3,v4] .nil .nil) (.node [v0,v687,v1,v2,v3,v4] .nil .nil)) (.node [v0,v688,v1,v2,v3,v4] (.node [v0,v689,v1,v3,v267,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrl : everyKey (rowOK 4 tree_4) tree_5rllrrl = true := by decide +kernel
def tree_5rllrrr : BinaryTree (List W) := (.node [v0,v77,v38,v1,v3,v4] (.node [v0,v100,v690,v3,v4,v5] (.node [v0,v100,v1,v3,v181,v5] (.node [v0,v100,v38,v165,v3,v4] (.node [v0,v691,v1,v188,v3,v4] .nil .nil) (.node [v0,v100,v1,v3,v97,v5] .nil .nil)) (.node [v0,v100,v95,v165,v3,v4] (.node [v0,v100,v692,v3,v4,v5] .nil .nil) (.node [v0,v100,v693,v3,v4,v5] .nil .nil))) (.node [v0,v694,v38,v2,v3,v4] (.node [v0,v100,v165,v3,v4,v5] (.node [v0,v100,v695,v3,v4,v5] .nil .nil) (.node [v0,v100,v165,v96,v4,v5] .nil .nil)) (.node [v0,v696,v1,v3,v4,v5] (.node [v0,v697,v38,v2,v3,v4] .nil .nil) (.node [v0,v698,v1,v3,v4,v5] .nil .nil)))) (.node [v0,v699,v1,v2,v4,v5] (.node [v0,v700,v1,v3,v4,v5] (.node [v0,v77,v1,v3,v4,v5] (.node [v0,v77,v1,v76,v3,v4] .nil .nil) (.node [v0,v77,v1,v3,v4,v102] .nil .nil)) (.node [v0,v578,v1,v3,v4,v5] (.node [v0,v701,v1,v3,v4,v5] .nil .nil) (.node [v0,v702,v1,v3,v4,v5] .nil .nil))) (.node [v0,v577,v1,v2,v3,v4] (.node [v0,v570,v1,v2,v3,v4] (.node [v0,v703,v1,v2,v3,v4] .nil .nil) (.node [v0,v635,v1,v2,v3,v4] .nil .nil)) (.node [v0,v704,v1,v2,v3,v4] (.node [v0,v630,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrr : everyKey (rowOK 4 tree_4) tree_5rllrrr = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := .node [v0,v691,v1,v2,v4,v72] tree_5rllrrl tree_5rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by
  change (_ && everyKey _ tree_5rllrrl && everyKey _ tree_5rllrrr) = true
  rw [ok_tree_5rllrrl, ok_tree_5rllrrr]
  decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v705,v1,v2,v3,v4,v5] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v108,v0,v38,v1,v2,v4] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrlll : BinaryTree (List W) := (.node [v0,v103,v2,v86,v5,v261] (.node [v0,v706,v2,v3,v4,v5] (.node [v0,v707,v1,v2,v4,v5] (.node [v0,v168,v1,v2,v4,v58] (.node [v0,v168,v1,v2,v3,v579] .nil .nil) (.node [v0,v168,v1,v2,v4,v463] .nil .nil)) (.node [v0,v708,v1,v2,v4,v5] (.node [v0,v709,v1,v2,v4,v5] .nil .nil) (.node [v0,v710,v1,v2,v4,v5] .nil .nil))) (.node [v0,v711,v1,v2,v3,v4] (.node [v0,v582,v1,v2,v3,v4] (.node [v0,v589,v2,v3,v4,v5] .nil .nil) (.node [v0,v712,v1,v2,v3,v5] .nil .nil)) (.node [v0,v103,v38,v2,v4,v261] (.node [v0,v713,v1,v2,v4,v72] .nil .nil) (.node [v0,v103,v84,v4,v5,v261] .nil .nil)))) (.node [v0,v116,v38,v2,v3,v4] (.node [v0,v714,v38,v2,v3,v4] (.node [v0,v103,v2,v4,v5,v59] (.node [v0,v103,v2,v4,v80,v261] .nil .nil) (.node [v0,v103,v2,v4,v5,v261] .nil .nil)) (.node [v0,v715,v1,v2,v3,v4] (.node [v0,v117,v2,v4,v5,v261] .nil .nil) (.node [v0,v716,v1,v2,v3,v4] .nil .nil))) (.node [v0,v257,v1,v82,v3,v5] (.node [v0,v717,v1,v2,v3,v15] (.node [v0,v116,v2,v4,v5,v261] .nil .nil) (.node [v0,v257,v38,v2,v3,v125] .nil .nil)) (.node [v0,v257,v2,v3,v78,v125] (.node [v0,v257,v718,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlll : everyKey (rowOK 4 tree_4) tree_5rlrlll = true := by decide +kernel
def tree_5rlrllr : BinaryTree (List W) := (.node [v0,v38,v1,v266,v3,v267] (.node [v0,v719,v63,v2,v3,v4] (.node [v0,v720,v2,v3,v125,v5] (.node [v0,v257,v2,v3,v125,v5] (.node [v0,v257,v2,v3,v721,v5] .nil .nil) (.node [v0,v722,v38,v2,v3,v4] .nil .nil)) (.node [v0,v723,v2,v3,v125,v5] (.node [v0,v723,v38,v2,v3,v4] .nil .nil) (.node [v0,v724,v1,v2,v3,v5] .nil .nil))) (.node [v0,v38,v1,v176,v2,v3] (.node [v0,v38,v725,v1,v2,v4] (.node [v0,v719,v1,v2,v3,v4] .nil .nil) (.node [v0,v38,v63,v2,v3,v4] .nil .nil)) (.node [v0,v38,v1,v271,v272,v4] (.node [v0,v38,v1,v93,v2,v3] .nil .nil) (.node [v0,v38,v1,v726,v3,v4] .nil .nil)))) (.node [v0,v38,v1,v2,v727,v3] (.node [v0,v38,v1,v2,v728,v4] (.node [v0,v38,v1,v84,v3,v4] (.node [v0,v38,v1,v50,v3,v4] .nil .nil) (.node [v0,v38,v1,v2,v729,v4] .nil .nil)) (.node [v0,v38,v1,v2,v730,v3] (.node [v0,v38,v1,v2,v189,v3] .nil .nil) (.node [v0,v38,v1,v2,v92,v3] .nil .nil))) (.node [v0,v38,v1,v2,v731,v4] (.node [v0,v38,v1,v2,v46,v3] (.node [v0,v38,v1,v2,v274,v142] .nil .nil) (.node [v0,v38,v1,v2,v732,v3] .nil .nil)) (.node [v0,v38,v1,v2,v733,v4] (.node [v0,v38,v1,v2,v167,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllr : everyKey (rowOK 4 tree_4) tree_5rlrllr = true := by decide +kernel
def tree_5rlrll : BinaryTree (List W) := .node [v0,v257,v2,v3,v734,v5] tree_5rlrlll tree_5rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by
  change (_ && everyKey _ tree_5rlrlll && everyKey _ tree_5rlrllr) = true
  rw [ok_tree_5rlrlll, ok_tree_5rlrllr]
  decide +kernel
def tree_5rlrlrl : BinaryTree (List W) := (.node [v0,v38,v1,v2,v3,v97] (.node [v0,v38,v1,v2,v3,v4] (.node [v0,v38,v1,v2,v3,v69] (.node [v0,v38,v1,v2,v54,v4] (.node [v0,v38,v1,v2,v71,v4] .nil .nil) (.node [v0,v38,v1,v2,v3,v173] .nil .nil)) (.node [v0,v38,v1,v2,v3,v51] (.node [v0,v38,v1,v2,v3,v64] .nil .nil) (.node [v0,v38,v1,v2,v3,v86] .nil .nil))) (.node [v0,v38,v1,v2,v3,v735] (.node [v0,v38,v1,v2,v3,v736] (.node [v0,v38,v1,v2,v3,v174] .nil .nil) (.node [v0,v38,v1,v2,v3,v48] .nil .nil)) (.node [v0,v38,v1,v2,v3,v737] (.node [v0,v38,v1,v2,v3,v98] .nil .nil) (.node [v0,v38,v1,v2,v3,v194] .nil .nil)))) (.node [v0,v38,v1,v2,v738,v4] (.node [v0,v38,v1,v2,v3,v148] (.node [v0,v38,v1,v2,v3,v146] (.node [v0,v38,v1,v2,v3,v181] .nil .nil) (.node [v0,v38,v1,v2,v3,v143] .nil .nil)) (.node [v0,v38,v1,v2,v3,v15] (.node [v0,v38,v1,v2,v3,v147] .nil .nil) (.node [v0,v38,v1,v2,v3,v65] .nil .nil))) (.node [v0,v38,v1,v2,v172,v4] (.node [v0,v38,v1,v2,v170,v4] (.node [v0,v38,v1,v2,v135,v4] .nil .nil) (.node [v0,v38,v1,v2,v739,v4] .nil .nil)) (.node [v0,v38,v1,v2,v193,v4] (.node [v0,v38,v1,v2,v185,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrl : everyKey (rowOK 4 tree_4) tree_5rlrlrl = true := by decide +kernel
def tree_5rlrlrr : BinaryTree (List W) := (.node [v0,v38,v2,v3,v4,v740] (.node [v0,v38,v1,v157,v3,v4] (.node [v0,v38,v1,v2,v4,v55] (.node [v0,v38,v1,v2,v96,v4] (.node [v0,v38,v1,v2,v741,v4] .nil .nil) (.node [v0,v38,v1,v2,v4,v151] .nil .nil)) (.node [v0,v38,v1,v2,v15,v72] (.node [v0,v38,v1,v2,v4,v72] .nil .nil) (.node [v0,v38,v1,v82,v3,v4] .nil .nil))) (.node [v0,v38,v742,v2,v3,v4] (.node [v0,v38,v743,v2,v3,v4] (.node [v0,v38,v744,v2,v3,v4] .nil .nil) (.node [v0,v38,v745,v2,v3,v4] .nil .nil)) (.node [v0,v38,v2,v746,v3,v4] (.node [v0,v38,v718,v2,v3,v4] .nil .nil) (.node [v0,v38,v2,v3,v4,v747] .nil .nil)))) (.node [v0,v748,v1,v2,v3,v4] (.node [v0,v38,v2,v4,v395,v72] (.node [v0,v38,v2,v3,v4,v395] (.node [v0,v38,v2,v3,v4,v749] .nil .nil) (.node [v0,v38,v2,v3,v15,v395] .nil .nil)) (.node [v0,v750,v1,v2,v3,v4] (.node [v0,v751,v1,v2,v3,v4] .nil .nil) (.node [v0,v752,v1,v2,v3,v4] .nil .nil))) (.node [v0,v753,v1,v2,v3,v4] (.node [v0,v754,v1,v2,v3,v4] (.node [v0,v542,v1,v2,v3,v4] .nil .nil) (.node [v0,v755,v1,v2,v3,v4] .nil .nil)) (.node [v0,v756,v1,v2,v3,v4] (.node [v0,v391,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrr : everyKey (rowOK 4 tree_4) tree_5rlrlrr = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := .node [v0,v38,v1,v2,v136,v4] tree_5rlrlrl tree_5rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by
  change (_ && everyKey _ tree_5rlrlrl && everyKey _ tree_5rlrlrr) = true
  rw [ok_tree_5rlrlrl, ok_tree_5rlrlrr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v38,v1,v2,v169,v4] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrll : BinaryTree (List W) := (.node [v0,v124,v1,v2,v3,v4] (.node [v0,v177,v1,v2,v4,v150] (.node [v0,v757,v1,v2,v3,v4] (.node [v0,v85,v1,v2,v4,v463] (.node [v0,v85,v1,v2,v3,v758] .nil .nil) (.node [v0,v759,v1,v2,v3,v4] .nil .nil)) (.node [v0,v177,v1,v2,v3,v4] (.node [v0,v760,v1,v2,v3,v4] .nil .nil) (.node [v0,v177,v1,v2,v3,v149] .nil .nil))) (.node [v0,v761,v1,v2,v3,v4] (.node [v0,v725,v1,v2,v4,v5] (.node [v0,v581,v1,v2,v3,v4] .nil .nil) (.node [v0,v762,v1,v2,v3,v4] .nil .nil)) (.node [v0,v763,v1,v2,v3,v4] (.node [v0,v122,v1,v2,v3,v4] .nil .nil) (.node [v0,v764,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v63,v2,v3,v4,v182] (.node [v0,v270,v2,v3,v125,v5] (.node [v0,v765,v1,v2,v3,v4] (.node [v0,v766,v2,v3,v4,v5] .nil .nil) (.node [v0,v268,v2,v4,v5,v261] .nil .nil)) (.node [v0,v63,v2,v71,v4,v5] (.node [v0,v583,v2,v3,v4,v5] .nil .nil) (.node [v0,v63,v2,v3,v64,v5] .nil .nil))) (.node [v0,v767,v2,v3,v4,v5] (.node [v0,v768,v2,v3,v4,v5] (.node [v0,v63,v2,v3,v4,v5] .nil .nil) (.node [v0,v769,v2,v3,v4,v5] .nil .nil)) (.node [v0,v770,v2,v3,v4,v5] (.node [v0,v771,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrll : everyKey (rowOK 4 tree_4) tree_5rlrrll = true := by decide +kernel
def tree_5rlrrlr : BinaryTree (List W) := (.node [v0,v1,v772,v2,v3,v5] (.node [v0,v1,v76,v82,v3,v4] (.node [v0,v1,v773,v2,v3,v4] (.node [v0,v774,v2,v3,v4,v5] (.node [v0,v775,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v776,v2,v3,v4] .nil .nil)) (.node [v0,v1,v76,v2,v3,v4] (.node [v0,v1,v777,v2,v3,v4] .nil .nil) (.node [v0,v1,v76,v2,v3,v160] .nil .nil))) (.node [v0,v1,v778,v2,v3,v5] (.node [v0,v1,v779,v2,v3,v4] (.node [v0,v1,v780,v2,v3,v4] .nil .nil) (.node [v0,v1,v781,v2,v3,v5] .nil .nil)) (.node [v0,v1,v176,v2,v3,v5] (.node [v0,v1,v176,v179,v2,v3] .nil .nil) (.node [v0,v1,v176,v2,v3,v183] .nil .nil)))) (.node [v0,v1,v93,v94,v2,v3] (.node [v0,v1,v9,v3,v4,v5] (.node [v0,v1,v179,v2,v3,v4] (.node [v0,v1,v782,v2,v3,v4] .nil .nil) (.node [v0,v1,v179,v2,v3,v181] .nil .nil)) (.node [v0,v1,v783,v2,v3,v5] (.node [v0,v1,v784,v2,v3,v4] .nil .nil) (.node [v0,v1,v785,v2,v3,v5] .nil .nil))) (.node [v0,v1,v786,v2,v3,v5] (.node [v0,v1,v93,v2,v3,v91] (.node [v0,v1,v93,v2,v3,v5] .nil .nil) (.node [v0,v1,v787,v2,v3,v5] .nil .nil)) (.node [v0,v1,v788,v2,v3,v5] (.node [v0,v1,v580,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrlr : everyKey (rowOK 4 tree_4) tree_5rlrrlr = true := by decide +kernel
def tree_5rlrrl : BinaryTree (List W) := .node [v0,v789,v2,v3,v4,v5] tree_5rlrrll tree_5rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by
  change (_ && everyKey _ tree_5rlrrll && everyKey _ tree_5rlrrlr) = true
  rw [ok_tree_5rlrrll, ok_tree_5rlrrlr]
  decide +kernel
def tree_5rlrrrl : BinaryTree (List W) := (.node [v0,v1,v726,v3,v4,v5] (.node [v0,v1,v790,v2,v3,v4] (.node [v0,v1,v94,v2,v3,v97] (.node [v0,v1,v791,v2,v3,v4] (.node [v0,v1,v792,v2,v3,v4] .nil .nil) (.node [v0,v1,v94,v2,v3,v4] .nil .nil)) (.node [v0,v1,v793,v2,v3,v4] (.node [v0,v1,v794,v2,v3,v4] .nil .nil) (.node [v0,v1,v584,v2,v3,v4] .nil .nil))) (.node [v0,v1,v271,v96,v4,v5] (.node [v0,v1,v271,v69,v272,v5] (.node [v0,v1,v795,v2,v3,v4] .nil .nil) (.node [v0,v1,v271,v155,v4,v5] .nil .nil)) (.node [v0,v1,v370,v272,v4,v5] (.node [v0,v1,v271,v272,v4,v5] .nil .nil) (.node [v0,v1,v396,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v796,v3,v267,v5] (.node [v0,v1,v266,v3,v267,v5] (.node [v0,v1,v266,v3,v797,v5] (.node [v0,v1,v266,v82,v3,v5] .nil .nil) (.node [v0,v1,v266,v3,v162,v5] .nil .nil)) (.node [v0,v1,v798,v2,v3,v4] (.node [v0,v1,v266,v3,v267,v67] .nil .nil) (.node [v0,v1,v799,v3,v267,v5] .nil .nil))) (.node [v0,v1,v397,v188,v3,v4] (.node [v0,v1,v397,v2,v4,v72] (.node [v0,v1,v800,v2,v3,v5] .nil .nil) (.node [v0,v1,v397,v801,v3,v4] .nil .nil)) (.node [v0,v1,v397,v3,v4,v398] (.node [v0,v1,v397,v3,v4,v156] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrl : everyKey (rowOK 4 tree_4) tree_5rlrrrl = true := by decide +kernel
def tree_5rlrrrr : BinaryTree (List W) := (.node [v0,v1,v84,v3,v86,v5] (.node [v0,v1,v53,v3,v4,v5] (.node [v0,v1,v802,v3,v4,v5] (.node [v0,v1,v803,v3,v4,v398] (.node [v0,v1,v198,v3,v4,v398] .nil .nil) (.node [v0,v1,v804,v2,v3,v4] .nil .nil)) (.node [v0,v1,v805,v3,v267,v5] (.node [v0,v1,v805,v3,v4,v398] .nil .nil) (.node [v0,v1,v585,v3,v4,v5] .nil .nil))) (.node [v0,v1,v50,v3,v4,v5] (.node [v0,v1,v50,v3,v51,v5] (.node [v0,v1,v50,v54,v4,v5] .nil .nil) (.node [v0,v1,v50,v3,v4,v192] .nil .nil)) (.node [v0,v1,v806,v3,v4,v5] (.node [v0,v1,v807,v3,v4,v5] .nil .nil) (.node [v0,v1,v808,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v809,v3,v4,v5] (.node [v0,v1,v84,v272,v4,v5] (.node [v0,v1,v84,v3,v4,v5] (.node [v0,v1,v84,v3,v4,v80] .nil .nil) (.node [v0,v1,v84,v96,v4,v5] .nil .nil)) (.node [v0,v1,v810,v3,v4,v5] (.node [v0,v1,v811,v3,v4,v5] .nil .nil) (.node [v0,v1,v399,v3,v4,v5] .nil .nil))) (.node [v0,v1,v812,v3,v4,v5] (.node [v0,v1,v813,v3,v4,v5] (.node [v0,v1,v814,v3,v4,v5] .nil .nil) (.node [v0,v1,v815,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v816,v3,v4] (.node [v0,v1,v817,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrr : everyKey (rowOK 4 tree_4) tree_5rlrrrr = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := .node [v0,v1,v397,v3,v65,v398] tree_5rlrrrl tree_5rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by
  change (_ && everyKey _ tree_5rlrrrl && everyKey _ tree_5rlrrrr) = true
  rw [ok_tree_5rlrrrl, ok_tree_5rlrrrr]
  decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v818,v2,v3,v4] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v85,v1,v2,v3,v4] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v168,v1,v2,v3,v4] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrllll : BinaryTree (List W) := (.node [v0,v1,v2,v819,v3,v5] (.node [v0,v1,v2,v820,v3,v5] (.node [v0,v1,v2,v821,v3,v4] (.node [v0,v1,v2,v70,v3,v822] (.node [v0,v1,v2,v70,v3,v4] .nil .nil) (.node [v0,v1,v2,v586,v3,v4] .nil .nil)) (.node [v0,v1,v2,v728,v4,v5] (.node [v0,v1,v2,v729,v4,v5] .nil .nil) (.node [v0,v1,v2,v823,v3,v5] .nil .nil))) (.node [v0,v1,v2,v824,v3,v5] (.node [v0,v1,v2,v189,v3,v825] (.node [v0,v1,v2,v189,v3,v5] .nil .nil) (.node [v0,v1,v2,v730,v3,v5] .nil .nil)) (.node [v0,v1,v2,v92,v3,v5] (.node [v0,v1,v2,v826,v3,v5] .nil .nil) (.node [v0,v1,v2,v92,v3,v158] .nil .nil)))) (.node [v0,v1,v2,v827,v3,v4] (.node [v0,v1,v2,v828,v3,v4] (.node [v0,v1,v2,v829,v3,v5] (.node [v0,v1,v2,v727,v3,v5] .nil .nil) (.node [v0,v1,v2,v588,v3,v5] .nil .nil)) (.node [v0,v1,v2,v830,v3,v4] (.node [v0,v1,v2,v587,v3,v4] .nil .nil) (.node [v0,v1,v2,v831,v3,v4] .nil .nil))) (.node [v0,v1,v2,v95,v3,v832] (.node [v0,v1,v2,v833,v3,v4] (.node [v0,v1,v2,v834,v3,v4] .nil .nil) (.node [v0,v1,v2,v95,v3,v4] .nil .nil)) (.node [v0,v1,v2,v835,v3,v4] (.node [v0,v1,v2,v836,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllll : everyKey (rowOK 4 tree_4) tree_5rrllll = true := by decide +kernel
def tree_5rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v273,v3,v5] (.node [v0,v1,v2,v274,v837,v5] (.node [v0,v1,v2,v274,v3,v152] (.node [v0,v1,v2,v186,v3,v4] (.node [v0,v1,v2,v838,v3,v4] .nil .nil) (.node [v0,v1,v2,v188,v3,v15] .nil .nil)) (.node [v0,v1,v2,v274,v839,v5] (.node [v0,v1,v2,v274,v3,v67] .nil .nil) (.node [v0,v1,v2,v274,v170,v5] .nil .nil))) (.node [v0,v1,v2,v274,v142,v5] (.node [v0,v1,v2,v274,v562,v5] (.node [v0,v1,v2,v274,v174,v5] .nil .nil) (.node [v0,v1,v2,v274,v840,v5] .nil .nil)) (.node [v0,v1,v2,v449,v3,v5] (.node [v0,v1,v2,v274,v142,v52] .nil .nil) (.node [v0,v1,v2,v841,v3,v5] .nil .nil)))) (.node [v0,v1,v2,v842,v4,v5] (.node [v0,v1,v2,v843,v3,v4] (.node [v0,v1,v2,v46,v3,v160] (.node [v0,v1,v2,v46,v3,v5] .nil .nil) (.node [v0,v1,v2,v732,v3,v5] .nil .nil)) (.node [v0,v1,v2,v844,v4,v5] (.node [v0,v1,v2,v731,v4,v5] .nil .nil) (.node [v0,v1,v2,v845,v4,v5] .nil .nil))) (.node [v0,v1,v2,v846,v4,v5] (.node [v0,v1,v2,v167,v4,v5] (.node [v0,v1,v2,v847,v4,v5] .nil .nil) (.node [v0,v1,v2,v167,v4,v848] .nil .nil)) (.node [v0,v1,v2,v849,v4,v5] (.node [v0,v1,v2,v850,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllr : everyKey (rowOK 4 tree_4) tree_5rrlllr = true := by decide +kernel
def tree_5rrlll : BinaryTree (List W) := .node [v0,v1,v2,v851,v3,v4] tree_5rrllll tree_5rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by
  change (_ && everyKey _ tree_5rrllll && everyKey _ tree_5rrlllr) = true
  rw [ok_tree_5rrllll, ok_tree_5rrlllr]
  decide +kernel
def tree_5rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v852,v4,v5] (.node [v0,v1,v2,v733,v4,v5] (.node [v0,v1,v2,v853,v4,v463] (.node [v0,v1,v2,v459,v4,v72] (.node [v0,v1,v2,v459,v4,v58] .nil .nil) (.node [v0,v1,v2,v459,v4,v463] .nil .nil)) (.node [v0,v1,v2,v279,v4,v5] (.node [v0,v1,v2,v205,v4,v463] .nil .nil) (.node [v0,v1,v2,v854,v4,v5] .nil .nil))) (.node [v0,v1,v2,v278,v4,v5] (.node [v0,v1,v2,v169,v4,v58] (.node [v0,v1,v2,v169,v4,v5] .nil .nil) (.node [v0,v1,v2,v169,v4,v463] .nil .nil)) (.node [v0,v1,v2,v855,v4,v5] (.node [v0,v1,v2,v856,v4,v5] .nil .nil) (.node [v0,v1,v2,v857,v4,v463] .nil .nil)))) (.node [v0,v1,v2,v54,v51,v5] (.node [v0,v1,v2,v71,v4,v5] (.node [v0,v1,v2,v71,v64,v5] (.node [v0,v1,v2,v858,v4,v5] .nil .nil) (.node [v0,v1,v2,v71,v4,v182] .nil .nil)) (.node [v0,v1,v2,v859,v4,v5] (.node [v0,v1,v2,v860,v4,v5] .nil .nil) (.node [v0,v1,v2,v861,v4,v5] .nil .nil))) (.node [v0,v1,v2,v862,v4,v5] (.node [v0,v1,v2,v54,v4,v5] (.node [v0,v1,v2,v54,v4,v192] .nil .nil) (.node [v0,v1,v2,v863,v4,v5] .nil .nil)) (.node [v0,v1,v2,v864,v4,v5] (.node [v0,v1,v2,v865,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrl : everyKey (rowOK 4 tree_4) tree_5rrllrl = true := by decide +kernel
def tree_5rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v404,v4] (.node [v0,v1,v2,v3,v866,v5] (.node [v0,v1,v2,v867,v4,v5] (.node [v0,v1,v2,v868,v4,v5] (.node [v0,v1,v2,v869,v4,v5] .nil .nil) (.node [v0,v1,v2,v870,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v871,v5] (.node [v0,v1,v2,v872,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v873,v4] .nil .nil))) (.node [v0,v1,v2,v3,v400,v5] (.node [v0,v1,v2,v3,v173,v5] (.node [v0,v1,v2,v3,v874,v5] .nil .nil) (.node [v0,v1,v2,v3,v173,v401] .nil .nil)) (.node [v0,v1,v2,v3,v402,v5] (.node [v0,v1,v2,v3,v403,v5] .nil .nil) (.node [v0,v1,v2,v3,v875,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v876,v5] (.node [v0,v1,v2,v3,v590,v5] (.node [v0,v1,v2,v3,v877,v5] (.node [v0,v1,v2,v3,v878,v4] .nil .nil) (.node [v0,v1,v2,v3,v879,v4] .nil .nil)) (.node [v0,v1,v2,v3,v69,v5] (.node [v0,v1,v2,v3,v880,v5] .nil .nil) (.node [v0,v1,v2,v3,v69,v881] .nil .nil))) (.node [v0,v1,v2,v3,v371,v160] (.node [v0,v1,v2,v3,v882,v5] (.node [v0,v1,v2,v3,v405,v5] .nil .nil) (.node [v0,v1,v2,v3,v371,v15] .nil .nil)) (.node [v0,v1,v2,v3,v883,v160] (.node [v0,v1,v2,v3,v200,v160] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrr : everyKey (rowOK 4 tree_4) tree_5rrllrr = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := .node [v0,v1,v2,v884,v4,v5] tree_5rrllrl tree_5rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by
  change (_ && everyKey _ tree_5rrllrl && everyKey _ tree_5rrllrr) = true
  rw [ok_tree_5rrllrl, ok_tree_5rrllrr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v885,v4,v5] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v886,v5] (.node [v0,v1,v2,v3,v64,v182] (.node [v0,v1,v2,v3,v280,v5] (.node [v0,v1,v2,v3,v887,v160] (.node [v0,v1,v2,v3,v888,v5] .nil .nil) (.node [v0,v1,v2,v3,v281,v5] .nil .nil)) (.node [v0,v1,v2,v3,v406,v5] (.node [v0,v1,v2,v3,v889,v160] .nil .nil) (.node [v0,v1,v2,v3,v890,v5] .nil .nil))) (.node [v0,v1,v2,v3,v891,v5] (.node [v0,v1,v2,v3,v892,v5] (.node [v0,v1,v2,v3,v64,v5] .nil .nil) (.node [v0,v1,v2,v3,v893,v5] .nil .nil)) (.node [v0,v1,v2,v3,v51,v192] (.node [v0,v1,v2,v3,v591,v5] .nil .nil) (.node [v0,v1,v2,v3,v51,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v894,v5] (.node [v0,v1,v2,v3,v86,v5] (.node [v0,v1,v2,v3,v895,v5] (.node [v0,v1,v2,v3,v896,v5] .nil .nil) (.node [v0,v1,v2,v3,v86,v80] .nil .nil)) (.node [v0,v1,v2,v3,v408,v5] (.node [v0,v1,v2,v3,v897,v5] .nil .nil) (.node [v0,v1,v2,v3,v898,v5] .nil .nil))) (.node [v0,v1,v2,v3,v899,v5] (.node [v0,v1,v2,v3,v900,v5] (.node [v0,v1,v2,v3,v901,v5] .nil .nil) (.node [v0,v1,v2,v3,v902,v5] .nil .nil)) (.node [v0,v1,v2,v3,v903,v5] (.node [v0,v1,v2,v3,v904,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrll : everyKey (rowOK 4 tree_4) tree_5rrlrll = true := by decide +kernel
def tree_5rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v905] (.node [v0,v1,v2,v3,v4,v906] (.node [v0,v1,v2,v3,v4,v907] (.node [v0,v1,v2,v3,v4,v908] (.node [v0,v1,v2,v3,v4,v592] .nil .nil) (.node [v0,v1,v2,v3,v4,v909] .nil .nil)) (.node [v0,v1,v2,v3,v4,v910] (.node [v0,v1,v2,v3,v4,v78] .nil .nil) (.node [v0,v1,v2,v3,v4,v911] .nil .nil))) (.node [v0,v1,v2,v3,v4,v912] (.node [v0,v1,v2,v3,v4,v141] (.node [v0,v1,v2,v3,v4,v913] .nil .nil) (.node [v0,v1,v2,v3,v4,v914] .nil .nil)) (.node [v0,v1,v2,v3,v4,v915] (.node [v0,v1,v2,v3,v4,v182] .nil .nil) (.node [v0,v1,v2,v3,v4,v916] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v407] (.node [v0,v1,v2,v3,v4,v917] (.node [v0,v1,v2,v3,v4,v192] (.node [v0,v1,v2,v3,v4,v593] .nil .nil) (.node [v0,v1,v2,v3,v4,v918] .nil .nil)) (.node [v0,v1,v2,v3,v4,v80] (.node [v0,v1,v2,v3,v4,v919] .nil .nil) (.node [v0,v1,v2,v3,v4,v920] .nil .nil))) (.node [v0,v1,v2,v3,v4,v921] (.node [v0,v1,v2,v3,v4,v922] (.node [v0,v1,v2,v3,v4,v923] .nil .nil) (.node [v0,v1,v2,v3,v4,v924] .nil .nil)) (.node [v0,v1,v2,v3,v4,v925] (.node [v0,v1,v2,v3,v4,v926] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlr : everyKey (rowOK 4 tree_4) tree_5rrlrlr = true := by decide +kernel
def tree_5rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v927,v5] tree_5rrlrll tree_5rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by
  change (_ && everyKey _ tree_5rrlrll && everyKey _ tree_5rrlrlr) = true
  rw [ok_tree_5rrlrll, ok_tree_5rrlrlr]
  decide +kernel
def tree_5rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v928] (.node [v0,v1,v2,v3,v4,v929] (.node [v0,v1,v2,v3,v4,v930] (.node [v0,v1,v2,v3,v4,v931] (.node [v0,v1,v2,v3,v4,v932] .nil .nil) (.node [v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v933] (.node [v0,v1,v2,v3,v4,v409] .nil .nil) (.node [v0,v1,v2,v3,v4,v934] .nil .nil))) (.node [v0,v1,v2,v3,v4,v935] (.node [v0,v1,v2,v3,v4,v936] (.node [v0,v1,v2,v3,v4,v937] .nil .nil) (.node [v0,v1,v2,v3,v4,v938] .nil .nil)) (.node [v0,v1,v2,v3,v4,v939] (.node [v0,v1,v2,v3,v4,v940] .nil .nil) (.node [v0,v1,v2,v3,v4,v941] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v942] (.node [v0,v1,v2,v3,v4,v410] (.node [v0,v1,v2,v3,v4,v595] (.node [v0,v1,v2,v3,v4,v943] .nil .nil) (.node [v0,v1,v2,v3,v4,v944] .nil .nil)) (.node [v0,v1,v2,v3,v4,v945] (.node [v0,v1,v2,v3,v4,v946] .nil .nil) (.node [v0,v1,v2,v3,v4,v947] .nil .nil))) (.node [v0,v1,v2,v3,v4,v948] (.node [v0,v1,v2,v3,v4,v949] (.node [v0,v1,v2,v3,v4,v950] .nil .nil) (.node [v0,v1,v2,v3,v4,v594] .nil .nil)) (.node [v0,v1,v2,v3,v4,v68] (.node [v0,v1,v2,v3,v4,v596] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrl : everyKey (rowOK 4 tree_4) tree_5rrlrrl = true := by decide +kernel
def tree_5rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v88] (.node [v0,v1,v2,v3,v4,v951] (.node [v0,v1,v2,v3,v4,v597] (.node [v0,v1,v2,v3,v4,v952] (.node [v0,v1,v2,v3,v4,v953] .nil .nil) (.node [v0,v1,v2,v3,v4,v91] .nil .nil)) (.node [v0,v1,v2,v3,v4,v183] (.node [v0,v1,v2,v3,v4,v954] .nil .nil) (.node [v0,v1,v2,v3,v4,v955] .nil .nil))) (.node [v0,v1,v2,v3,v4,v956] (.node [v0,v1,v2,v3,v4,v102] (.node [v0,v1,v2,v3,v4,v957] .nil .nil) (.node [v0,v1,v2,v3,v4,v958] .nil .nil)) (.node [v0,v1,v2,v3,v4,v599] (.node [v0,v1,v2,v3,v4,v959] .nil .nil) (.node [v0,v1,v2,v3,v4,v191] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v598] (.node [v0,v1,v2,v3,v4,v960] (.node [v0,v1,v2,v3,v4,v961] (.node [v0,v1,v2,v3,v4,v962] .nil .nil) (.node [v0,v1,v2,v3,v4,v543] .nil .nil)) (.node [v0,v1,v2,v3,v4,v963] (.node [v0,v1,v2,v3,v4,v964] .nil .nil) (.node [v0,v1,v2,v3,v4,v965] .nil .nil))) (.node [v0,v1,v2,v3,v4,v966] (.node [v0,v1,v2,v3,v4,v55] (.node [v0,v1,v2,v3,v4,v569] .nil .nil) (.node [v0,v1,v2,v3,v4,v58] .nil .nil)) (.node [v0,v1,v2,v3,v4,v639] (.node [v0,v1,v2,v3,v4,v633] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrr : everyKey (rowOK 4 tree_4) tree_5rrlrrr = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v967] tree_5rrlrrl tree_5rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by
  change (_ && everyKey _ tree_5rrlrrl && everyKey _ tree_5rrlrrr) = true
  rw [ok_tree_5rrlrrl, ok_tree_5rrlrrr]
  decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v968] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v969,v5] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v970] (.node [v0,v1,v2,v3,v4,v67] (.node [v0,v1,v2,v3,v4,v152] (.node [v0,v1,v2,v3,v4,v971] (.node [v0,v1,v2,v3,v4,v972] .nil .nil) (.node [v0,v1,v2,v3,v4,v973] .nil .nil)) (.node [v0,v1,v2,v3,v4,v974] (.node [v0,v1,v2,v3,v4,v975] .nil .nil) (.node [v0,v1,v2,v3,v4,v976] .nil .nil))) (.node [v0,v1,v2,v3,v4,v825] (.node [v0,v1,v2,v3,v4,v977] (.node [v0,v1,v2,v3,v4,v978] .nil .nil) (.node [v0,v1,v2,v3,v4,v979] .nil .nil)) (.node [v0,v1,v2,v3,v4,v52] (.node [v0,v1,v2,v3,v4,v158] .nil .nil) (.node [v0,v1,v2,v3,v4,v980] .nil .nil)))) (.node [v0,v1,v2,v3,v981,v5] (.node [v0,v1,v2,v3,v4,v881] (.node [v0,v1,v2,v3,v4,v848] (.node [v0,v1,v2,v3,v4,v982] .nil .nil) (.node [v0,v1,v2,v3,v4,v401] .nil .nil)) (.node [v0,v1,v2,v3,v983,v5] (.node [v0,v1,v2,v3,v412,v5] .nil .nil) (.node [v0,v1,v2,v3,v984,v5] .nil .nil))) (.node [v0,v1,v2,v3,v985,v5] (.node [v0,v1,v2,v3,v986,v5] (.node [v0,v1,v2,v3,v987,v5] .nil .nil) (.node [v0,v1,v2,v3,v988,v5] .nil .nil)) (.node [v0,v1,v2,v3,v415,v5] (.node [v0,v1,v2,v3,v989,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlll : everyKey (rowOK 4 tree_4) tree_5rrrlll = true := by decide +kernel
def tree_5rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v48,v5] (.node [v0,v1,v2,v3,v416,v5] (.node [v0,v1,v2,v3,v414,v5] (.node [v0,v1,v2,v3,v277,v5] (.node [v0,v1,v2,v3,v990,v5] .nil .nil) (.node [v0,v1,v2,v3,v991,v5] .nil .nil)) (.node [v0,v1,v2,v3,v992,v5] (.node [v0,v1,v2,v3,v993,v5] .nil .nil) (.node [v0,v1,v2,v3,v994,v5] .nil .nil))) (.node [v0,v1,v2,v3,v174,v5] (.node [v0,v1,v2,v3,v413,v5] (.node [v0,v1,v2,v3,v995,v5] .nil .nil) (.node [v0,v1,v2,v3,v417,v5] .nil .nil)) (.node [v0,v1,v2,v3,v996,v160] (.node [v0,v1,v2,v3,v997,v5] .nil .nil) (.node [v0,v1,v2,v3,v736,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v194,v5] (.node [v0,v1,v2,v3,v735,v5] (.node [v0,v1,v2,v3,v998,v5] (.node [v0,v1,v2,v3,v450,v5] .nil .nil) (.node [v0,v1,v2,v3,v602,v5] .nil .nil)) (.node [v0,v1,v2,v3,v98,v5] (.node [v0,v1,v2,v3,v999,v5] .nil .nil) (.node [v0,v1,v2,v3,v737,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1000,v5] (.node [v0,v1,v2,v3,v1001,v5] (.node [v0,v1,v2,v3,v1002,v5] .nil .nil) (.node [v0,v1,v2,v3,v1003,v5] .nil .nil)) (.node [v0,v1,v2,v3,v97,v5] (.node [v0,v1,v2,v3,v1004,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllr : everyKey (rowOK 4 tree_4) tree_5rrrllr = true := by decide +kernel
def tree_5rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v282,v5] tree_5rrrlll tree_5rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by
  change (_ && everyKey _ tree_5rrrlll && everyKey _ tree_5rrrllr) = true
  rw [ok_tree_5rrrlll, ok_tree_5rrrllr]
  decide +kernel
def tree_5rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v579,v5] (.node [v0,v1,v2,v3,v1005,v5] (.node [v0,v1,v2,v3,v181,v183] (.node [v0,v1,v2,v3,v1006,v5] (.node [v0,v1,v2,v3,v601,v5] .nil .nil) (.node [v0,v1,v2,v3,v181,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1007,v5] (.node [v0,v1,v2,v3,v1008,v5] .nil .nil) (.node [v0,v1,v2,v3,v1009,v5] .nil .nil))) (.node [v0,v1,v2,v3,v143,v5] (.node [v0,v1,v2,v3,v1010,v5] (.node [v0,v1,v2,v3,v1011,v160] .nil .nil) (.node [v0,v1,v2,v3,v146,v5] .nil .nil)) (.node [v0,v1,v2,v3,v143,v463] (.node [v0,v1,v2,v3,v143,v398] .nil .nil) (.node [v0,v1,v2,v3,v148,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v758,v5] (.node [v0,v1,v2,v3,v15,v5] (.node [v0,v1,v2,v3,v78,v15] (.node [v0,v1,v2,v3,v147,v5] .nil .nil) (.node [v0,v1,v2,v3,v78,v160] .nil .nil)) (.node [v0,v1,v2,v3,v15,v72] (.node [v0,v1,v2,v3,v15,v398] .nil .nil) (.node [v0,v1,v2,v3,v15,v463] .nil .nil))) (.node [v0,v1,v2,v3,v125,v152] (.node [v0,v1,v2,v3,v1012,v5] (.node [v0,v1,v2,v3,v149,v5] .nil .nil) (.node [v0,v1,v2,v3,v1013,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1014,v5] (.node [v0,v1,v2,v3,v125,v67] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrl : everyKey (rowOK 4 tree_4) tree_5rrrlrl = true := by decide +kernel
def tree_5rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v1015,v4,v5] (.node [v0,v1,v2,v3,v267,v152] (.node [v0,v1,v2,v3,v65,v463] (.node [v0,v1,v2,v3,v65,v5] (.node [v0,v1,v2,v3,v1016,v160] .nil .nil) (.node [v0,v1,v2,v3,v65,v398] .nil .nil)) (.node [v0,v1,v2,v3,v284,v5] (.node [v0,v1,v2,v3,v1017,v5] .nil .nil) (.node [v0,v1,v2,v3,v1018,v5] .nil .nil))) (.node [v0,v1,v2,v1019,v4,v5] (.node [v0,v1,v2,v3,v822,v5] (.node [v0,v1,v2,v3,v267,v67] .nil .nil) (.node [v0,v1,v2,v3,v5,v832] .nil .nil)) (.node [v0,v1,v2,v1020,v4,v5] (.node [v0,v1,v2,v1021,v4,v5] .nil .nil) (.node [v0,v1,v2,v1022,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1023,v4,v5] (.node [v0,v1,v2,v285,v4,v5] (.node [v0,v1,v2,v1024,v4,v5] (.node [v0,v1,v2,v1025,v4,v5] .nil .nil) (.node [v0,v1,v2,v1026,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1027,v4,v5] (.node [v0,v1,v2,v283,v4,v5] .nil .nil) (.node [v0,v1,v2,v1028,v4,v5] .nil .nil))) (.node [v0,v1,v2,v135,v4,v5] (.node [v0,v1,v2,v1029,v4,v5] (.node [v0,v1,v2,v1030,v4,v5] .nil .nil) (.node [v0,v1,v2,v738,v4,v5] .nil .nil)) (.node [v0,v1,v2,v874,v193,v5] (.node [v0,v1,v2,v866,v185,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrr : everyKey (rowOK 4 tree_4) tree_5rrrlrr = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1031,v160] tree_5rrrlrl tree_5rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by
  change (_ && everyKey _ tree_5rrrlrl && everyKey _ tree_5rrrlrr) = true
  rw [ok_tree_5rrrlrl, ok_tree_5rrrlrr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v97,v91] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrll : BinaryTree (List W) := (.node [v0,v1,v2,v57,v4,v5] (.node [v0,v1,v2,v170,v4,v152] (.node [v0,v1,v2,v1032,v4,v5] (.node [v0,v1,v2,v173,v142,v5] (.node [v0,v1,v2,v173,v174,v5] .nil .nil) (.node [v0,v1,v2,v1033,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1034,v4,v5] (.node [v0,v1,v2,v1035,v4,v5] .nil .nil) (.node [v0,v1,v2,v170,v4,v5] .nil .nil))) (.node [v0,v1,v2,v739,v4,v5] (.node [v0,v1,v2,v1036,v4,v5] (.node [v0,v1,v2,v203,v4,v463] .nil .nil) (.node [v0,v1,v2,v1037,v4,v5] .nil .nil)) (.node [v0,v1,v2,v172,v143,v5] (.node [v0,v1,v2,v172,v4,v5] .nil .nil) (.node [v0,v1,v2,v1038,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1039,v4,v5] (.node [v0,v1,v2,v1040,v4,v5] (.node [v0,v1,v2,v185,v4,v5] (.node [v0,v1,v2,v1041,v4,v5] .nil .nil) (.node [v0,v1,v2,v193,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1042,v4,v5] (.node [v0,v1,v2,v1043,v4,v5] .nil .nil) (.node [v0,v1,v2,v1044,v4,v5] .nil .nil))) (.node [v0,v1,v2,v880,v96,v5] (.node [v0,v1,v2,v1045,v4,v5] (.node [v0,v1,v2,v1046,v4,v5] .nil .nil) (.node [v0,v1,v2,v136,v4,v5] .nil .nil)) (.node [v0,v1,v2,v741,v4,v5] (.node [v0,v1,v2,v1047,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrll : everyKey (rowOK 4 tree_4) tree_5rrrrll = true := by decide +kernel
def tree_5rrrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v4,v58,v261] (.node [v0,v1,v2,v4,v5,v55] (.node [v0,v1,v2,v4,v15,v72] (.node [v0,v1,v2,v1048,v4,v5] (.node [v0,v1,v2,v96,v4,v5] .nil .nil) (.node [v0,v1,v2,v1049,v4,v5] .nil .nil)) (.node [v0,v1,v2,v4,v80,v72] (.node [v0,v1,v2,v4,v151,v5] .nil .nil) (.node [v0,v1,v2,v4,v80,v463] .nil .nil))) (.node [v0,v1,v2,v4,v5,v1050] (.node [v0,v1,v2,v4,v5,v150] (.node [v0,v1,v2,v4,v5,v72] .nil .nil) (.node [v0,v1,v2,v4,v5,v1051] .nil .nil)) (.node [v0,v1,v2,v4,v55] (.node [v0,v1,v2,v4,v68,v261] .nil .nil) (.node [v0,v1,v2,v4,v58,v59] .nil .nil)))) (.node [v0,v1,v1052,v3,v4,v5] (.node [v0,v1,v2,v15,v5,v72] (.node [v0,v1,v2,v4,v114,v72] (.node [v0,v1,v2,v4,v110,v72] .nil .nil) (.node [v0,v1,v2,v4,v72,v160] .nil .nil)) (.node [v0,v1,v1053,v3,v4,v5] (.node [v0,v1,v2,v15,v72] .nil .nil) (.node [v0,v1,v1054,v3,v4,v5] .nil .nil))) (.node [v0,v1,v418,v3,v4,v5] (.node [v0,v1,v419,v3,v4,v5] (.node [v0,v1,v1055,v3,v4,v5] .nil .nil) (.node [v0,v1,v1056,v3,v4,v5] .nil .nil)) (.node [v0,v1,v92,v3,v267,v5] (.node [v0,v1,v92,v82,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrlr : everyKey (rowOK 4 tree_4) tree_5rrrrlr = true := by decide +kernel
def tree_5rrrrl : BinaryTree (List W) := .node [v0,v1,v2,v7,v4,v5] tree_5rrrrll tree_5rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by
  change (_ && everyKey _ tree_5rrrrll && everyKey _ tree_5rrrrlr) = true
  rw [ok_tree_5rrrrll, ok_tree_5rrrrlr]
  decide +kernel
def tree_5rrrrrl : BinaryTree (List W) := (.node [v0,v2,v154,v3,v4,v5] (.node [v0,v1,v157,v3,v4,v5] (.node [v0,v1,v82,v3,v4,v102] (.node [v0,v1,v1057,v3,v4,v5] (.node [v0,v1,v1058,v3,v4,v5] .nil .nil) (.node [v0,v1,v82,v3,v4,v5] .nil .nil)) (.node [v0,v1,v82,v3,v5,v160] (.node [v0,v1,v82,v3,v260,v5] .nil .nil) (.node [v0,v1,v163,v3,v4,v5] .nil .nil))) (.node [v0,v1059,v2,v3,v4,v5] (.node [v0,v1,v3,v4,v159,v5] (.node [v0,v1,v3,v600,v4,v5] .nil .nil) (.node [v0,v1060,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1061,v2,v3,v4,v5] (.node [v0,v1062,v2,v3,v4,v5] .nil .nil) (.node [v0,v2,v22,v3,v4,v5] .nil .nil)))) (.node [v238,v21,v1,v2,v4,v5] (.node [v1063,v1,v2,v3,v4,v5] (.node [v1064,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v4,v605,v5] .nil .nil) (.node [v1065,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1066,v1,v2,v3,v4,v5] (.node [v1067,v1,v2,v3,v4,v5] .nil .nil) (.node [v1068,v1,v2,v3,v4,v5] .nil .nil))) (.node [v11,v1,v2,v3,v260,v5] (.node [v228,v11,v1,v2,v3,v5] (.node [v238,v1,v2,v193,v4,v5] .nil .nil) (.node [v11,v1,v2,v3,v4,v5] .nil .nil)) (.node [v196,v40,v1,v2,v3,v4] (.node [v11,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrrl = true := by decide +kernel
def tree_5rrrrrr : BinaryTree (List W) := (.node [v1069,v1,v2,v3,v4,v5] (.node [v89,v103,v2,v4,v5,v261] (.node [v171,v1,v2,v54,v4,v5] (.node [v40,v1,v2,v3,v4,v114] (.node [v40,v1,v2,v3,v4,v5] .nil .nil) (.node [v248,v1,v9,v3,v4,v5] .nil .nil)) (.node [v171,v1070,v2,v3,v4,v5] (.node [v171,v1,v2,v57,v4,v5] .nil .nil) (.node [v171,v2,v22,v3,v4,v5] .nil .nil))) (.node [v89,v1,v2,v3,v4,v80] (.node [v89,v1,v84,v3,v4,v5] (.node [v89,v38,v1,v2,v3,v4] .nil .nil) (.node [v89,v1,v2,v3,v86,v5] .nil .nil)) (.node [v89,v1,v2,v193,v4,v5] (.node [v89,v1,v2,v3,v4,v5] .nil .nil) (.node [v1071,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1,v9,v3,v4,v5] (.node [v21,v1,v2,v254,v4,v5] (.node [v1072,v1,v2,v3,v4,v5] (.node [v1073,v1,v2,v3,v4,v5] .nil .nil) (.node [v21,v1,v2,v3,v4,v5] .nil .nil)) (.node [v38,v1,v2,v3,v4,v175] (.node [v21,v1,v2,v4,v5] .nil .nil) (.node [v1,v9,v2,v3,v4,v5] .nil .nil))) (.node [v1,v2,v3,v4,v5,v175] (.node [v1,v2,v22,v3,v4,v5] (.node [v1,v9,v3,v4,v5,v187] .nil .nil) (.node [v1,v2,v3,v4,v1074,v5] .nil .nil)) (.node [v2,v22,v3,v4,v5,v245] (.node [v2,v22,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrrr = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := .node [v40,v1,v2,v3,v4] tree_5rrrrrl tree_5rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by
  change (_ && everyKey _ tree_5rrrrrl && everyKey _ tree_5rrrrrr) = true
  rw [ok_tree_5rrrrrl, ok_tree_5rrrrrr]
  decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v0,v1,v1075,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v173,v170,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1076] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v411,v3,v4] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v36,v0,v1,v2,v95,v4] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v1077,v0,v1,v2,v3,v4,v5] (.node [v1078,v0,v1,v2,v3,v4,v5] (.node [v1079,v0,v1,v2,v3,v4,v5] (.node [v1080,v36,v0,v1,v2,v4,v5] (.node [v1080,v33,v0,v1,v2,v4,v5] (.node [v1080,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1080,v0,v1,v2,v3,v4,v5] (.node [v1080,v0,v38,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v1081,v0,v1,v2,v3,v4,v5] (.node [v201,v0,v1,v2,v3,v4,v5] (.node [v201,v33,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1082,v0,v1,v2,v3,v4,v5] (.node [v1083,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1084,v0,v1,v2,v3,v4,v5] (.node [v1085,v0,v1,v2,v3,v4,v5] (.node [v1086,v0,v1,v2,v3,v4,v5] (.node [v1087,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1088,v0,v1,v2,v3,v4,v5] (.node [v1089,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1090,v0,v1,v2,v3,v4,v5] (.node [v199,v0,v1,v2,v3,v4,v5] (.node [v199,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1091,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1092,v0,v1,v2,v3,v4,v5] (.node [v204,v0,v1,v2,v3,v4,v5] (.node [v1093,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v1,v2,v3,v4,v5] (.node [v202,v33,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v204,v10,v0,v1,v2,v3,v4] (.node [v1094,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v208,v10,v0,v1,v2,v3,v4] (.node [v197,v0,v1,v2,v3,v4,v5] (.node [v197,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1095,v0,v1,v2,v3,v4,v5] (.node [v208,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1096,v0,v1,v2,v3,v4,v5] (.node [v1097,v0,v1,v2,v3,v4,v5] (.node [v1098,v0,v1,v2,v3,v4,v5] (.node [v1099,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1100,v0,v1,v2,v3,v4,v5] (.node [v1101,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1102,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v2,v3,v4,v5] (.node [v207,v36,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v195,v10,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v220,v0,v1,v2,v3,v4,v5] (.node [v195,v196,v1,v2,v3,v4,v5] (.node [v195,v0,v38,v1,v2,v3,v4] (.node [v195,v36,v0,v1,v2,v4,v5] (.node [v195,v33,v0,v1,v2,v4,v5] (.node [v195,v315,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v195,v0,v196,v1,v2,v3,v4] (.node [v195,v394,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v195,v0,v1,v2,v3,v4,v114] (.node [v195,v0,v1,v2,v3,v4,v5] (.node [v195,v0,v1,v397,v2,v3,v4] .nil .nil) .nil) (.node [v195,v196,v1,v2,v3,v4] (.node [v195,v0,v1,v2,v3,v4,v160] .nil .nil) .nil))) (.node [v243,v10,v0,v1,v2,v3,v4] (.node [v1103,v0,v1,v2,v3,v4,v5] (.node [v1104,v0,v1,v2,v3,v4,v5] (.node [v1105,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v217,v0,v1,v2,v3,v4,v5] (.node [v217,v10,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v222,v0,v1,v2,v3,v4,v5] (.node [v222,v10,v0,v1,v2,v3,v4] (.node [v243,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v220,v10,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v10,v33,v0,v1,v2,v4,v5] (.node [v10,v232,v0,v1,v2,v3,v4] (.node [v10,v306,v0,v1,v2,v3,v4] (.node [v10,v296,v0,v1,v2,v3,v4] (.node [v10,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v227,v0,v1,v2,v3,v4] (.node [v10,v314,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v10,v315,v0,v1,v2,v3,v4] (.node [v10,v234,v0,v1,v2,v3,v4] (.node [v10,v230,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v33,v0,v1,v2,v4] (.node [v10,v33,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v10,v49,v0,v1,v2,v3,v4] (.node [v10,v313,v0,v1,v2,v3,v4] (.node [v10,v235,v0,v1,v2,v3,v4] (.node [v10,v241,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v275,v0,v1,v2,v3,v4] (.node [v10,v239,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v10,v297,v0,v1,v2,v3,v4] (.node [v10,v231,v0,v1,v2,v3,v4] (.node [v10,v242,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v247,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v195,v296,v0,v1,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v10,v0,v38,v1,v2,v3,v4] (.node [v10,v394,v0,v1,v2,v3,v4] (.node [v10,v251,v0,v1,v2,v3,v4] (.node [v10,v237,v0,v1,v2,v3,v4] (.node [v10,v233,v0,v1,v2,v3,v4] (.node [v10,v62,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v237,v0,v2,v3,v4,v5] (.node [v10,v237,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v10,v36,v0,v1,v2,v4] (.node [v10,v36,v0,v1,v2,v3,v4] (.node [v10,v240,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v259,v0,v1,v2,v3,v4] (.node [v10,v36,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v10,v0,v248,v1,v2,v3,v4] (.node [v10,v0,v238,v1,v2,v3,v4] (.node [v10,v0,v209,v1,v2,v3,v4] (.node [v10,v218,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v196,v1,v2,v3,v4] (.node [v10,v0,v228,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v10,v0,v103,v1,v2,v3,v4] (.node [v10,v0,v100,v1,v2,v3,v4] (.node [v10,v0,v171,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v257,v1,v2,v3,v4] .nil .nil)))) (.node [v10,v0,v1,v2,v205,v3,v4] (.node [v10,v0,v1,v397,v2,v3,v4] (.node [v10,v0,v1,v1,v2,v3,v4] (.node [v10,v0,v38,v2,v3,v4,v5] (.node [v10,v0,v38,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v1,v266,v2,v3,v4] (.node [v10,v0,v1,v271,v2,v3,v4] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v165,v3,v4] (.node [v10,v0,v1,v2,v244,v3,v4] (.node [v10,v0,v1,v198,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v459,v3,v4] (.node [v10,v0,v1,v2,v274,v3,v4] .nil .nil) .nil))) (.node [v10,v0,v1,v2,v3,v4] (.node [v10,v0,v1,v2,v3,v272,v4] (.node [v10,v0,v1,v2,v3,v254,v4] (.node [v10,v0,v1,v2,v3,v223,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v200,v4] (.node [v10,v0,v1,v2,v3,v371,v4] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v3,v4,v125] (.node [v10,v0,v1,v2,v3,v4,v260] (.node [v10,v0,v1,v2,v3,v4,v221] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v4,v267] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v296,v0,v1,v2,v3,v4,v463] (.node [v296,v33,v0,v1,v2,v4,v5] (.node [v10,v0,v1,v2,v3,v4,v160] (.node [v10,v0,v1,v2,v3,v4,v395] (.node [v10,v0,v1,v2,v3,v4,v114] (.node [v10,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v4,v463] (.node [v10,v0,v1,v2,v3,v4,v398] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v3,v4,v261] (.node [v10,v0,v1,v2,v3,v4,v245] (.node [v10,v0,v1,v2,v3,v4,v187] .nil .nil) .nil) (.node [v1106,v0,v1,v2,v3,v4,v5] (.node [v1107,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v296,v394,v0,v1,v2,v3,v4] (.node [v296,v297,v0,v1,v3,v4] (.node [v296,v297,v0,v1,v2,v3,v4] (.node [v296,v313,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v296,v36,v0,v1,v2,v4,v5] (.node [v296,v297,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v296,v0,v1,v2,v3,v4,v5] (.node [v296,v0,v1,v397,v3,v4,v5] (.node [v296,v0,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v296,v0,v1,v2,v3,v4,v398] .nil .nil)))) (.node [v306,v0,v38,v1,v2,v3,v4] (.node [v306,v313,v0,v1,v2,v3,v4] (.node [v24,v0,v1,v2,v3,v4,v5] (.node [v24,v0,v1,v2,v3,v4] (.node [v24,v0,v1,v2,v165,v3,v4] .nil .nil) .nil) (.node [v306,v33,v0,v1,v2,v4,v5] (.node [v1108,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v306,v240,v0,v1,v2,v4,v5] (.node [v306,v313,v0,v1,v2,v4,v5] (.node [v306,v313,v0,v1,v2,v4] .nil .nil) .nil) (.node [v306,v36,v0,v1,v2,v4,v5] .nil .nil))) (.node [v314,v227,v0,v1,v2,v3,v5] (.node [v306,v0,v1,v2,v3,v4,v463] (.node [v306,v0,v1,v2,v3,v4,v5] (.node [v306,v0,v1,v2,v459,v4,v5] .nil .nil) .nil) (.node [v1109,v0,v1,v2,v3,v4,v5] (.node [v306,v0,v1,v2,v4,v5,v261] .nil .nil) .nil)) (.node [v314,v315,v0,v1,v2,v3,v4] (.node [v314,v315,v0,v1,v2,v3] (.node [v314,v234,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v314,v315,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v10,v0,v1,v2,v3,v4,v142] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v10,v276,v0,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v28,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4] (.node [v314,v0,v1,v2,v274,v3,v5] (.node [v314,v36,v0,v1,v2,v4,v5] (.node [v314,v233,v0,v1,v2,v3,v5] (.node [v314,v231,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v314,v0,v38,v1,v2,v3,v4] (.node [v314,v259,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v314,v0,v1,v2,v3,v4,v160] (.node [v314,v0,v1,v2,v3,v4,v5] (.node [v314,v0,v1,v2,v3,v371,v5] .nil .nil) .nil) (.node [v314,v0,v1,v2,v3,v267,v5] (.node [v314,v0,v1,v2,v3,v125,v5] .nil .nil) .nil))) (.node [v1110,v0,v1,v2,v3,v4,v5] (.node [v1111,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4,v125] .nil .nil) .nil) (.node [v1112,v0,v1,v2,v3,v4,v5] (.node [v1113,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v8,v0,v1,v2,v3,v4,v187] (.node [v8,v0,v1,v2,v3,v4,v5] (.node [v8,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v1114,v0,v1,v2,v3,v4,v5] (.node [v333,v0,v1,v2,v3,v4,v5] (.node [v27,v0,v1,v2,v3,v4,v5] (.node [v27,v0,v1,v2,v3,v4] (.node [v28,v0,v1,v2,v3,v4,v245] .nil .nil) .nil) (.node [v333,v33,v0,v1,v2,v4,v5] (.node [v27,v0,v1,v2,v3,v4,v261] .nil .nil) .nil)) (.node [v1115,v0,v1,v2,v3,v4,v5] (.node [v1116,v0,v1,v2,v3,v4,v5] (.node [v1117,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1118,v0,v1,v2,v3,v4,v5] (.node [v1119,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1120,v0,v1,v2,v3,v4,v5] (.node [v1121,v0,v1,v2,v3,v4,v5] (.node [v1122,v0,v1,v2,v3,v4,v5] (.node [v1123,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1124,v0,v1,v2,v3,v4,v5] (.node [v1125,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v329,v0,v1,v2,v3,v4,v5] (.node [v329,v36,v0,v1,v2,v4,v5] (.node [v1126,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1127,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v232,v234,v0,v1,v2,v3,v5] (.node [v227,v228,v1,v2,v3,v4,v5] (.node [v227,v0,v257,v1,v2,v3,v5] (.node [v227,v36,v0,v1,v2,v4,v5] (.node [v227,v33,v0,v1,v2,v4,v5] (.node [v227,v230,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v227,v0,v228,v1,v2,v3,v5] (.node [v227,v259,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v227,v0,v1,v2,v3,v4,v5] (.node [v227,v0,v1,v266,v2,v3,v5] (.node [v227,v0,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v227,v0,v1,v2,v3,v5,v160] (.node [v227,v0,v1,v2,v3,v260,v5] .nil .nil) .nil))) (.node [v1128,v0,v1,v2,v3,v4,v5] (.node [v1129,v0,v1,v2,v3,v4,v5] (.node [v337,v0,v1,v2,v3,v4,v5] (.node [v227,v228,v1,v2,v3,v5] .nil .nil) .nil) (.node [v1130,v0,v1,v2,v3,v4,v5] (.node [v1131,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v336,v0,v38,v1,v2,v3,v4] (.node [v1132,v0,v1,v2,v3,v4,v5] (.node [v1133,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v336,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v232,v0,v1,v2,v3,v125,v5] (.node [v232,v36,v0,v1,v2,v4,v5] (.node [v232,v233,v0,v1,v2,v3,v5] (.node [v232,v231,v0,v1,v2,v3,v5] (.node [v232,v33,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v232,v233,v0,v2,v3,v5] (.node [v232,v233,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v232,v0,v38,v1,v2,v3,v4] (.node [v232,v0,v257,v2,v3,v4,v5] (.node [v232,v259,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v232,v0,v1,v2,v3,v4,v5] (.node [v232,v0,v1,v2,v274,v3,v5] .nil .nil) .nil))) (.node [v230,v33,v0,v1,v2,v4,v5] (.node [v1134,v0,v1,v2,v3,v4,v5] (.node [v339,v0,v1,v2,v3,v4,v5] (.node [v232,v0,v1,v2,v3,v267,v5] .nil .nil) .nil) (.node [v230,v234,v0,v1,v2,v3,v5] (.node [v1135,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v230,v231,v0,v1,v3,v4,v5] (.node [v230,v231,v0,v1,v2,v3,v5] (.node [v230,v275,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v230,v231,v0,v1,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v227,v232,v0,v1,v2,v3,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v234,v0,v1,v2,v3,v260,v5] (.node [v234,v33,v0,v1,v2,v4,v5] (.node [v230,v0,v1,v2,v274,v3,v5] (.node [v230,v0,v100,v1,v3,v4,v5] (.node [v230,v259,v0,v1,v2,v3,v5] (.node [v230,v36,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v230,v0,v1,v266,v3,v4,v5] (.node [v230,v0,v38,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v230,v0,v1,v2,v3,v267,v5] (.node [v230,v0,v1,v2,v3,v125,v5] (.node [v230,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1136,v0,v1,v2,v3,v4,v5] (.node [v1137,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v234,v0,v257,v1,v2,v3,v5] (.node [v234,v235,v0,v1,v2,v5] (.node [v234,v235,v0,v1,v2,v4,v5] (.node [v234,v235,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v234,v0,v228,v1,v2,v3,v5] (.node [v234,v36,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v234,v0,v1,v2,v274,v4,v5] (.node [v234,v0,v1,v266,v2,v3,v5] (.node [v234,v0,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v234,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v315,v394,v0,v1,v2,v3,v4] (.node [v31,v0,v1,v2,v3,v4,v5] (.node [v1138,v0,v1,v2,v3,v4,v5] (.node [v234,v0,v1,v2,v3,v5,v160] (.node [v234,v0,v1,v2,v3,v142,v5] .nil .nil) .nil) (.node [v31,v0,v1,v2,v3,v272,v5] (.node [v1139,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v315,v313,v0,v1,v2,v3,v4] (.node [v315,v33,v0,v1,v2,v4,v5] (.node [v31,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v315,v36,v0,v1,v2,v4,v5] (.node [v315,v297,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v315,v0,v1,v2,v3,v5,v160] (.node [v315,v0,v1,v2,v3,v4,v5] (.node [v315,v0,v1,v2,v3,v371,v4] (.node [v315,v0,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v315,v0,v1,v2,v3,v4,v463] (.node [v315,v0,v1,v2,v3,v4,v398] .nil .nil) .nil)) (.node [v1140,v0,v1,v2,v3,v4,v5] (.node [v1141,v0,v1,v2,v3,v4,v5] (.node [v1142,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1143,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v390,v0,v1,v2,v3,v4,v5] (.node [v369,v33,v0,v1,v2,v4,v5] (.node [v32,v0,v1,v2,v3,v5,v245] (.node [v30,v0,v1,v2,v3,v5,v187] (.node [v30,v0,v1,v2,v3,v5] (.node [v30,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v32,v0,v1,v2,v3,v5] (.node [v32,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v25,v0,v1,v2,v3,v5,v261] (.node [v25,v0,v1,v2,v3,v5] (.node [v25,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1144,v0,v1,v2,v3,v4,v5] (.node [v1145,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v374,v0,v1,v2,v3,v4,v5] (.node [v1146,v0,v1,v2,v3,v4,v5] (.node [v1147,v0,v1,v2,v3,v4,v5] (.node [v369,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1148,v0,v1,v2,v3,v4,v5] (.node [v1149,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1150,v0,v1,v2,v3,v4,v5] (.node [v378,v0,v1,v2,v3,v4,v5] (.node [v378,v33,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v390,v33,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v33,v49,v0,v1,v2,v4,v5] (.node [v33,v241,v0,v1,v2,v4,v5] (.node [v380,v33,v0,v1,v2,v4,v5] (.node [v382,v0,v1,v2,v3,v4,v5] (.node [v382,v33,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v33,v33,v0,v1,v2,v4,v5] (.node [v380,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v33,v239,v0,v1,v2,v4,v5] (.node [v33,v313,v0,v1,v2,v4,v5] (.node [v33,v235,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v33,v275,v0,v1,v2,v4,v5] .nil .nil))) (.node [v33,v62,v0,v1,v2,v4,v5] (.node [v33,v297,v0,v1,v2,v4,v5] (.node [v33,v231,v0,v1,v2,v4,v5] (.node [v33,v242,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v33,v276,v0,v1,v2,v4,v5] (.node [v33,v247,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v33,v251,v0,v1,v2,v4,v5] (.node [v33,v237,v0,v1,v2,v4,v5] (.node [v33,v233,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v33,v240,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v1151,v0,v1,v2,v3,v4,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v230,v233,v0,v1,v2,v3,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v314,v33,v0,v1,v2,v4,v5] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v33,v0,v1,v2,v379,v4,v5] (.node [v33,v0,v103,v1,v2,v4,v5] (.node [v33,v0,v238,v1,v2,v4,v5] (.node [v33,v259,v0,v1,v2,v4,v5] (.node [v33,v36,v1,v2,v4,v5] (.node [v33,v36,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v33,v0,v0,v1,v2,v4,v5] (.node [v33,v394,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v33,v0,v248,v1,v2,v4,v5] (.node [v33,v0,v196,v1,v2,v4,v5] (.node [v33,v0,v228,v1,v2,v4,v5] .nil .nil) .nil) (.node [v33,v0,v100,v1,v2,v4,v5] (.node [v33,v0,v171,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v33,v0,v1,v381,v2,v4,v5] (.node [v33,v0,v38,v1,v2,v3,v4] (.node [v33,v0,v257,v1,v2,v4,v5] (.node [v33,v0,v117,v1,v2,v4,v5] .nil .nil) .nil) (.node [v33,v0,v38,v1,v2,v4,v5] (.node [v33,v0,v38,v1,v2,v4] .nil .nil) .nil)) (.node [v33,v0,v1,v266,v2,v4,v5] (.node [v33,v0,v1,v370,v2,v4,v5] (.node [v33,v0,v1,v271,v2,v4,v5] .nil .nil) .nil) (.node [v33,v0,v1,v397,v2,v4,v5] .nil .nil)))) (.node [v33,v0,v1,v2,v371,v4,v5] (.node [v33,v0,v1,v2,v3,v174,v5] (.node [v33,v0,v1,v2,v459,v4,v5] (.node [v33,v0,v1,v2,v274,v4,v5] (.node [v33,v0,v1,v2,v165,v4,v5] .nil .nil) .nil) (.node [v33,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v3,v173,v5] .nil .nil) .nil)) (.node [v33,v0,v1,v2,v203,v4,v5] (.node [v33,v0,v1,v2,v173,v5] (.node [v33,v0,v1,v2,v173,v4,v5] .nil .nil) .nil) (.node [v33,v0,v1,v2,v272,v4,v5] (.node [v33,v0,v1,v2,v254,v4,v5] .nil .nil) .nil))) (.node [v33,v0,v1,v2,v4,v5] (.node [v33,v0,v1,v2,v4,v125,v5] (.node [v33,v0,v1,v2,v4,v260,v5] (.node [v33,v0,v1,v2,v4,v174,v5] .nil .nil) .nil) (.node [v33,v0,v1,v2,v4,v142,v5] (.node [v33,v0,v1,v2,v4,v267,v5] .nil .nil) .nil)) (.node [v33,v0,v1,v2,v4,v5,v395] (.node [v33,v0,v1,v2,v4,v5,v114] (.node [v33,v0,v1,v2,v4,v5,v383] .nil .nil) .nil) (.node [v33,v0,v1,v2,v4,v5,v398] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v1152,v0,v1,v2,v3,v4,v5] (.node [v1153,v0,v1,v2,v3,v4,v5] (.node [v33,v238,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v4,v5,v245] (.node [v33,v0,v1,v2,v4,v5,v187] (.node [v33,v0,v1,v2,v4,v5,v160] .nil .nil) .nil) (.node [v33,v0,v1,v2,v174,v5] (.node [v33,v0,v1,v2,v4,v5,v261] .nil .nil) .nil)) (.node [v440,v0,v1,v2,v3,v4,v5] (.node [v438,v0,v1,v2,v3,v4,v5] (.node [v33,v238,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1154,v0,v1,v2,v3,v4,v5] (.node [v1155,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v241,v0,v1,v271,v3,v4,v5] (.node [v241,v242,v0,v1,v4,v5] (.node [v241,v242,v0,v1,v3,v4,v5] (.node [v241,v242,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v241,v0,v38,v1,v2,v3,v4] (.node [v241,v36,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v1156,v0,v1,v2,v3,v4,v5] (.node [v241,v0,v1,v2,v272,v4,v5] (.node [v241,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1157,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v445,v0,v38,v1,v2,v3,v4] (.node [v235,v0,v1,v2,v4,v142,v5] (.node [v235,v0,v38,v1,v2,v3,v4] (.node [v235,v36,v0,v1,v2,v4,v5] (.node [v1158,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v235,v0,v1,v2,v3,v4,v5] (.node [v235,v0,v1,v2,v274,v3,v5] .nil .nil) .nil)) (.node [v42,v0,v1,v2,v4,v260,v5] (.node [v42,v0,v1,v2,v3,v4,v5] (.node [v1159,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1160,v0,v1,v2,v3,v4,v5] (.node [v42,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v313,v0,v1,v2,v46,v3,v5] (.node [v313,v0,v196,v1,v2,v3,v4] (.node [v313,v36,v0,v1,v2,v4,v5] (.node [v445,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v313,v0,v1,v397,v2,v3,v4] (.node [v313,v0,v38,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v313,v0,v1,v2,v3,v4,v114] (.node [v313,v0,v1,v2,v3,v4,v5] (.node [v313,v0,v1,v2,v459,v3,v4] .nil .nil) .nil) (.node [v313,v0,v1,v2,v3,v4,v160] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v33,v0,v1,v2,v4,v5,v463] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v1161,v0,v1,v2,v3,v4,v5] (.node [v239,v0,v1,v2,v3,v4,v5] (.node [v239,v240,v0,v1,v2,v4,v5] (.node [v39,v0,v1,v2,v4,v5] (.node [v39,v0,v1,v2,v3,v4,v5] (.node [v313,v0,v1,v2,v4,v5,v463] .nil .nil) .nil) (.node [v351,v0,v1,v2,v3,v4,v5] (.node [v39,v0,v1,v2,v4,v5,v114] .nil .nil) .nil)) (.node [v239,v36,v0,v1,v2,v4,v5] (.node [v239,v240,v0,v2,v4,v5] (.node [v239,v240,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v239,v0,v38,v1,v2,v3,v4] (.node [v239,v0,v103,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v44,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v3,v4,v5] (.node [v1162,v0,v1,v2,v3,v4,v5] (.node [v239,v0,v1,v2,v4,v5,v261] .nil .nil) .nil) (.node [v45,v0,v1,v2,v4,v5,v187] (.node [v45,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v1163,v0,v1,v2,v3,v4,v5] (.node [v44,v0,v1,v2,v4,v5,v245] (.node [v44,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1164,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v470,v0,v1,v2,v3,v4,v5] (.node [v1165,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v274,v3,v4] (.node [v1166,v0,v1,v2,v3,v4,v5] (.node [v460,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v468,v0,v1,v2,v3,v4,v5] (.node [v1167,v0,v1,v2,v3,v4,v5] (.node [v1168,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v470,v36,v0,v1,v2,v4,v5] (.node [v1169,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v275,v247,v0,v1,v3,v4,v5] (.node [v471,v0,v1,v2,v3,v4,v5] (.node [v471,v0,v38,v1,v2,v3,v4] (.node [v1170,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v275,v242,v0,v1,v3,v4,v5] (.node [v1171,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v275,v276,v0,v3,v4,v5] (.node [v275,v276,v0,v2,v3,v4,v5] (.node [v275,v276,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v275,v62,v0,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v49,v0,v1,v2,v3,v4,v5] (.node [v483,v0,v38,v1,v2,v3,v4] (.node [v275,v0,v1,v2,v3,v98,v5] (.node [v275,v0,v1,v271,v3,v4,v5] (.node [v275,v0,v38,v1,v2,v3,v4] (.node [v275,v0,v100,v2,v3,v4,v5] .nil .nil) .nil) (.node [v275,v0,v1,v2,v3,v4,v5] (.node [v275,v0,v1,v2,v92,v3,v5] .nil .nil) .nil)) (.node [v479,v0,v1,v2,v3,v4,v5] (.node [v275,v0,v1,v3,v4,v267,v5] (.node [v275,v0,v1,v165,v3,v4,v5] .nil .nil) .nil) (.node [v1172,v0,v1,v2,v3,v4,v5] (.node [v482,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v49,v36,v1,v2,v4,v5] (.node [v49,v251,v1,v2,v3,v4,v5] (.node [v49,v276,v0,v2,v3,v4,v5] (.node [v483,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v49,v36,v1,v2,v3,v4,v5] (.node [v49,v36,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v49,v0,v38,v1,v2,v3,v4] (.node [v49,v0,v100,v2,v3,v4,v5] (.node [v49,v0,v171,v2,v3,v4,v5] .nil .nil) .nil) (.node [v49,v0,v1,v2,v189,v3,v5] .nil .nil)))) (.node [v491,v0,v1,v2,v3,v4,v5] (.node [v487,v0,v1,v2,v3,v4,v5] (.node [v49,v238,v1,v2,v3,v4,v5] (.node [v49,v0,v2,v3,v4,v5,v245] (.node [v49,v0,v1,v2,v3,v194,v5] .nil .nil) .nil) (.node [v49,v2,v3,v4,v5,v245] (.node [v49,v1,v2,v3,v4,v5,v245] .nil .nil) .nil)) (.node [v488,v0,v1,v2,v3,v4,v5] (.node [v489,v0,v1,v2,v3,v4,v5] (.node [v1173,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v486,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v506,v0,v1,v2,v3,v4,v5] (.node [v1174,v0,v1,v2,v3,v4,v5] (.node [v1175,v0,v1,v2,v3,v4,v5] (.node [v1176,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v506,v36,v0,v1,v2,v4,v5] (.node [v1177,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v242,v0,v100,v1,v3,v4,v5] (.node [v242,v36,v0,v1,v2,v4,v5] (.node [v242,v240,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v242,v0,v38,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v275,v36,v0,v1,v2,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v313,v0,v1,v2,v3,v48,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v1178,v0,v1,v2,v3,v4,v5] (.node [v231,v0,v257,v1,v2,v3,v5] (.node [v446,v0,v1,v2,v3,v4,v5] (.node [v242,v0,v1,v2,v3,v4,v68] (.node [v242,v0,v1,v2,v3,v4,v5] (.node [v242,v0,v1,v2,v70,v3,v4] .nil .nil) .nil) (.node [v242,v0,v1,v3,v272,v4,v5] (.node [v242,v0,v1,v2,v4,v5,v261] .nil .nil) .nil)) (.node [v1179,v0,v1,v2,v3,v4,v5] (.node [v500,v0,v1,v2,v3,v4,v5] (.node [v1180,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v231,v0,v228,v1,v2,v3,v5] (.node [v231,v36,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v231,v0,v1,v3,v4,v267,v5] (.node [v231,v0,v1,v2,v3,v4,v5] (.node [v231,v0,v1,v266,v2,v3,v5] (.node [v231,v0,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v231,v0,v1,v2,v3,v5,v160] (.node [v231,v0,v1,v2,v3,v260,v5] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v3,v5] (.node [v56,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v1,v397,v2,v3,v5] .nil .nil) .nil) (.node [v1181,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v247,v36,v0,v1,v2,v4,v5] (.node [v297,v0,v1,v2,v3,v4,v114] (.node [v297,v0,v38,v1,v2,v3,v4] (.node [v297,v0,v196,v1,v2,v3,v4] (.node [v297,v36,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v297,v0,v1,v2,v3,v4,v5] (.node [v297,v0,v1,v397,v2,v3,v4] .nil .nil) .nil)) (.node [v1182,v0,v1,v2,v3,v4,v5] (.node [v297,v0,v1,v3,v4,v5,v398] (.node [v297,v0,v1,v2,v3,v4,v160] .nil .nil) .nil) (.node [v247,v62,v1,v2,v3,v4,v5] (.node [v1183,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v247,v248,v1,v2,v3,v4,v5] (.node [v247,v0,v38,v1,v2,v3,v4] (.node [v247,v0,v100,v1,v3,v4,v5] (.node [v247,v0,v248,v1,v3,v4,v5] .nil .nil) .nil) (.node [v247,v0,v1,v3,v4,v5,v187] (.node [v247,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v61,v0,v1,v2,v3,v4,v5] (.node [v345,v0,v1,v2,v3,v4,v5] (.node [v247,v248,v1,v3,v4,v5] .nil .nil) .nil) (.node [v61,v0,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v276,v0,v100,v1,v3,v4,v5] (.node [v66,v0,v1,v2,v3,v4,v5] (.node [v1184,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v1,v3,v4,v5,v245] (.node [v60,v0,v1,v3,v4,v5] (.node [v60,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v305,v0,v1,v2,v3,v4,v5] (.node [v1185,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v517,v0,v1,v2,v3,v4,v5] (.node [v511,v0,v1,v2,v3,v4,v5] (.node [v1186,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v66,v0,v1,v2,v3,v4] (.node [v66,v0,v1,v266,v2,v3,v4] .nil .nil) .nil))) (.node [v1187,v0,v1,v2,v3,v4,v5] (.node [v1188,v0,v1,v2,v3,v4,v5] (.node [v522,v0,v1,v2,v3,v4,v5] (.node [v515,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1189,v0,v1,v2,v3,v4,v5] (.node [v1190,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v276,v251,v0,v2,v3,v4,v5] (.node [v1191,v0,v1,v2,v3,v4,v5] (.node [v1192,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v276,v36,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v473,v0,v1,v2,v3,v4,v5] (.node [v276,v0,v1,v2,v3,v97,v5] (.node [v276,v0,v1,v94,v2,v3,v4] (.node [v276,v0,v1,v93,v2,v3,v5] (.node [v276,v0,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v276,v0,v1,v2,v3,v4,v91] (.node [v276,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v525,v0,v1,v2,v3,v4,v5] (.node [v525,v36,v0,v1,v2,v4,v5] (.node [v276,v0,v2,v165,v3,v4,v5] .nil .nil) .nil) (.node [v473,v0,v38,v1,v2,v3,v4] .nil .nil))) (.node [v62,v0,v100,v1,v3,v4,v5] (.node [v1193,v0,v1,v2,v3,v4,v5] (.node [v1194,v0,v1,v2,v3,v4,v5] (.node [v501,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v62,v0,v248,v1,v3,v4,v5] (.node [v62,v36,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v62,v0,v1,v179,v2,v3,v4] (.node [v62,v0,v1,v176,v2,v3,v5] (.node [v62,v0,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v62,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v61,v0,v1,v3,v4,v5,v261] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v233,v0,v1,v2,v3,v4,v5] (.node [v1195,v0,v1,v2,v3,v4,v5] (.node [v528,v0,v1,v2,v3,v4,v5] (.node [v62,v1,v2,v3,v4,v5,v187] (.node [v62,v0,v1,v3,v4,v5,v187] (.node [v62,v0,v1,v2,v3,v181,v5] .nil .nil) .nil) (.node [v1196,v0,v1,v2,v3,v4,v5] (.node [v62,v1,v3,v4,v5,v187] .nil .nil) .nil)) (.node [v499,v0,v1,v2,v3,v4,v5] (.node [v527,v0,v1,v2,v3,v4,v5] (.node [v505,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1197,v0,v1,v2,v3,v4,v5] (.node [v531,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v233,v0,v77,v1,v3,v4,v5] (.node [v1198,v0,v1,v2,v3,v4,v5] (.node [v1199,v0,v1,v2,v3,v4,v5] (.node [v1200,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v233,v0,v228,v1,v2,v3,v5] (.node [v233,v36,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v233,v0,v1,v76,v2,v3,v4] (.node [v233,v0,v38,v1,v2,v3,v4] (.node [v233,v0,v257,v1,v2,v3,v5] .nil .nil) .nil) (.node [v233,v0,v1,v266,v2,v3,v5] .nil .nil)))) (.node [v1201,v0,v1,v2,v3,v4,v5] (.node [v74,v0,v38,v1,v2,v3] (.node [v233,v0,v1,v2,v3,v5,v160] (.node [v233,v0,v1,v2,v3,v260,v5] (.node [v233,v0,v1,v2,v3,v4,v102] .nil .nil) .nil) (.node [v233,v0,v2,v3,v4,v125,v5] (.node [v233,v0,v1,v82,v3,v4,v5] .nil .nil) .nil)) (.node [v74,v0,v1,v2,v3,v4,v5] (.node [v74,v0,v38,v1,v2,v3,v5] (.node [v74,v0,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1202,v0,v1,v2,v3,v4,v5] (.node [v74,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v249,v0,v1,v2,v3,v4,v5] (.node [v237,v0,v1,v2,v3,v4,v5] (.node [v237,v0,v38,v1,v2,v3,v4] (.node [v237,v36,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v250,v0,v1,v2,v3,v4,v5] (.node [v237,v0,v2,v3,v4,v5,v395] .nil .nil) .nil)) (.node [v251,v36,v0,v1,v2,v4,v5] (.node [v536,v0,v1,v2,v3,v4,v5] (.node [v536,v36,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v251,v0,v171,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v544,v0,v1,v2,v3,v4,v5] (.node [v240,v0,v1,v2,v3,v4,v5] (.node [v251,v171,v1,v2,v3,v4,v5] (.node [v251,v0,v1,v2,v3,v4,v5] (.node [v251,v0,v177,v1,v2,v3,v4] (.node [v251,v0,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v251,v0,v2,v3,v4,v5,v245] (.node [v251,v0,v1,v2,v3,v4,v191] .nil .nil) .nil)) (.node [v240,v0,v103,v1,v2,v4,v5] (.node [v240,v36,v0,v1,v2,v4,v5] (.node [v251,v171,v2,v3,v4,v5] .nil .nil) .nil) (.node [v240,v0,v85,v1,v2,v3,v4] (.node [v240,v0,v38,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v539,v0,v1,v2,v3,v4,v5] (.node [v240,v0,v1,v2,v4,v5,v463] (.node [v240,v0,v1,v2,v272,v4,v5] (.node [v240,v0,v1,v2,v3,v4,v88] .nil .nil) .nil) (.node [v341,v0,v1,v2,v3,v4,v5] (.node [v240,v0,v2,v3,v4,v5,v261] .nil .nil) .nil)) (.node [v75,v0,v2,v3,v4,v5,v187] (.node [v75,v0,v2,v3,v4,v5] (.node [v75,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1203,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1204,v0,v1,v2,v3,v4,v5] (.node [v73,v0,v38,v1,v2,v3,v4] (.node [v252,v0,v1,v2,v3,v4,v5] (.node [v253,v0,v1,v2,v3,v4,v5] (.node [v1205,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v540,v0,v1,v2,v3,v4,v5] (.node [v540,v0,v38,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v73,v0,v1,v2,v3,v4,v5] (.node [v73,v0,v38,v1,v2,v4,v5] (.node [v73,v0,v38,v1,v2,v4] .nil .nil) .nil) (.node [v73,v0,v1,v2,v4,v5] .nil .nil))) (.node [v1206,v0,v1,v2,v3,v4,v5] (.node [v1207,v0,v1,v2,v3,v4,v5] (.node [v1208,v0,v1,v2,v3,v4,v5] (.node [v1209,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1210,v0,v1,v2,v3,v4,v5] (.node [v559,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v561,v0,v1,v2,v3,v4,v5] (.node [v561,v36,v0,v1,v2,v4,v5] (.node [v6,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v564,v36,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v251,v0,v100,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v62,v0,v1,v2,v3,v4,v183] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v242,v0,v1,v271,v2,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v33,v36,v0,v1,v2,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v36,v0,v38,v1,v2,v4] (.node [v36,v0,v171,v1,v2,v4,v5] (.node [v36,v394,v0,v1,v2,v4,v5] (.node [v90,v0,v1,v2,v4,v5] (.node [v90,v0,v1,v2,v3,v4,v5] (.node [v90,v0,v100,v1,v2,v4,v5] .nil .nil) .nil) (.node [v36,v259,v0,v1,v2,v4,v5] (.node [v36,v36,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v36,v0,v228,v1,v2,v4,v5] (.node [v36,v0,v238,v1,v2,v4,v5] (.node [v36,v0,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v36,v0,v248,v1,v2,v4,v5] (.node [v36,v0,v196,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v36,v0,v168,v1,v2,v4,v5] (.node [v36,v0,v330,v1,v2,v4,v5] (.node [v36,v0,v100,v1,v2,v4,v5] (.node [v36,v0,v497,v1,v2,v4,v5] .nil .nil) .nil) (.node [v36,v0,v168,v1,v2,v4] (.node [v36,v0,v168,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v36,v0,v257,v1,v2,v4,v5] (.node [v36,v0,v103,v1,v2,v4,v5] (.node [v36,v0,v484,v1,v2,v4,v5] .nil .nil) .nil) (.node [v36,v0,v38,v1,v2,v3,v4] .nil .nil)))) (.node [v36,v0,v1,v2,v272,v4,v5] (.node [v36,v0,v1,v2,v274,v4,v5] (.node [v36,v0,v1,v266,v2,v4,v5] (.node [v36,v0,v1,v271,v2,v4,v5] (.node [v36,v0,v38,v1,v2,v4,v5] .nil .nil) .nil) (.node [v36,v0,v1,v2,v165,v4,v5] (.node [v36,v0,v1,v397,v2,v4,v5] .nil .nil) .nil)) (.node [v36,v0,v1,v2,v3,v4,v58] (.node [v36,v0,v1,v2,v3,v4,v5] (.node [v36,v0,v1,v2,v459,v4,v5] .nil .nil) .nil) (.node [v36,v0,v1,v2,v155,v4,v5] (.node [v36,v0,v1,v2,v254,v4,v5] .nil .nil) .nil))) (.node [v36,v0,v1,v2,v4,v142,v5] (.node [v36,v0,v1,v2,v4,v260,v5] (.node [v36,v0,v1,v2,v4,v562,v5] (.node [v36,v0,v1,v2,v371,v4,v5] .nil .nil) .nil) (.node [v36,v0,v1,v2,v4,v267,v5] (.node [v36,v0,v1,v2,v4,v125,v5] .nil .nil) .nil)) (.node [v36,v0,v1,v2,v4,v5,v114] (.node [v36,v0,v1,v2,v4,v5,v58] (.node [v36,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v36,v0,v1,v2,v4,v5,v395] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v385,v0,v1,v2,v3,v4,v5] (.node [v386,v0,v1,v2,v3,v4,v5] (.node [v36,v0,v1,v2,v4,v5,v261] (.node [v36,v0,v1,v2,v4,v5,v187] (.node [v36,v0,v1,v2,v4,v5,v160] (.node [v36,v0,v1,v2,v4,v5,v463] .nil .nil) .nil) (.node [v36,v0,v1,v2,v4,v5,v245] (.node [v36,v0,v1,v2,v4,v5,v59] .nil .nil) .nil)) (.node [v36,v171,v1,v2,v4,v5] (.node [v36,v171,v1,v2,v3,v4,v5] (.node [v36,v0,v1,v2,v4,v58] .nil .nil) .nil) (.node [v36,v1,v2,v254,v4,v5] (.node [v36,v1,v2,v3,v254,v4,v5] .nil .nil) .nil))) (.node [v107,v0,v1,v2,v4,v5] (.node [v105,v0,v1,v2,v4,v5] (.node [v105,v0,v1,v2,v3,v4,v5] (.node [v105,v0,v171,v1,v2,v4,v5] .nil .nil) .nil) (.node [v107,v0,v1,v2,v3,v4,v5] (.node [v107,v0,v248,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v106,v0,v1,v2,v3,v4,v5] (.node [v106,v0,v196,v1,v2,v4,v5] (.node [v387,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v106,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v259,v0,v38,v1,v2,v3,v4] (.node [v1211,v0,v1,v2,v3,v4,v5] (.node [v108,v0,v1,v2,v4,v5] (.node [v108,v0,v1,v2,v3,v4,v5] (.node [v108,v0,v228,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1212,v0,v1,v2,v3,v4,v5] (.node [v362,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v648,v0,v1,v2,v3,v4,v5] (.node [v388,v0,v1,v2,v3,v4,v5] (.node [v389,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v259,v0,v257,v1,v2,v3,v5] (.node [v259,v0,v228,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v259,v1,v2,v3,v260,v5] (.node [v259,v0,v1,v2,v3,v260,v5] (.node [v259,v0,v1,v2,v3,v4,v5] (.node [v259,v0,v1,v266,v2,v3,v5] .nil .nil) .nil) (.node [v259,v1,v2,v3,v4,v260,v5] (.node [v259,v0,v1,v2,v3,v5,v160] .nil .nil) .nil)) (.node [v1213,v0,v1,v2,v3,v4,v5] (.node [v1214,v0,v1,v2,v3,v4,v5] (.node [v1215,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v111,v0,v196,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v36,v0,v1,v2,v4,v5,v398] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v218,v0,v1,v2,v3,v4,v5] (.node [v394,v0,v1,v2,v3,v4,v114] (.node [v664,v0,v1,v2,v3,v4,v5] (.node [v1216,v0,v1,v2,v3,v4,v5] (.node [v563,v0,v1,v2,v3,v4,v5] (.node [v111,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v1217,v0,v1,v2,v3,v4,v5] (.node [v573,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v394,v0,v38,v1,v2,v3,v4] (.node [v394,v0,v196,v1,v2,v3,v4] (.node [v393,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v394,v0,v1,v2,v3,v4,v5] (.node [v394,v0,v1,v397,v2,v3,v4] .nil .nil) .nil))) (.node [v574,v0,v1,v2,v3,v4,v5] (.node [v394,v1,v2,v3,v4,v114] (.node [v394,v1,v2,v3,v4,v5,v114] (.node [v394,v0,v1,v2,v3,v4,v160] .nil .nil) .nil) (.node [v1218,v0,v1,v2,v3,v4,v5] (.node [v1219,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1220,v0,v1,v2,v3,v4,v5] (.node [v576,v0,v1,v2,v3,v4,v5] (.node [v572,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v575,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v608,v1,v2,v3,v4,v5] (.node [v0,v0,v1,v2,v3,v4,v5] (.node [v83,v0,v1,v2,v3,v4,v5] (.node [v1221,v0,v1,v2,v3,v4,v5] (.node [v392,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v83,v1,v2,v3,v4,v5,v261] (.node [v83,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v607,v1,v2,v3,v4,v5] (.node [v0,v604,v1,v2,v3,v4,v5] (.node [v0,v535,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v508,v1,v2,v3,v4,v5] (.node [v0,v606,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v209,v1,v2,v3,v4,v5] (.node [v0,v603,v1,v2,v3,v4,v5] (.node [v0,v1222,v1,v2,v3,v4,v5] (.node [v0,v1223,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v212,v1,v2,v3,v4,v5] (.node [v0,v610,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v166,v1,v2,v3,v4] (.node [v0,v166,v228,v1,v2,v3,v4] (.node [v0,v609,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v166,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v228,v1,v2,v3,v4,v5] (.node [v0,v1224,v1,v2,v3,v4,v5] (.node [v0,v422,v1,v2,v3,v4,v5] (.node [v0,v1225,v1,v2,v3,v4,v5] (.node [v0,v334,v1,v2,v3,v4,v5] (.node [v0,v335,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1226,v1,v2,v3,v4,v5] (.node [v0,v421,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1227,v1,v2,v3,v4,v5] (.node [v0,v423,v1,v2,v3,v4,v5] (.node [v0,v420,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1228,v1,v2,v3,v4,v5] (.node [v0,v1229,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1230,v1,v2,v3,v4,v5] (.node [v0,v1231,v1,v2,v3,v4,v5] (.node [v0,v238,v1,v2,v3,v4,v5] (.node [v0,v238,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1232,v1,v2,v3,v4,v5] (.node [v0,v1233,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v228,v38,v1,v2,v3,v4] (.node [v0,v1234,v1,v2,v3,v4,v5] (.node [v0,v1235,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v228,v1,v2,v274,v3,v5] .nil .nil)))) (.node [v0,v196,v1,v2,v3,v4,v5] (.node [v0,v426,v1,v2,v3,v4,v5] (.node [v0,v228,v1,v2,v3,v267,v5] (.node [v0,v228,v1,v2,v3,v125,v5] (.node [v0,v228,v1,v2,v3,v4,v152] .nil .nil) .nil) (.node [v0,v359,v1,v2,v3,v4,v5] (.node [v0,v228,v1,v2,v170,v4,v5] .nil .nil) .nil)) (.node [v0,v552,v1,v2,v3,v4,v5] (.node [v0,v552,v38,v1,v2,v3,v4] (.node [v0,v1236,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v196,v38,v1,v2,v3,v4] .nil .nil))) (.node [v0,v1237,v1,v2,v3,v4,v5] (.node [v0,v196,v1,v2,v3,v143,v5] (.node [v0,v196,v1,v2,v3,v4,v463] (.node [v0,v196,v1,v2,v3,v4,v398] .nil .nil) .nil) (.node [v0,v427,v1,v2,v3,v4,v5] (.node [v0,v196,v1,v2,v172,v4,v5] .nil .nil) .nil)) (.node [v0,v248,v1,v2,v185,v4,v5] (.node [v0,v248,v1,v2,v3,v4,v5] (.node [v0,v248,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v171,v38,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v665,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v111,v0,v1,v2,v3,v4,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v100,v1,v165,v3,v4,v5] (.node [v0,v1238,v1,v2,v3,v4,v5] (.node [v0,v1239,v1,v2,v3,v4,v5] (.node [v0,v425,v1,v2,v3,v4,v5] (.node [v0,v647,v1,v2,v3,v4,v5] (.node [v0,v171,v1,v2,v193,v4,v5] .nil .nil) .nil) (.node [v0,v214,v1,v2,v3,v4,v5] (.node [v0,v89,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v613,v1,v2,v3,v4,v5] (.node [v0,v615,v1,v2,v3,v4,v5] (.node [v0,v614,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1240,v1,v2,v3,v4,v5] (.node [v0,v686,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v497,v1,v2,v3,v4,v5] (.node [v0,v689,v1,v2,v3,v4,v5] (.node [v0,v316,v1,v2,v3,v4,v5] (.node [v0,v1241,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v691,v1,v2,v3,v4,v5] (.node [v0,v691,v38,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v100,v1,v2,v3,v4,v5] (.node [v0,v100,v1,v271,v3,v4,v5] (.node [v0,v100,v38,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v100,v1,v2,v96,v4,v5] .nil .nil)))) (.node [v0,v330,v1,v2,v3,v4,v5] (.node [v0,v1242,v1,v2,v3,v4,v5] (.node [v0,v100,v165,v3,v4,v5] (.node [v0,v100,v2,v165,v3,v4,v5] (.node [v0,v100,v1,v3,v4,v267,v5] .nil .nil) .nil) (.node [v0,v1243,v1,v2,v3,v4,v5] (.node [v0,v496,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v697,v1,v2,v3,v4,v5] (.node [v0,v1244,v1,v2,v3,v4,v5] (.node [v0,v694,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v77,v1,v3,v4,v5] (.node [v0,v77,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v713,v38,v1,v2,v3,v4] (.node [v0,v484,v1,v2,v3,v4,v5] (.node [v0,v168,v1,v2,v3,v4,v5] (.node [v0,v168,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1245,v1,v2,v3,v4,v5] (.node [v0,v538,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v103,v1,v2,v3,v4,v5] (.node [v0,v103,v38,v1,v2,v3,v4] (.node [v0,v713,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v103,v1,v2,v4,v5,v261] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v722,v1,v2,v3,v4,v5] (.node [v0,v717,v38,v1,v2,v3,v4] (.node [v0,v1246,v1,v2,v3,v4,v5] (.node [v0,v714,v1,v2,v3,v4,v5] (.node [v0,v1247,v1,v2,v3,v4,v5] (.node [v0,v103,v2,v4,v5,v261] .nil .nil) .nil) (.node [v0,v1248,v1,v2,v3,v4,v5] (.node [v0,v1249,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1250,v1,v2,v3,v4,v5] (.node [v0,v117,v1,v2,v3,v4,v5] (.node [v0,v1251,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v116,v1,v2,v3,v4,v5] (.node [v0,v612,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v257,v1,v2,v3,v267,v5] (.node [v0,v257,v1,v2,v274,v3,v5] (.node [v0,v257,v38,v1,v2,v3,v4] (.node [v0,v717,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v257,v1,v2,v3,v125,v5] (.node [v0,v257,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1252,v1,v2,v3,v4,v5] (.node [v0,v257,v2,v3,v125,v5] (.node [v0,v257,v2,v3,v4,v125,v5] .nil .nil) .nil) (.node [v0,v1253,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v38,v1,v266,v2,v3,v4] (.node [v0,v1254,v1,v2,v3,v4,v5] (.node [v0,v720,v1,v2,v3,v4,v5] (.node [v0,v1255,v1,v2,v3,v4,v5] (.node [v0,v1256,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1257,v1,v2,v3,v4,v5] (.node [v0,v723,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v38,v1,v1,v2,v3,v4] (.node [v0,v38,v38,v1,v2,v3,v4] (.node [v0,v1258,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v38,v1,v271,v2,v3,v4] .nil .nil))) (.node [v0,v38,v1,v2,v3,v254,v4] (.node [v0,v38,v1,v2,v165,v3,v4] (.node [v0,v38,v1,v2,v188,v3,v4] (.node [v0,v38,v1,v397,v2,v3,v4] .nil .nil) .nil) (.node [v0,v38,v1,v2,v459,v3,v4] (.node [v0,v38,v1,v2,v274,v3,v4] .nil .nil) .nil)) (.node [v0,v38,v1,v2,v3,v4] (.node [v0,v38,v1,v2,v3,v371,v4] (.node [v0,v38,v1,v2,v3,v272,v4] .nil .nil) .nil) (.node [v0,v38,v1,v2,v3,v4,v260] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v103,v2,v3,v4,v5,v261] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v177,v1,v2,v3,v4] (.node [v0,v38,v1,v2,v3,v4,v187] (.node [v0,v38,v1,v2,v3,v4,v114] (.node [v0,v38,v1,v2,v3,v4,v142] (.node [v0,v38,v1,v2,v3,v4,v267] (.node [v0,v38,v1,v2,v3,v4,v125] .nil .nil) .nil) (.node [v0,v38,v1,v2,v3,v4,v110] (.node [v0,v38,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v38,v1,v2,v3,v4,v72] (.node [v0,v38,v1,v2,v3,v4,v398] (.node [v0,v38,v1,v2,v3,v4,v395] .nil .nil) .nil) (.node [v0,v38,v1,v2,v3,v4,v160] (.node [v0,v38,v1,v2,v3,v4,v463] .nil .nil) .nil))) (.node [v0,v38,v1,v2,v4,v72] (.node [v0,v38,v1,v2,v3,v15] (.node [v0,v38,v1,v2,v3,v4,v261] (.node [v0,v38,v1,v2,v3,v4,v245] .nil .nil) .nil) (.node [v0,v38,v1,v2,v4,v5,v72] (.node [v0,v38,v1,v2,v3,v15,v5] .nil .nil) .nil)) (.node [v0,v85,v1,v2,v3,v4] (.node [v0,v38,v2,v3,v4,v395] (.node [v0,v38,v2,v3,v4,v5,v395] .nil .nil) .nil) (.node [v0,v85,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v63,v2,v3,v4,v5,v187] (.node [v0,v256,v1,v2,v3,v4,v5] (.node [v0,v264,v1,v2,v3,v4,v5] (.node [v0,v262,v1,v2,v3,v4,v5] (.node [v0,v177,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v265,v1,v2,v3,v4,v5] (.node [v0,v263,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v270,v1,v2,v3,v4,v5] (.node [v0,v268,v1,v2,v3,v4,v5] (.node [v0,v269,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v63,v2,v3,v4,v5] (.node [v0,v63,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v1259,v2,v3,v4,v5] (.node [v0,v1,v381,v2,v3,v4,v5] (.node [v0,v1,v1260,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v744,v2,v3,v4,v5] (.node [v0,v1,v1261,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v743,v2,v3,v4,v5] (.node [v0,v1,v1262,v2,v3,v4,v5] (.node [v0,v1,v1070,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v289,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v1263,v2,v3,v4,v5] (.node [v0,v1,v176,v2,v3,v5] (.node [v0,v1,v692,v2,v3,v4,v5] (.node [v0,v1,v76,v2,v3,v4] (.node [v0,v1,v287,v2,v3,v4,v5] (.node [v0,v1,v290,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v745,v2,v3,v4,v5] (.node [v0,v1,v76,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1264,v2,v3,v4,v5] (.node [v0,v1,v343,v2,v3,v4,v5] (.node [v0,v1,v340,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v176,v2,v3,v4,v5] (.node [v0,v1,v1265,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v94,v2,v3,v4,v5] (.node [v0,v1,v93,v2,v3,v4,v5] (.node [v0,v1,v179,v2,v3,v4,v5] (.node [v0,v1,v179,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v94,v2,v3,v4] (.node [v0,v1,v93,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v476,v2,v3,v4,v5] (.node [v0,v1,v718,v2,v3,v4,v5] (.node [v0,v1,v742,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v475,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v1266,v2,v3,v4,v5] (.node [v0,v1,v1267,v2,v3,v4,v5] (.node [v0,v1,v271,v2,v272,v4,v5] (.node [v0,v1,v271,v2,v3,v4,v5] (.node [v0,v1,v1268,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v271,v272,v4,v5] (.node [v0,v1,v271,v3,v272,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1269,v2,v3,v4,v5] (.node [v0,v1,v1270,v2,v3,v4,v5] (.node [v0,v1,v1271,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1272,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v266,v2,v3,v4,v5] (.node [v0,v1,v1273,v2,v3,v4,v5] (.node [v0,v1,v370,v2,v3,v4,v5] (.node [v0,v1,v1274,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v266,v2,v274,v3,v5] (.node [v0,v1,v1275,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v266,v2,v3,v267,v5] (.node [v0,v1,v266,v2,v3,v125,v5] (.node [v0,v1,v266,v2,v3,v4,v67] .nil .nil) .nil) (.node [v0,v1,v266,v3,v4,v267,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v288,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v38,v1,v2,v3,v4,v15] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v171,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v1276,v2,v3,v4,v5] (.node [v0,v1,v397,v2,v3,v4,v463] (.node [v0,v1,v796,v2,v3,v4,v5] (.node [v0,v1,v358,v2,v3,v4,v5] (.node [v0,v1,v504,v2,v3,v4,v5] (.node [v0,v1,v1277,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v799,v2,v3,v4,v5] (.node [v0,v1,v1278,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1279,v2,v3,v4,v5] (.node [v0,v1,v1280,v2,v3,v4,v5] (.node [v0,v1,v1281,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v397,v2,v3,v4,v398] (.node [v0,v1,v397,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v1282,v2,v3,v4,v5] (.node [v0,v1,v397,v3,v4,v398] (.node [v0,v1,v397,v3,v4,v5,v398] (.node [v0,v1,v397,v2,v3,v65,v5] .nil .nil) .nil) (.node [v0,v1,v502,v2,v3,v4,v5] (.node [v0,v1,v1283,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1284,v2,v3,v4,v5] (.node [v0,v1,v803,v2,v3,v4,v5] (.node [v0,v1,v198,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1285,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1286,v3,v4,v5] (.node [v0,v1,v84,v3,v4,v5] (.node [v0,v1,v50,v3,v4,v5] (.node [v0,v1,v50,v2,v3,v4,v5] (.node [v0,v1,v805,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v84,v2,v3,v4,v5] (.node [v0,v1,v50,v3,v4,v5,v245] .nil .nil) .nil)) (.node [v0,v1,v2,v1287,v3,v4,v5] (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v84,v3,v4,v5,v261] .nil .nil) .nil) (.node [v0,v1,v2,v1288,v3,v4,v5] (.node [v0,v1,v2,v1289,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v317,v3,v4,v5] (.node [v0,v1,v2,v1290,v3,v4,v5] (.node [v0,v1,v2,v1291,v3,v4,v5] (.node [v0,v1,v2,v244,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v348,v3,v4,v5] (.node [v0,v1,v2,v322,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v347,v3,v4,v5] (.node [v0,v1,v2,v1292,v3,v4,v5] (.node [v0,v1,v2,v1293,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1294,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v95,v165,v3,v4] (.node [v0,v1,v2,v92,v3,v5] (.node [v0,v1,v2,v1295,v3,v4,v5] (.node [v0,v1,v2,v1296,v3,v4,v5] (.node [v0,v1,v2,v70,v3,v4,v5] (.node [v0,v1,v2,v70,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v801,v3,v4,v5] (.node [v0,v1,v2,v379,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v189,v3,v5] (.node [v0,v1,v2,v189,v3,v4,v5] (.node [v0,v1,v2,v1297,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v92,v3,v4,v5] (.node [v0,v1,v2,v1298,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v1299,v3,v4,v5] (.node [v0,v1,v2,v82,v3,v4,v5] (.node [v0,v1,v2,v1300,v3,v4,v5] (.node [v0,v1,v2,v1301,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v524,v3,v4,v5] (.node [v0,v1,v2,v1302,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1303,v3,v4,v5] (.node [v0,v1,v2,v1304,v3,v4,v5] (.node [v0,v1,v2,v1305,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1306,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v274,v3,v260,v5] (.node [v0,v1,v2,v690,v3,v4,v5] (.node [v0,v1,v2,v746,v3,v4,v5] (.node [v0,v1,v2,v95,v3,v4,v5] (.node [v0,v1,v2,v95,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v693,v3,v4,v5] (.node [v0,v1,v2,v188,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1307,v3,v4,v5] (.node [v0,v1,v2,v165,v3,v4,v5] (.node [v0,v1,v2,v695,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v274,v3,v4,v52] (.node [v0,v1,v2,v274,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v441,v3,v4,v5] (.node [v0,v1,v2,v274,v4,v142,v5] (.node [v0,v1,v2,v274,v3,v5,v160] (.node [v0,v1,v2,v274,v3,v142,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1308,v3,v4,v5] (.node [v0,v1,v2,v274,v142,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1309,v3,v4,v5] (.node [v0,v1,v2,v46,v3,v5] (.node [v0,v1,v2,v46,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1310,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v1311,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v71,v4,v5,v187] (.node [v0,v1,v2,v853,v3,v4,v5] (.node [v0,v1,v2,v459,v3,v4,v5] (.node [v0,v1,v2,v1312,v3,v4,v5] (.node [v0,v1,v2,v167,v4,v5] (.node [v0,v1,v2,v167,v4,v260,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1313,v3,v4,v5] (.node [v0,v1,v2,v1314,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v459,v4,v463] (.node [v0,v1,v2,v459,v4,v5,v463] (.node [v0,v1,v2,v459,v3,v4,v463] .nil .nil) .nil) (.node [v0,v1,v2,v1315,v3,v4,v5] (.node [v0,v1,v2,v1316,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v1317,v3,v4,v5] (.node [v0,v1,v2,v169,v4,v5] (.node [v0,v1,v2,v169,v3,v4,v5] (.node [v0,v1,v2,v205,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1318,v3,v4,v5] (.node [v0,v1,v2,v169,v4,v5,v114] .nil .nil) .nil)) (.node [v0,v1,v2,v71,v3,v4,v5] (.node [v0,v1,v2,v857,v3,v4,v5] (.node [v0,v1,v2,v1319,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v71,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v223,v4,v5] (.node [v0,v1,v2,v3,v1320,v4,v5] (.node [v0,v1,v2,v54,v4,v5,v245] (.node [v0,v1,v2,v54,v4,v5] (.node [v0,v1,v2,v54,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1321,v4,v5] (.node [v0,v1,v2,v3,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1322,v4,v5] (.node [v0,v1,v2,v3,v1323,v4,v5] (.node [v0,v1,v2,v3,v1324,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1325,v4,v5] (.node [v0,v1,v2,v3,v839,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1326,v4,v5] (.node [v0,v1,v2,v3,v1327,v4,v5] (.node [v0,v1,v2,v3,v352,v4,v5] (.node [v0,v1,v2,v3,v1328,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v346,v4,v5] (.node [v0,v1,v2,v3,v1329,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v498,v4,v5] (.node [v0,v1,v2,v3,v1330,v4,v5] (.node [v0,v1,v2,v3,v1331,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1332,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v837,v4,v5] (.node [v0,v1,v2,v3,v1333,v4,v5] (.node [v0,v1,v2,v3,v185,v4,v5] (.node [v0,v1,v2,v3,v170,v4,v5] (.node [v0,v1,v2,v3,v173,v5] (.node [v0,v1,v2,v3,v173,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v172,v4,v5] (.node [v0,v1,v2,v3,v203,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1334,v4,v5] (.node [v0,v1,v2,v3,v1335,v4,v5] (.node [v0,v1,v2,v3,v193,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1336,v4,v5] (.node [v0,v1,v2,v3,v616,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v254,v4,v5] (.node [v0,v1,v2,v3,v617,v4,v5] (.node [v0,v1,v2,v3,v1337,v4,v5] (.node [v0,v1,v2,v3,v618,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v611,v4,v5] (.node [v0,v1,v2,v3,v619,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v69,v5] (.node [v0,v1,v2,v3,v69,v4,v5] (.node [v0,v1,v2,v3,v69,v272,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v797,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v1338,v4,v5] (.node [v0,v1,v2,v3,v272,v4,v5] (.node [v0,v1,v2,v3,v1339,v4,v5] (.node [v0,v1,v2,v3,v1340,v4,v5] (.node [v0,v1,v2,v3,v1341,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v96,v4,v5] (.node [v0,v1,v2,v3,v155,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v371,v5,v160] (.node [v0,v1,v2,v3,v371,v4,v160] (.node [v0,v1,v2,v3,v371,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v371,v160] .nil .nil))) (.node [v0,v1,v2,v3,v887,v4,v5] (.node [v0,v1,v2,v3,v1342,v4,v5] (.node [v0,v1,v2,v3,v200,v4,v5] (.node [v0,v1,v2,v3,v1343,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1344,v4,v5] (.node [v0,v1,v2,v3,v883,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v64,v5] (.node [v0,v1,v2,v3,v64,v4,v5] (.node [v0,v1,v2,v3,v889,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v64,v5,v187] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1345,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v167,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1346,v5] (.node [v0,v1,v2,v3,v4,v1347,v5] (.node [v0,v1,v2,v3,v4,v4,v5] (.node [v0,v1,v2,v3,v86,v4,v5] (.node [v0,v1,v2,v3,v51,v5,v245] (.node [v0,v1,v2,v3,v51,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v86,v5,v261] (.node [v0,v1,v2,v3,v86,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1348,v5] (.node [v0,v1,v2,v3,v4,v1349,v5] (.node [v0,v1,v2,v3,v4,v221,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v174,v5] (.node [v0,v1,v2,v3,v4,v1350,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1351,v5] (.node [v0,v1,v2,v3,v4,v1352,v5] (.node [v0,v1,v2,v3,v4,v48,v5] (.node [v0,v1,v2,v3,v4,v996,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1353,v5] (.node [v0,v1,v2,v3,v4,v1354,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v194,v5] (.node [v0,v1,v2,v3,v4,v1355,v5] (.node [v0,v1,v2,v3,v4,v98,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1356,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1357,v5] (.node [v0,v1,v2,v3,v4,v1358,v5] (.node [v0,v1,v2,v3,v4,v1359,v5] (.node [v0,v1,v2,v3,v4,v1360,v5] (.node [v0,v1,v2,v3,v4,v97,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v562,v5] (.node [v0,v1,v2,v3,v4,v181,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v622,v5] (.node [v0,v1,v2,v3,v4,v1361,v5] (.node [v0,v1,v2,v3,v4,v1362,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v260,v5] (.node [v0,v1,v2,v3,v4,v660,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1363,v5] (.node [v0,v1,v2,v3,v4,v1364,v5] (.node [v0,v1,v2,v3,v4,v143,v5] (.node [v0,v1,v2,v3,v4,v1011,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1365,v5] (.node [v0,v1,v2,v3,v4,v1366,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v78,v5] (.node [v0,v1,v2,v3,v4,v78,v125] (.node [v0,v1,v2,v3,v4,v78] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v747,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v80] (.node [v0,v1,v2,v3,v4,v1367,v5] (.node [v0,v1,v2,v3,v4,v1016,v5] (.node [v0,v1,v2,v3,v4,v125,v5] (.node [v0,v1,v2,v3,v4,v721,v5] (.node [v0,v1,v2,v3,v4,v734,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1031,v5] (.node [v0,v1,v2,v3,v4,v1368,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v267,v5] (.node [v0,v1,v2,v3,v4,v162,v5] (.node [v0,v1,v2,v3,v4,v65,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1369,v5] (.node [v0,v1,v2,v3,v4,v1370,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v182,v5] (.node [v0,v1,v2,v3,v4,v1371,v5] (.node [v0,v1,v2,v3,v4,v142,v5] (.node [v0,v1,v2,v3,v4,v840,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v182] (.node [v0,v1,v2,v3,v4,v1372,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v192,v5] (.node [v0,v1,v2,v3,v4,v192] (.node [v0,v1,v2,v3,v4,v182,v187] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v192,v245] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1373] (.node [v0,v1,v2,v3,v4,v5,v1374] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v80,v261] (.node [v0,v1,v2,v3,v4,v80,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1375] (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v383] (.node [v0,v1,v2,v3,v4,v5,v1376] (.node [v0,v1,v2,v3,v4,v5,v1377] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1378] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1379] (.node [v0,v1,v2,v3,v4,v5,v1380] (.node [v0,v1,v2,v3,v4,v5,v1381] (.node [v0,v1,v2,v3,v4,v5,v1382] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v68] (.node [v0,v1,v2,v3,v4,v5,v1383] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v102] (.node [v0,v1,v2,v3,v4,v5,v183] (.node [v0,v1,v2,v3,v4,v5,v91] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v191] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v15,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v463] (.node [v0,v1,v2,v3,v4,v5,v1384] (.node [v0,v1,v2,v3,v4,v5,v1385] (.node [v0,v1,v2,v3,v4,v5,v621] (.node [v0,v1,v2,v3,v4,v5,v1386] (.node [v0,v1,v2,v3,v4,v5,v58] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v114] (.node [v0,v1,v2,v3,v4,v5,v110] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1387] (.node [v0,v1,v2,v3,v4,v5,v1388] (.node [v0,v1,v2,v3,v4,v5,v152] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1389] (.node [v0,v1,v2,v3,v4,v5,v1390] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v156] (.node [v0,v1,v2,v3,v4,v5,v395] (.node [v0,v1,v2,v3,v4,v5,v749] (.node [v0,v1,v2,v3,v4,v5,v740] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v67] (.node [v0,v1,v2,v3,v4,v5,v1391] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v52] (.node [v0,v1,v2,v3,v4,v5,v1392] (.node [v0,v1,v2,v3,v4,v5,v398] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v72] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1393] (.node [v0,v1,v2,v3,v4,v5,v485] (.node [v0,v1,v2,v3,v4,v5,v1394] (.node [v0,v1,v2,v3,v4,v5,v160] (.node [v0,v1,v2,v3,v4,v5,v1395] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1396] (.node [v0,v1,v2,v3,v4,v5,v1397] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v245] (.node [v0,v1,v2,v3,v4,v5,v59] (.node [v0,v1,v2,v3,v4,v5,v187] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1398] (.node [v0,v1,v2,v3,v4,v5,v261] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v1399] (.node [v0,v1,v2,v3,v4,v5,v1400] (.node [v0,v1,v2,v3,v4,v5,v1401] (.node [v0,v1,v2,v3,v4,v5,v1402] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1403] (.node [v0,v1,v2,v3,v4,v5,v1404] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1405] (.node [v0,v1,v2,v3,v4,v5,v1406] (.node [v0,v1,v2,v3,v4,v5,v1407] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1408] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v143,v5] (.node [v0,v1,v2,v3,v4,v398,v160] (.node [v0,v1,v2,v3,v4,v88] (.node [v0,v1,v2,v3,v4,v183] (.node [v0,v1,v2,v3,v4,v91] (.node [v0,v1,v2,v3,v4,v68] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v191] (.node [v0,v1,v2,v3,v4,v102] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v114,v463] (.node [v0,v1,v2,v3,v4,v114,v398] (.node [v0,v1,v2,v3,v4,v58] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v67] (.node [v0,v1,v2,v3,v4,v152] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v194,v5] (.node [v0,v1,v2,v3,v174,v5] (.node [v0,v1,v2,v3,v4,v463,v160] (.node [v0,v1,v2,v3,v4,v52] .nil .nil) .nil) (.node [v0,v1,v2,v3,v98,v5] (.node [v0,v1,v2,v3,v48,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v260,v125,v5] (.node [v0,v1,v2,v3,v181,v5] (.node [v0,v1,v2,v3,v97,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v260,v267,v5] .nil .nil)))) (.node [v0,v1,v2,v4,v5,v72] (.node [v0,v1,v2,v172,v4,v5] (.node [v0,v1,v2,v3,v65,v5] (.node [v0,v1,v2,v3,v125,v5,v160] (.node [v0,v1,v2,v3,v15,v5] .nil .nil) .nil) (.node [v0,v1,v2,v170,v4,v5] (.node [v0,v1,v2,v3,v267,v5,v160] .nil .nil) .nil)) (.node [v0,v1,v2,v96,v4,v5] (.node [v0,v1,v2,v193,v4,v5] (.node [v0,v1,v2,v185,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v272,v4,v5,v261] .nil .nil))) (.node [v196,v1,v2,v3,v4,v5,v114] (.node [v238,v171,v1,v2,v3,v4,v5] (.node [v0,v1,v82,v3,v4,v5] (.node [v0,v1,v2,v4,v5,v463,v261] .nil .nil) .nil) (.node [v228,v1,v2,v3,v4,v260,v5] (.node [v238,v1,v2,v3,v254,v4,v5] .nil .nil) .nil)) (.node [v89,v1,v2,v3,v4,v5] (.node [v171,v1,v2,v3,v4,v5,v245] (.node [v248,v1,v2,v3,v4,v5,v187] .nil .nil) .nil) (.node [v89,v1,v2,v3,v4,v5,v261] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1409] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v88] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v51,v4,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v266,v3,v267,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v564,v0,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v239,v0,v1,v2,v3,v4,v5] (.node [v230,v0,v1,v2,v3,v4,v5] (.node [v306,v0,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v3,v4] (.node [v195,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v296,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v227,v0,v1,v2,v3,v4,v5] (.node [v314,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v232,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v33,v0,v1,v2,v4,v5] (.node [v315,v0,v1,v2,v3,v4,v5] (.node [v234,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v33,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v235,v0,v1,v2,v3,v4,v5] (.node [v241,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v313,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v62,v0,v1,v2,v3,v4,v5] (.node [v231,v0,v1,v2,v3,v4,v5] (.node [v49,v0,v1,v2,v3,v4,v5] (.node [v275,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v242,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v247,v0,v1,v2,v3,v4,v5] (.node [v297,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v276,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v240,v0,v1,v2,v3,v4,v5] (.node [v237,v0,v1,v2,v3,v4,v5] (.node [v233,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v251,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v36,v0,v1,v2,v4,v5] (.node [v36,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v259,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v459,v3,v4,v5] (.node [v0,v257,v1,v2,v3,v4,v5] (.node [v0,v248,v1,v2,v3,v4,v5] (.node [v0,v228,v1,v2,v3,v4,v5] (.node [v0,v238,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v196,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v100,v1,v2,v3,v4,v5] (.node [v0,v171,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v103,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v266,v2,v3,v4,v5] (.node [v0,v38,v1,v2,v3,v4,v5] (.node [v0,v38,v1,v2,v3,v4] .nil .nil) (.node [v0,v1,v271,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v165,v3,v4,v5] (.node [v0,v1,v397,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v274,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v114] (.node [v0,v1,v2,v3,v4,v260,v5] (.node [v0,v1,v2,v3,v272,v4,v5] (.node [v0,v1,v2,v3,v254,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v371,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v267,v5] (.node [v0,v1,v2,v3,v4,v125,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v142,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v160] (.node [v0,v1,v2,v3,v4,v5,v398] (.node [v0,v1,v2,v3,v4,v5,v395] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v463] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v245] (.node [v0,v1,v2,v3,v4,v5,v187] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v261] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v394,v0,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [14, 10]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3939035336 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_83615

open PEqualNP.Outside.L_meta_83615 in
theorem PEqualNP.Outside.L_meta_83615 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939035336 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939035336 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3939035336 * 2 ^ 32 + 3938494592) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

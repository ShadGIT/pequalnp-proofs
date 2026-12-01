import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123167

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

def v0 : W := 0x387f8ffc7ff8fc01ac2ae12da2a
def v1 : W := 0xd78c733f93ff325c318cdc4b78c
def v2 : W := 0xe7f07c3fe38fc19bc170bb8e370
def v3 : W := 0xf8007fc3fc0fffe000d506d00d5
def v4 : W := 0xffff8003fff003f75a000ff6c00
def v5 : W := 0xfffffffc000003eef7ff7000000
def v6 : W := 0x387f8ffc7ff8fc00a42ae009208
def v7 : W := 0xc780703f800f000801001000000
def v8 : W := 0xffffffc3fffffff75ad50ff6cd5
def v9 : W := 0x387f8fc07ff0fff6f6ffeedb7dd
def v10 : W := 0xffffffc3fffffff652d50ed24d5
def v11 : W := 0x387f8fc07ff8fc0108000124800
def v12 : W := 0xfffffffffc0fffe6f6ff66d00d5
def v13 : W := 0x20700c3c6388c0018020a10c220
def v14 : W := 0xffffffc3fffffd9348500ba6850
def v15 : W := 0xfffffffffc0fffeef7ff76d00d5
def v16 : W := 0x100c033c13f830002008c009208
def v17 : W := 0xffffffc3fffffe5518840d66c84
def v18 : W := 0x7ff803ffc0ffc0ef72a76d00d5
def v19 : W := 0xc780703f83ff00180100980b708
def v20 : W := 0x3f000100000880b708
def v21 : W := 0x387f8fc07c00ffe6f6ff66d00d5
def v22 : W := 0x100c030013f03254308ccc4b78c
def v23 : W := 0x28738cc06c00cda2c6732290051
def v24 : W := 0x180f83c01f803e75368fcd5e3a5
def v25 : W := 0xfffffffffc0ffe4cb5ae7440084
def v26 : W := 0x180f83fc1c703e6c9ba5b478fa5
def v27 : W := 0x28738cfc6c00cdab6b59d3bdb59
def v28 : W := 0x28738cc06ff0cdb2c673aa9b759
def v29 : W := 0x307c0f007070f3c7f0fc67c54fc
def v30 : W := 0xe7f07c3fe38fc193c070ab8e270
def v31 : W := 0xd78c733f93ff3254308ccc4b68c
def v32 : W := 0x387f8ffc7ff8fc018820a12ca20
def v33 : W := 0xe7f07c03e38fc19340500b86050
def v34 : W := 0xc780703f838f00180100980a300
def v35 : W := 0x387f8ffc7c08fc00a42a6000000
def v36 : W := 0xffffffc3ffffffe75ad507f48d5
def v37 : W := 0xd78c733f93ff324c318cd44928c
def v38 : W := 0xe7f07c3fe00fc18ac1703280050
def v39 : W := 0xd78c733f900f324c318c5440084
def v40 : W := 0x387f8ffc7ff8fc012808c12da08
def v41 : W := 0xd78c730393ff325410840c42484
def v42 : W := 0xfffffffffffffffef7fffedb7dd
def v43 : W := 0xffff800393f003f652000c42400
def v44 : W := 0x387f8ffc7ff8fc01ac2a6124800
def v45 : W := 0xffffffc3fc0fffe652d506d00d5
def v46 : W := 0xffff8003fff003f652000ed2400
def v47 : W := 0xffffffc393ff33f652d50c42484
def v48 : W := 0xd78c733f93f0025c318c5c42400
def v49 : W := 0xc780703f93ff30180100980b308
def v50 : W := 0xc780703f83ff00180100980a700
def v51 : W := 0xffffffc3ffffffe652d506d00d5
def v52 : W := 0xfffffffffc7fffeef7ff76d14dd
def v53 : W := 0xffffffc3fff003f75ad50ff6c00
def v54 : W := 0xc780703f83ff00180100980b308
def v55 : W := 0xd78c733f93f7025c318c5c42584
def v56 : W := 0xfffffffffc0fffee73dd56d00d5
def v57 : W := 0xd78c703f93ff00180100980a300
def v58 : W := 0xd78c733f93ff325c318c5c42484
def v59 : W := 0xd78c733f93ff30180100980a300
def v60 : W := 0xdf8ff3ff9fff3e7c378fdc5b78d
def v61 : W := 0xeff3fcffec0fcdaac7733290051
def v62 : W := 0xeff3fcffec0fcd8ac5723280050
def v63 : W := 0xeff3fc3fec0fc1aac3703290050
def v64 : W := 0xeff3fcffec0fcdaac3713290051
def v65 : W := 0xfffffffffc0ffd8ac1703280050
def v66 : W := 0xfffffc3ffc0fc18ac1703280050
def v67 : W := 0xc780703f800703f6f6ffeedb6ff
def v68 : W := 0xc78070007ff8ffef5bd5912da2a
def v69 : W := 0xc7800fff8008fff6f62aeedb62a
def v70 : W := 0xc780700383f703ef5bd597fdaff
def v71 : W := 0xeff3fcc3ec07ce5d9da63d66da6
def v72 : W := 0xdf8ff3c39c773d9a6d5a5aa395a
def v73 : W := 0xffffffff93f003fef7ff7c42400
def v74 : W := 0x3838f00100000880a300
def v75 : W := 0x3f000110800892ef20
def v76 : W := 0x3f000010800812da2a
def v77 : W := 0xc7807003800703ee53d516d00d5
def v78 : W := 0x38000110000890e320
def v79 : W := 0x180f83c01c003e64368f4450085
def v80 : W := 0xf30000000800938c
def v81 : W := 0x8fc000000800922a
def v82 : W := 0x3f0001108000926c00
def v83 : W := 0x3f000110800892ff2a
def v84 : W := 0x3c00000008a52af00932a
def v85 : W := 0x3f000110800892fe2a
def v86 : W := 0x3f000110800892fb2a
def v87 : W := 0x3f000110800892ff08
def v88 : W := 0x7ff8fc010800812da2a
def v89 : W := 0xc7807000000003ee53d51000000
def v90 : W := 0x387f8fc0107033e6f6ff644148c
def v91 : W := 0x3ef8fcc110800892eb22
def v92 : W := 0x393ff301000008c4b78c
def v93 : W := 0x3ef8f001108008bbeb00
def v94 : W := 0x3e38fc01100008b8e370
def v95 : W := 0xc780703ffffffc190900992fb2a
def v96 : W := 0x3ef8fc01108008bbeb70
def v97 : W := 0x3ffffc01108008ffef70
def v98 : W := 0x180ffc3c1c7fc26c9b70b478f70
def v99 : W := 0x3ffff301108008ffff8c
def v100 : W := 0x2873f33c6c0f31ab6b8cd3bdb8c
def v101 : W := 0x3fff8fc1108008fffe2a
def v102 : W := 0x3ef8fcc1108008baeb72
def v103 : W := 0x3ffffc01108008baeb70
def v104 : W := 0x3fffffc1108008bafb7a
def v105 : W := 0xc780703f93ff301801009c4b78c
def v106 : W := 0x7ffc03fffc19adff7926cd5
def v107 : W := 0x3ffffffc19ad2a7ff6cd5
def v108 : W := 0x3c00000008a52af009308
def v109 : W := 0x3c000000088120b008320
def v110 : W := 0x180f83c01c703e641a850470c85
def v111 : W := 0x3c000000082108d009308
def v112 : W := 0x28738cc06c00cda34a5103b4851
def v113 : W := 0x3c00000000a42ae00922a
def v114 : W := 0xc7807003800703f652d50ed24d5
def v115 : W := 0x3c00000008a52af00922a
def v116 : W := 0x3c03f00019ad2a7926c00
def v117 : W := 0x3ffff00019ad2a7ff6c00
def v118 : W := 0x7ffc000f3008a5fff00938c
def v119 : W := 0x28738cc393ff31b2c673ac4b78c
def v120 : W := 0x7fc3fc0ffc0000d506d00d5
def v121 : W := 0x7ffffff00019adff7ff6c00
def v122 : W := 0x7fc0000ffc0000d500000d5
def v123 : W := 0x7ffc0008fc08a5fff00922a
def v124 : W := 0x7ffc000ffc08a5aef0093ae
def v125 : W := 0x7ffc000ffc08a57af00937a
def v126 : W := 0x7ffc03f00019adff7926c00
def v127 : W := 0x7ff800003f000175a000926c00
def v128 : W := 0x7ffffffffc19adff7ff6cd5
def v129 : W := 0x100c030010703244308c444148c
def v130 : W := 0x78c003c03f0001c3108d80b708
def v131 : W := 0xff807fffff8ffc180100980a300
def v132 : W := 0x380c0fc07c70ffe430dd46d14dd
def v133 : W := 0x7ff800003f0001652000802400
def v134 : W := 0x1ff003fc1f803e7bc1a5bd5e3a5
def v135 : W := 0x180f83c3e38fc275368fcb8e370
def v136 : W := 0x2f8c0cfc6ff0cdbc3159da9b759
def v137 : W := 0xf873ffc3fc0fffe34ad507f48d5
def v138 : W := 0xfffffffc107033eef7ff744148c
def v139 : W := 0xff8c7fc3fffffff410d50ed24d5
def v140 : W := 0x3fffffc1108008d6ffae
def v141 : W := 0x7ff803c0000000ef72a7000000
def v142 : W := 0xc78c703f83ff00180100980a300
def v143 : W := 0xc07ff03f83f703e1acffe7fdaff
def v144 : W := 0x7ffffc003fffc175ad50926cd5
def v145 : W := 0x7ff8003fff000175a000ff6c00
def v146 : W := 0xd7ff800393f0025652000c42400
def v147 : W := 0x7ff803c0070000ef72a7001408
def v148 : W := 0xd780733f93ff30180100980b308
def v149 : W := 0x7ff803c03f0001ef72af80b708
def v150 : W := 0x7ff803c03f0001dbd2af92ff2a
def v151 : W := 0x7ff803c03f0001bed2af92fb2a
def v152 : W := 0x7ff803c03f0001fff2a7926c00
def v153 : W := 0xfffffffc000fffeef7ff70000d5
def v154 : W := 0x7fffffc0000000ef7ff7000000
def v155 : W := 0xffff8003fffffff75a000ff6cd5
def v156 : W := 0xffff803c000003eef72a7000000
def v157 : W := 0x100c030010003244308c4440084
def v158 : W := 0xfffffffffc0003eef7ff76d0000
def v159 : W := 0x20700c006000c183c0702384070
def v160 : W := 0xfffffffffff003ffffff7ff6c00
def v161 : W := 0xfff3fffffc0fffeac7f736d00d5
def v162 : W := 0xffffffffec0fcfeef7ff7290051
def v163 : W := 0xf8007fc3fc0ffe4000840440084
def v164 : W := 0xfffffffc0000024cb5ae7000000
def v165 : W := 0xffff8003fff0025518000d66c00
def v166 : W := 0xffff800003f003f75a000926c00
def v167 : W := 0x180f83c01c703e643a8d4471c8d
def v168 : W := 0x180c03c01c703e64308d445148d
def v169 : W := 0x17ff833c1070324ef7ae744148c
def v170 : W := 0xeff3fcffef8fcc198d22b92eb22
def v171 : W := 0xfffffffffffffe5dbdaefd6ffae
def v172 : W := 0x180f83c010703264368f444148c
def v173 : W := 0x180f83001c7032643a8c4471c8c
def v174 : W := 0x180f83c01c703c002c0a402180a
def v175 : W := 0xc78070038007019a41501a82150
def v176 : W := 0x180f83c01c703e443c8e4461c8e
def v177 : W := 0x180f83c01c703e64368f445148d
def v178 : W := 0x28738c006c00c1a3ca7023b4870
def v179 : W := 0x180f83c01c703e643e8f4471c8f
def v180 : W := 0x180f83c01c703e643e8f447188f
def v181 : W := 0x180f83c01c703e643e8f4470c85
def v182 : W := 0xdf8ff3ff93ff327c378fdc4b78c
def v183 : W := 0x1fff80001ff002775a000d76c00
def v184 : W := 0xfffffc3c000003eed3703000000
def v185 : W := 0xd78c703f93ff025c11009c4a700
def v186 : W := 0xc78c703f83ff001c3108d80b708
def v187 : W := 0x1fff83fc0000026ef7af7000000
def v188 : W := 0xe7ff8003e3f001975a000ba6c00
def v189 : W := 0xffff83c3fff03ff75a850ff6c85
def v190 : W := 0xffffffffe00fc3eef7ff7280050
def v191 : W := 0xfffffffc1c003feef7ff7450085
def v192 : W := 0xdf8c73ff9fff3e7c318ddc5b78d
def v193 : W := 0xfffffc03ffffc3f75a500ff6c50
def v194 : W := 0xf8007fc3fc0ffd8000500280050
def v195 : W := 0xffff8003fff0019348000ba6800
def v196 : W := 0x28738cc06c00cc018c222124822
def v197 : W := 0xc78070038007025c11841c42584
def v198 : W := 0x287380006c0001a34a0003b4800
def v199 : W := 0xfffffffffffffd9bed7afbafb7a
def v200 : W := 0x28738cc06c00cd83cc7223a4872
def v201 : W := 0x28738cc06c00cda3ce7323b4873
def v202 : W := 0x28738cc06c00cda3ce7323b4851
def v203 : W := 0x28738cc06c00cda3ca7123b4871
def v204 : W := 0xe7f07c3f838f019ac170b80a300
def v205 : W := 0xc780703fe38fc01901009b8e370
def v206 : W := 0x28738cfc6f88ce459ca6a56cea6
def v207 : W := 0xeff3fcffe38fc1bbc773bb8e370
def v208 : W := 0x28738cfc6f88cc018c22a12ca22
def v209 : W := 0xd78c733f93ff30182108d80b308
def v210 : W := 0xc7807c3f838fc0188170b80a370
def v211 : W := 0xe7f0703fe38f019b41009b8e300
def v212 : W := 0xe7fffc3c0000018ef77a7000000
def v213 : W := 0xeff3fcfc000001aac7733000000
def v214 : W := 0xe7807c3fe38fc19801509a8a350
def v215 : W := 0x2fff8cfc000001aef77b7000000
def v216 : W := 0xeff3fc3fef8fc1bbcb70bbbeb70
def v217 : W := 0x2fff80006ff001b75a000bb6c00
def v218 : W := 0xd7ff800393f002575a000d66c00
def v219 : W := 0xc7f0703f838f001bc120b90e320
def v220 : W := 0xd7fff33c0000024ef7ae7000000
def v221 : W := 0xffff8cc3fff0cff75a510ff6c51
def v222 : W := 0xffffffff900f33eef7ff7440084
def v223 : W := 0xfffffffc6c00cfeef7ff7290051
def v224 : W := 0xfffff303ffff33f75a840ff6c84
def v225 : W := 0xeff07cffef8fcdbbc171bb9e371
def v226 : W := 0x387c0fc07c70ffe7f0fd67d54fd
def v227 : W := 0x387f8fc07070f3e7f6ff67c54fc
def v228 : W := 0x387f80007ff0000108000124800
def v229 : W := 0xffff8ffffc08ffe6f62a66d0000
def v230 : W := 0xffff8ffffff8fff7fe2aefffe2a
def v231 : W := 0x387f8fc3838f03f6f6ffe80a300
def v232 : W := 0xfffffffc000003e6f6ff6000000
def v233 : W := 0xffff8ffc000003e6f62a6000000
def v234 : W := 0xfffffffffffffff7feffefffeff
def v235 : W := 0x387f8fc393ff33f6f6ffec4b78c
def v236 : W := 0x387f8ffc00000000a42a6000000
def v237 : W := 0xffffffc07ff8ffe75ad50124800
def v238 : W := 0x387ff03c7c7f03ef5b0097fcf00
def v239 : W := 0x387f8ffc7ff00001ac2a6124800
def v240 : W := 0xffff8003fff003e75a0007f4800
def v241 : W := 0xffff80007ff003e75a000124800
def v242 : W := 0xffffffffffffffeffffff7fdaff
def v243 : W := 0xffff8000000003e652000000000
def v244 : W := 0xffffffc0000003e652d50000000
def v245 : W := 0xffff8003fc0003e6520006d0000
def v246 : W := 0xd78c000393f0025410000c42400
def v247 : W := 0xffffffff93ff33fef7fffc4b78c
def v248 : W := 0xc780703f8007019ac170ba8a370
def v249 : W := 0xc780703c0000000801001000000
def v250 : W := 0x3f800ffc7f80fff801d59eda3d5
def v251 : W := 0xfffff03c000003ee53001000000
def v252 : W := 0xfffff33c000003ee738c5000000
def v253 : W := 0xd78c733c0000024c318c5000000
def v254 : W := 0xfffffffc7c70ffeef7ff76d14dd
def v255 : W := 0xffff8003f3f003f752000fc6400
def v256 : W := 0xffff800013f003e652000000000
def v257 : W := 0xf7fc7f3ff3fff3dff1fcffcf7fc
def v258 : W := 0xe7f07c3c0000018ac1703000000
def v259 : W := 0xffff800003f003f652000802400
def v260 : W := 0xffff800393f0025410000c42400
def v261 : W := 0xffff800393f003f652000ed2400
def v262 : W := 0xfffffffc107033eef7ff7001008
def v263 : W := 0xfffffffc007003eef7ff7001408
def v264 : W := 0xfffffffc107003eef7ff7440400
def v265 : W := 0xfffffffc13f003eef7ff7000000
def v266 : W := 0xfffffffc1c703feef7ff745148d
def v267 : W := 0xf80c7fffffffffe020ddc6d92dd
def v268 : W := 0xffffffff907f33eef7ff744148c
def v269 : W := 0xf80c7fc3fc7fffe430dd46d14dd
def v270 : W := 0xf80c7fc3fc7fffe410d506d04d5
def v271 : W := 0xf8007fc3fffffff000d58edb7dd
def v272 : W := 0xf80c7fc3ffffffe000d506d00d5
def v273 : W := 0xff8c7ffffffffffc31dddedb7dd
def v274 : W := 0xc780703f838f00190100990e320
def v275 : W := 0xc780703f838f00188120b80a320
def v276 : W := 0xc780703f838f019a41509a8a350
def v277 : W := 0xf8007fc0000003e000d50000000
def v278 : W := 0xc780703f93ff00180100980a300
def v279 : W := 0xc7807c3f800fc19ac170ba8a370
def v280 : W := 0xc780703f93ff30180100980b708
def v281 : W := 0xffffffff800703eef7ff76d00d5
def v282 : W := 0xc78c703f83f7025c318cdc4b78c
def v283 : W := 0xfff3fffc000003eac7f73000000
def v284 : W := 0xc7f0703f8387019bc170bb8e370
def v285 : W := 0xd78c703f93ff30180100980b308
def v286 : W := 0xd073f30393ff3252c6a6ac4b78c
def v287 : W := 0xcf83f0ff8f8f0c180d02982ab02
def v288 : W := 0xcf83f03f8f8f00380b00983ab00
def v289 : W := 0xd073f33f900f324b6b8cd56db8c
def v290 : W := 0xeff3f03fef8f01bb4b009bbeb00
def v291 : W := 0xfffff33ffc0f33ee738c56d0084
def v292 : W := 0xfffff03fffff00190900992eb00
def v293 : W := 0xe7f00003e380019340000b86000
def v294 : W := 0xfffffc3c0000018ac1703000000
def v295 : W := 0xeff38003ef8001b34a000bb6800
def v296 : W := 0xffffffffffffffff7bdddffffdd
def v297 : W := 0xfffffffc000003ee73dd5000000
def v298 : W := 0xeff3fcfc000003eed7f73000000
def v299 : W := 0xe7f07c3f8007019ac1703a82150
def v300 : W := 0xe00ffc03e38fc195365acb8e370
def v301 : W := 0xe00ffc3fe07fc18c9b70b2a8f70
def v302 : W := 0xffffffffffffffffdbf5bffeff5
def v303 : W := 0xe7f07c3fe38fc19ac170ba8a350
def v304 : W := 0xe7f07c3fe00fc19ac1703a82150
def v305 : W := 0xe7f07c3fe00fc18ac170b288370
def v306 : W := 0xffffffffff8ffffff7ffffde3f5
def v307 : W := 0xe7f07c3fe00fc18bc1703384070
def v308 : W := 0xe7f07c3fe38fc18bc170b38c270
def v309 : W := 0xe7f07c3fe38fc0198120b90e320
def v310 : W := 0xf8007ffc03f003f9adff7926c00
def v311 : W := 0xe7f07c3fe38fc19bc1703b86050
def v312 : W := 0xe7f07c3fe38fc19b41509b8e350
def v313 : W := 0xf800003ffff003f9ad2a7ff6c00
def v314 : W := 0xf8007ffffffffff9adff7ff6cd5
def v315 : W := 0xf8007ffffff003f9adff7ff6c00
def v316 : W := 0xffff80000008ffe65200800922a
def v317 : W := 0xd78c733f93ff325c11849c4a784
def v318 : W := 0xfffffc3ffc0fc3eed37036d0050
def v319 : W := 0xffff803ffff003ffff2a7ff6c00
def v320 : W := 0xffff803ffc0fffeef72a76d00d5
def v321 : W := 0xf8007fc3fffffff108d50ff6cd5
def v322 : W := 0xf8007ffffc0fffe8a5ff76d00d5
def v323 : W := 0xffff803ffc0003eef72a76d0000
def v324 : W := 0xffff8ffffff003f7fe2a6ff6c00
def v325 : W := 0xfffff33ffff003ff7b8c5ff6c00
def v326 : W := 0xffffffc003fffff75ad50926cd5
def v327 : W := 0xffffffc003f003f75ad50926c00
def v328 : W := 0xfffffc3ffff003ffdb703ff6c00
def v329 : W := 0xfffffffc7ff003efffff7124800
def v330 : W := 0xfffffffc03f003ffffff7926c00
def v331 : W := 0xffffffc3fff703f75ad50ff6cd5
def v332 : W := 0xffffffc3fff03ff75ad50ff6c85
def v333 : W := 0xffffffffffffffffffff7ff6cd5
def v334 : W := 0xffffffc3fff0cff75ad50ff6c51
def v335 : W := 0xffffffc3ffffc3f75ad50ff6c50
def v336 : W := 0xffffffc3ffff33f75ad50ff6c84
def v337 : W := 0xffffffc3fff8fff75ad50ff6c00
def v338 : W := 0xffffffc3fffffff348d50ff68d5
def v339 : W := 0xffffffc3fffffff518d50ff6cd5
def v340 : W := 0xffffffc3fffffff75a500ff6c50
def v341 : W := 0xfffffffffc0fffeef7ff7280050
def v342 : W := 0xffffffc3fffffff75a840ff6c84
def v343 : W := 0xfffffffffc0fffeef7ff7440084
def v344 : W := 0xfffffffffc0ffd8ae57a7280050
def v345 : W := 0xfffffffffc00cfeef7ff76d0051
def v346 : W := 0xffffffffec07cfeef7ff76d00d5
def v347 : W := 0xfffffffffc003feef7ff76d0085
def v348 : W := 0xfffffffffc0f33eef7ff76d0084
def v349 : W := 0xfffffffffc08ffeef7ff76d0000
def v350 : W := 0xfffffffffc0703eef7ff76d00d5
def v351 : W := 0xfffffffffc0fc3eef7ff76d0050
def v352 : W := 0xfffffffffc0fffeae5ff76d00d5
def v353 : W := 0xfffffffffc0fffecb5ff76d00d5
def v354 : W := 0xfffffffffc0fffeed3f536d00d5
def v355 : W := 0xe80c7cc3ec7fcda430594291459
def v356 : W := 0xe7f07c3ffffffd9bc970bbafb7a
def v357 : W := 0xe7f07c3fe3ffc19bc970bbaef70
def v358 : W := 0xe7f07c3fe3ffc19bc170bb8f778
def v359 : W := 0xe7f07c3fe3ffc19bc970bbafb7a
def v360 : W := 0xe8007cc3ec0fcda000510290051
def v361 : W := 0xe7f3fc3fe00fc18ac7723280050
def v362 : W := 0xeff38303ef8031b36a8c4bb788c
def v363 : W := 0xeff3fcfc107031aac773344148c
def v364 : W := 0xf8007fc3fc0ffda000510290051
def v365 : W := 0xeff3fcff800701aac7733290051
def v366 : W := 0xeff3fcffef8fcd9bcd72bbaeb72
def v367 : W := 0xeff3fcffe00fc1aac7733280050
def v368 : W := 0xfffffc3fffffc19bc970bbaeb70
def v369 : W := 0xeff3fcffef8fcdbbcb71bbbeb71
def v370 : W := 0xeff3fcffef8fcdbbc773bb9e371
def v371 : W := 0xfff07fffff8ffd9bc170bb8e370
def v372 : W := 0xfffffffffffffd9bc970bbaeb70
def v373 : W := 0x3f800ffc7c08fc16f62ae80b62a
def v374 : W := 0xff8c7ffffffffe5c318cdc4b78c
def v375 : W := 0x3f800fc07ff8fc0f5b00912da2a
def v376 : W := 0x3fff8ffc0000000ef72a7000000
def v377 : W := 0x3fff80007ff000175a000926c00
def v378 : W := 0xc7fff03c000003eef7ff7000000
def v379 : W := 0xc7ff800383f003f75a000ff6c00
def v380 : W := 0xfffffffc7c08ffeef7ff7000000
def v381 : W := 0xffff8fc3fff8fff75a000ff6c00
def v382 : W := 0xfffff003fff703f75ad50ff6cd5
def v383 : W := 0xc7807003800703fe53d51ed24d5
def v384 : W := 0xc7807003800703fe53d51ed25d5
def v385 : W := 0xffffffc3fc77fc19ad2a792792a
def v386 : W := 0xfffffffc0000018ae57a7000000
def v387 : W := 0xeff3fcff800f01aac7733000000
def v388 : W := 0xffff8000000f33e65200800938c
def v389 : W := 0x24410840440484
def v390 : W := 0x0
def v391 : W := 0x7ffc000ffc08a5ff70000d5
def v392 : W := 0x7ffc00000008a5ff7000000
def v393 : W := 0xf8007ffc000003e8a5ff7000000
def v394 : W := 0x13f8300000008009208
def v395 : W := 0x107030000000044148c
def v396 : W := 0x6c00cc0108000124822
def v397 : W := 0x6c000001080003b4800
def v398 : W := 0x7ff8fc110800892fb2a
def v399 : W := 0x387f8ffffffffc11ac2aed6ffae
def v400 : W := 0x387f8ffffffffc11ac2aebafb7a
def v401 : W := 0x387f8ffffff8fc11ac2aefffe2a
def v402 : W := 0x7ff8fc110800892ff2a
def v403 : W := 0x7ff8fc110800892fe2a
def v404 : W := 0x387f8fc0000003e6f6ff6000000
def v405 : W := 0x28738cc0000001a2c6732000000
def v406 : W := 0x3fff0001108000ff6c00
def v407 : W := 0x393f0001000000c42400
def v408 : W := 0xffffffff838f03fef7fff80a300
def v409 : W := 0x180f83c000000264368f4000000
def v410 : W := 0x393ff301108008d6ff8c
def v411 : W := 0xd78c733ffffffe5d398cdd6ffae
def v412 : W := 0xd78c733fffff325d398cdffff8c
def v413 : W := 0x393ff301108008d6ffae
def v414 : W := 0xe7f07c3fffffc19bc970bffef70
def v415 : W := 0x3f3fff01100008fcf7fc
def v416 : W := 0x3e3ffc01108008bafb7a
def v417 : W := 0x3e3ffc01108008baef70
def v418 : W := 0x3fc0ffc00000006d00d5
def v419 : W := 0x3fc000000000006d0000
def v420 : W := 0x3c00000008a52a7000000
def v421 : W := 0xffff8003ffffc3f75a008ffef70
def v422 : W := 0xffff8003ffff33f75a008ffff8c
def v423 : W := 0xffff8003fff8fff75a008fffe2a
def v424 : W := 0x3fff8c01108008ffee20
def v425 : W := 0x3fff0001108008ffff08
def v426 : W := 0x3fff0001108008fffe2a
def v427 : W := 0x3fff0001108008ffef20
def v428 : W := 0x3fff8301108008fffe08
def v429 : W := 0x3fff8fc1108008d6fe2a
def v430 : W := 0x3fff8fc1108008bafa2a
def v431 : W := 0x3ffff001108008ffef00
def v432 : W := 0x3ffff301108008d6ff8c
def v433 : W := 0x3fffffc110800892fb2a
def v434 : W := 0xfffff33fffff33ff7b8cdffff8c
def v435 : W := 0x3fffffc1000008edb7dd
def v436 : W := 0xfffffc3fffffc3ffdb70bffef70
def v437 : W := 0x3fffff01108008fffffc
def v438 : W := 0x3fffffc1108000ff6cd5
def v439 : W := 0x3fffffc1108008fffeff
def v440 : W := 0x3fffffc1108008ffeff5
def v441 : W := 0x3fffffc1108008fefffe
def v442 : W := 0x3fffffc1108008fffbff
def v443 : W := 0x3fffffc1108008ffffdd
def v444 : W := 0x3fffffc1108008ffffae
def v445 : W := 0x3fffffc1108008ffff7a
def v446 : W := 0x3fffffc1108008ffffff
def v447 : W := 0xf8000003fff003f108000ff6c00
def v448 : W := 0xffc0008fc00a42ae00922a
def v449 : W := 0xc7800003800003f652000ed2400
def v450 : W := 0x30000003000208c400108c
def v451 : W := 0x3c0388000000008008200
def v452 : W := 0xfffffffffffffc19ad2af92fb2a
def v453 : W := 0x30000003244308c444148c
def v454 : W := 0x733c000f3008218cd00938c
def v455 : W := 0xffc0008fc08a52af00932a
def v456 : W := 0x387ffffc7ffffc09adaef12dbae
def v457 : W := 0x387ffffc7ffffc09ad7af12db7a
def v458 : W := 0x387ffffc7ff8fc09adfff12da2a
def v459 : W := 0xffc0008fc08a52af00922a
def v460 : W := 0x703c000f000801009008300
def v461 : W := 0x387f80007c7003e75a0007f4c00
def v462 : W := 0x7c3c000fc0088170b008370
def v463 : W := 0x180f80001c7002641a000470c00
def v464 : W := 0x733c000f3008a5aef00938c
def v465 : W := 0xd78c7fff93fffe5cb5aefc4b7ae
def v466 : W := 0xd78c7fff93ff325cb5fffc4b78c
def v467 : W := 0x733f93ff3018218cdc4b78c
def v468 : W := 0x733c000f3008a5aef0093ae
def v469 : W := 0x387f80007ff002651a000574c00
def v470 : W := 0xe7f07fffe38ffd9be57afb8f37a
def v471 : W := 0x7fc00000000000d50000000
def v472 : W := 0x7c3c000fc008a57af00937a
def v473 : W := 0xfffffffc0008ffeef7fff00922a
def v474 : W := 0xfffffffc000f33eef7fff00938c
def v475 : W := 0x7ffc00000008a5fff009308
def v476 : W := 0x7ffc00000008a5fff00922a
def v477 : W := 0x7ffc00083008a5fff009208
def v478 : W := 0x7ffc0008fc08a5aef00922a
def v479 : W := 0xfffffffc7ff8ffeffffff12da2a
def v480 : W := 0x7ffc000f3008a5aef00938c
def v481 : W := 0x7ffc000ffc08a52af00932a
def v482 : W := 0x7ffc000ff008a5fff0093fc
def v483 : W := 0xf800000000004360a4000000
def v484 : W := 0xe0007c03e38fc19100508b8e370
def v485 : W := 0x7ffc000ffc08a5fff0093ae
def v486 : W := 0x7ffc000ffc08a5fff0092ff
def v487 : W := 0x7ffc000ffc08a5fef0093fe
def v488 : W := 0x7ffc000ffc08a5fff00937a
def v489 : W := 0x7ffc000ffc08a5fff0093ff
def v490 : W := 0x7ffc000ffc08a5fff0093dd
def v491 : W := 0xc00000070000430084001408
def v492 : W := 0xc000000700244308c444148c
def v493 : W := 0xc003c03f000002008c009208
def v494 : W := 0x7f803c03f00001ac2ae12da2a
def v495 : W := 0xc0007003800703e000d506d00d5
def v496 : W := 0x738000000000034a000124800
def v497 : W := 0x73800000000002c6222000000
def v498 : W := 0xd000730393ff325000848c4b78c
def v499 : W := 0x738000000000018c222124822
def v500 : W := 0xf8000007000041a000020c00
def v501 : W := 0xe0007c3fe00fc1888170b288370
def v502 : W := 0x7f803c00000000a42a6000000
def v503 : W := 0x3fff8ffc7ff8fc0fff2af12da2a
def v504 : W := 0x7f800003f0000108000124800
def v505 : W := 0x3fff8ffc7ff8fc17fe2ae92fe2a
def v506 : W := 0xd000733f900f3248218cd44938c
def v507 : W := 0x3fff8ffc7ff8fc1dbd2af92ff2a
def v508 : W := 0x3fff8ffc7ff8fc1bed2af92fb2a
def v509 : W := 0x28000cc06c00cda000510290051
def v510 : W := 0x78c003c0000000c31085000000
def v511 : W := 0xd7fff33f93ff325ef7aefc4b78c
def v512 : W := 0x78000000000001652000802400
def v513 : W := 0x38000ffc7c08fc00a42ae00922a
def v514 : W := 0x78000000000000e53001000000
def v515 : W := 0x38000fc07ff8fc010800812da2a
def v516 : W := 0x78c000003f0001410000802400
def v517 : W := 0x780003c038000180100980a300
def v518 : W := 0x38000fc07c00ffe000d506d00d5
def v519 : W := 0xd7fff33f93ff325f7b8cdd6ff8c
def v520 : W := 0x38000fc07c08fc0000000000000
def v521 : W := 0x38000fc07c08fda000510290051
def v522 : W := 0xff807fffff8ffff801d59eda3d5
def v523 : W := 0xd7fff33f93ff325dbdaefd6ffae
def v524 : W := 0x7f0003c0380001bc120b90e320
def v525 : W := 0x180003c01c003e6000850450085
def v526 : W := 0x7f000000380001340000906000
def v527 : W := 0xe7fffc3fe3ffc19fdb70bbaef70
def v528 : W := 0x78c733c03ff301c318cd80b78c
def v529 : W := 0x78c003f93ff301c3108dc4b78c
def v530 : W := 0x7f0003c0000000ac1203000000
def v531 : W := 0xe7fffc3fe38fc19ff77afb8e370
def v532 : W := 0x38000fc07c08fe6000850450085
def v533 : W := 0x7ff800003f000075a000124800
def v534 : W := 0x7f3803c0000000ac7223000000
def v535 : W := 0xe7fffc3fe3ffc19bed7afbafb7a
def v536 : W := 0x7ff80000000000652000000000
def v537 : W := 0x7fc003c03f0001ff128f90f728
def v538 : W := 0x7ff800003f0001518000926c00
def v539 : W := 0x7ff800003f0001348000926800
def v540 : W := 0x100f8300107032443a8c4461c8c
def v541 : W := 0x18007fc01c0ffe6000d504500d5
def v542 : W := 0x28007fc06c0ffda000d502900d5
def v543 : W := 0x20738c006000c183ca7023a4870
def v544 : W := 0x38007fc07c0ffc0000d500000d5
def v545 : W := 0xf87fffffffffffe1acffe7fdaff
def v546 : W := 0x3fff8ffc00000006f62a6000000
def v547 : W := 0xc0007fc3800fffe000d506d00d5
def v548 : W := 0xd7fff33c0000024e738c5000000
def v549 : W := 0xc78c703f83ff001c1100980a700
def v550 : W := 0xd0007303900f324000840440084
def v551 : W := 0xc7f0703f838f001b4100990e300
def v552 : W := 0xd0007fc3900ffe4000d504400d5
def v553 : W := 0xe0007fc3e00ffd8000d502800d5
def v554 : W := 0xe0007c03e00fc18000500280050
def v555 : W := 0xfff07fffff8ffffbc1f5bfde3f5
def v556 : W := 0xe7807c3fe00fc19ac170ba8a370
def v557 : W := 0xffffffffe38fc3fff7fffb8e370
def v558 : W := 0xe7807c3fe38fc1988170ba8a370
def v559 : W := 0xe7fffc3c0000018ed3703000000
def v560 : W := 0xf8007fc0000fffe000d500000d5
def v561 : W := 0xf80fffc3fc7fffe41ad506f0cd5
def v562 : W := 0xe7fffc3fe3ffc19bc970bbaeb70
def v563 : W := 0xff807fc3fc0ffff652d50ed24d5
def v564 : W := 0xf87fffc3ffffffe108d507f48d5
def v565 : W := 0xfff07fc3ff8ffff340d50fd60d5
def v566 : W := 0xe7f3fc3fe38fc19bcb70bbaeb70
def v567 : W := 0x7ff803c0000000cb52a7000000
def v568 : W := 0x7ff80007ff000175a000926c00
def v569 : W := 0x7ff800003f002775a000d76c00
def v570 : W := 0x7ff800003f001b75a000bb6c00
def v571 : W := 0x7ff80006ff000175a000bb6c00
def v572 : W := 0x7ff80001ff000175a000d76c00
def v573 : W := 0x7ff8003e3f000175a000ba6c00
def v574 : W := 0x7ff800393f000175a000d66c00
def v575 : W := 0x7ff800383f000175a000ff6c00
def v576 : W := 0x7ff8003fffffc175a000ff6cd5
def v577 : W := 0x7ff803c0000000ae52a7000000
def v578 : W := 0x7ff803c00000006f62a6000000
def v579 : W := 0x7ff803c0000000ed3203000000
def v580 : W := 0x7ff803c0000000e73085000000
def v581 : W := 0x100f830010703244368e444148c
def v582 : W := 0x180003c3fc0ffe60008506d00d5
def v583 : W := 0x7ffc0008fc08a57af00922a
def v584 : W := 0x28000cc3fc0ffda0005106d00d5
def v585 : W := 0xc0007003fc0fffe000d506d00d5
def v586 : W := 0x3fff80007ff000075a000124800
def v587 : W := 0x38000fc3fc0ffc00000006d00d5
def v588 : W := 0xc7f0703f838f001ac120b80a300
def v589 : W := 0xc7f0703f8007019ac1703a82150
def v590 : W := 0xd780733f93ff325801849c4b78c
def v591 : W := 0xd0007303fc0ffe40008406d00d5
def v592 : W := 0xe0007c03fc0ffd80005006d00d5
def v593 : W := 0xe7807c3fe38fc19901509b8e370
def v594 : W := 0xf8000003fc0003e0000006d0000
def v595 : W := 0xf8000003fc0fffe0000006d00d5
def v596 : W := 0xf80fffc3fc0fffe436df46d00d5
def v597 : W := 0xff807fc3fc0fffee53d516d00d5
def v598 : W := 0xf87ffffffc0fffe0a4ff66d00d5
def v599 : W := 0xf873ffc3fc0fffe2c6f726d00d5
def v600 : W := 0xff8c7ffffc0fffec31dd56d00d5
def v601 : W := 0xfff07ffffffffd9bc970bbafb7a
def v602 : W := 0xe7f3fc3fe38fc19bc772bb8e370
def v603 : W := 0xd78ff33f93ff325c378edc4b78c
def v604 : W := 0x7ff803c0000026ef7af7000000
def v605 : W := 0x7ff803c000001aef77b7000000
def v606 : W := 0x7ff803c03f00019ad2af92fb2a
def v607 : W := 0x7ff803c03f0000fff2af12da2a
def v608 : W := 0x7ff803c0380001ff72af90e320
def v609 : W := 0x7ff803c03f00017fe2ae92fe2a
def v610 : W := 0x7ff83fc0000000ef7af7000000
def v611 : W := 0x7ff803c03f0001fdb20b92ef20
def v612 : W := 0x7ff803c03f0001f7b08d92ff08
def v613 : W := 0x7ff803c03f0001ffd2af92ff2a
def v614 : W := 0x7ff803c03f0001fff2af92fb2a
def v615 : W := 0x7ff803c03f0001fff2af92ff2a
def v616 : W := 0x7fffc3c0000000ef77a7000000
def v617 : W := 0x7fff03c0000000ef7ff7000000
def v618 : W := 0x7ff8ffc0000000ef72a7000000
def v619 : W := 0x7ff8cfc0000000ef77b7000000
def v620 : W := 0x7fff33c0000000ef7ae7000000
def v621 : W := 0x80380c00c000c000c020020802
def v622 : W := 0x80380000c0000200a000030800
def v623 : W := 0x7fffffc000ffc0ef7ff70000d5
def v624 : W := 0xfff80000ff000375a000936c00
def v625 : W := 0xfff07ffffc0fffeac1f536d00d5
def v626 : W := 0x100c03001070300020084001008
def v627 : W := 0x100c000013f0000000000000000
def v628 : W := 0x100c00001070024410000440400
def v629 : W := 0x100003001000324000840440084
def v630 : W := 0xffff8303fff033f77a8c4ff7c8c
def v631 : W := 0x100c030000000244308c4440484
def v632 : W := 0x100c030000000244308c4000000
def v633 : W := 0x17ff833c0000024ef7ae7000000
def v634 : W := 0x387f8ffc7ff8fe45bcaee56deae
def v635 : W := 0x17ff800013f002575a000d66c00
def v636 : W := 0x28738cc06000c1a3c6732384070
def v637 : W := 0x28700cc06c00cda3c0712394071
def v638 : W := 0xe8007fc3ec0ffda000d502900d5
def v639 : W := 0xc780733f838f3018218cd80b38c
def v640 : W := 0xc780703f838f025c11849c4a784
def v641 : W := 0xd780733f938f325801849c4a384
def v642 : W := 0xd78c733f838f025c318cd80a300
def v643 : W := 0xeff3fffc000001aae7ff7000000
def v644 : W := 0xeffffcfc000001aef77b7000000
def v645 : W := 0xefff8003eff001b75a000bb6c00
def v646 : W := 0xfffffffc000003eef7ff7440484
def v647 : W := 0xfffffcfc000003eed7733000000
def v648 : W := 0xfffffffc000001aae77b7000000
def v649 : W := 0xfffffffc000033eef7ff700108c
def v650 : W := 0xfffffffc100033eef7ff7440084
def v651 : W := 0xffff8003fff003f75a840ff6c84
def v652 : W := 0xffff8303fff033f75a840ff6c84
def v653 : W := 0xfffffcc3ffffcff75a510ff6c51
def v654 : W := 0x100c03001c703244388c4471c8c
def v655 : W := 0xdf8ff3ff9fff3e5c3d8edc6bf8e
def v656 : W := 0xf8007fc3fc0fffe410d506d04d5
def v657 : W := 0xdf8ff33f9fff327c3b8cdc7bf8c
def v658 : W := 0x100c030010783244308c444148c
def v659 : W := 0x100c030010703264328c445148c
def v660 : W := 0x100c030010703264308d445148d
def v661 : W := 0x100c030010703264328d444148c
def v662 : W := 0x100c030013f03244308c444148c
def v663 : W := 0x100c030013f83244308cc44968c
def v664 : W := 0x100c030393ff3254308ccc4b78c
def v665 : W := 0x100c03007ff8fe45388cc56deae
def v666 : W := 0x100c03001c703e44388c4461c8e
def v667 : W := 0x100c03001c703e44308c445148d
def v668 : W := 0x387f8fc07c70fc01ac2a612582a
def v669 : W := 0xffff8003fff001b34a000bb6800
def v670 : W := 0xfff80fc0000002ef72b7000000
def v671 : W := 0x100c733c107f324c318cd44978c
def v672 : W := 0x100c033f93ff30102008cc4b78c
def v673 : W := 0x100c033c13f83244308cc44968c
def v674 : W := 0x100c03c010703e44348e444148e
def v675 : W := 0x100c03c010703e44308d444148d
def v676 : W := 0x100c03c010703244348f444148c
def v677 : W := 0x100c0ffc13f8fc00a42ae00922a
def v678 : W := 0x178c033c13f0325c318cdc4b78c
def v679 : W := 0x100c733c13ff3008218cd00938c
def v680 : W := 0x100f8300107032443c8e4461c8e
def v681 : W := 0x17ff800013f000175a000926c00
def v682 : W := 0x178c033c13f8301c3108d80b708
def v683 : W := 0x17ff833c0000000ef72a7000000
def v684 : W := 0x180c03001c703264308c445148c
def v685 : W := 0x18007fc3fc0ffe6000d506d00d5
def v686 : W := 0x180c03c01c703e44308c444148c
def v687 : W := 0x180c03c01c003e64308d4450085
def v688 : W := 0x180c03c010703264308d444148c
def v689 : W := 0xe7f3fc3c0000018ac7723000000
def v690 : W := 0x180f830010703264328c444148c
def v691 : W := 0x180f83001c703244388c4461c8c
def v692 : W := 0x180f83c010703244348e444148c
def v693 : W := 0x180f83c000000264368f4440484
def v694 : W := 0x180f83c010003264368f4440084
def v695 : W := 0x180f83c000000264368f4450085
def v696 : W := 0x180f83c01c7032643e8f4471c8c
def v697 : W := 0x180f83c01c703e643e8e4471c8e
def v698 : W := 0x180f83c01c703e643c8f4471c8f
def v699 : W := 0x180f83c01c703e643e8f4461c8e
def v700 : W := 0x1fff80001ff000175a000926c00
def v701 : W := 0x180f83c07ff8fc012c0ac12da2a
def v702 : W := 0x1fff800003f002775a000926c00
def v703 : W := 0x1fff83fc0000000ef72a7000000
def v704 : W := 0x1fff803c0000026ef72a7000000
def v705 : W := 0x1fff8003fff002775a000ff6c00
def v706 : W := 0x1fff83c01ff03e775a850d76c85
def v707 : W := 0x1ffffffc0000026ef7ff7000000
def v708 : W := 0x1fff83fc1c003e6ef7af7450085
def v709 : W := 0x20700c006c00cd83c87023a4872
def v710 : W := 0x20700c006c00c183c87023b4870
def v711 : W := 0x20700c03e38fc193c070ab8e370
def v712 : W := 0x20700c3c7ff8fc018820a12da2a
def v713 : W := 0x287380006c00000108000124800
def v714 : W := 0x27ff800063f001975a000ba6c00
def v715 : W := 0x27ff800063f000175a000926c00
def v716 : W := 0x20738c006000c183cc7223a4872
def v717 : W := 0x27ff8c3c0000018ef77a7000000
def v718 : W := 0x27ff8c3c0000000ef72a7000000
def v719 : W := 0x28007fc3fc0ffda000d506d00d5
def v720 : W := 0xffff8c03fff0c3f7da702ff6c70
def v721 : W := 0x28738c006c00c183c87023a4870
def v722 : W := 0x28738cc06c0001a3ce7323b4800
def v723 : W := 0x28738cc06c00c1a3ce7323b4870
def v724 : W := 0x387f8ffc7ff8fd83ec7ae3ada7a
def v725 : W := 0x28738cc06c00cda18c7323b4873
def v726 : W := 0x28738cc06c00cda3ce2223b4822
def v727 : W := 0x28738cc06c00cda3cc7323b4873
def v728 : W := 0x28738cc06c00cda3ce7323a4872
def v729 : W := 0x28738cc06c00cda3ce732124822
def v730 : W := 0x28738cc06c00cda3ce7223b4872
def v731 : W := 0x28738ffc6c08fc01ac2ae12da2a
def v732 : W := 0x2fff800003f001b75a000926c00
def v733 : W := 0x2ff38cfc000001aac7733000000
def v734 : W := 0x2fff80006ff000175a000926c00
def v735 : W := 0x2ffffffc000001aef7ff7000000
def v736 : W := 0x2fff8cc06ff0cdb75a510bb6c51
def v737 : W := 0x2fff803c000001aef72a7000000
def v738 : W := 0x2fff8003fff001b75a000ff6c00
def v739 : W := 0x2fff8cfc0000000ef72a7000000
def v740 : W := 0x2fff8cfc6c00cdaef77b7290051
def v741 : W := 0x307c0f3c73f8f001a028e10d228
def v742 : W := 0xf87ffffffffffe41acaee56daae
def v743 : W := 0xf87ffffffffffd81ac7ae3ada7a
def v744 : W := 0x38007fc3fc0ffc0000d506d00d5
def v745 : W := 0xffff8ffffff8fe55bc2aed6fe2a
def v746 : W := 0x38738fc07c08fc018c222124822
def v747 : W := 0x380c0ffc7ff8fc002008c009208
def v748 : W := 0x380c0fc07c78fe44308c444148c
def v749 : W := 0x38700ffc7f88fc018020a10c220
def v750 : W := 0x380f8fc07c78fc002c0a402180a
def v751 : W := 0xffff8ffc7ff8ffe7fe2ae12da2a
def v752 : W := 0xffff8ffffff8fd93ec2aebafa2a
def v753 : W := 0x387f83c07ff03c012c0a412580a
def v754 : W := 0x387f83007ff03245388c4565c8c
def v755 : W := 0x387f83007c7033e77a8c47f5c8c
def v756 : W := 0x387f8c3c7ff8c0018820a12ca20
def v757 : W := 0xc78070038007001801001802100
def v758 : W := 0x387f8fc07c70fe45bcae6565cae
def v759 : W := 0x387f8ffc13f83000a42ae009208
def v760 : W := 0xfffffffc7ff8fe4dbdaef12da2a
def v761 : W := 0xfffffffc7ff8fd8bed7af12da2a
def v762 : W := 0x387f8ffc6c00cc01ac2a6124822
def v763 : W := 0x387f8ffc7ff0fc01ac2ae12da2a
def v764 : W := 0x3fff80007ff0001348000926800
def v765 : W := 0x3fff800003f000175a000926c00
def v766 : W := 0x3fff80007ff0001518000926c00
def v767 : W := 0x3fff80007ff002775a000d76c00
def v768 : W := 0x3fff80007ff001b75a000bb6c00
def v769 : W := 0x3fff80007ff003f75a000ff6c00
def v770 : W := 0xc0007fc3fc0fffe000d506d00d5
def v771 : W := 0x3fff8ffc000001aef77b7000000
def v772 : W := 0x3fff8ffc0000000cb52a7000000
def v773 : W := 0x3fff8fc07ff8fc175a000926c00
def v774 : W := 0x3fff803c0000000ef72a7000000
def v775 : W := 0x3fff8003fff000175a000ff6c00
def v776 : W := 0x3fff8ffc0000000ae52a7000000
def v777 : W := 0x3ffffffc0000000ef7ff7000000
def v778 : W := 0x3fff8ffc000003eef7ff7000000
def v779 : W := 0x3fff8ffc0000026ef7af7000000
def v780 : W := 0x3fff8ffc7c08fc0ef72a7000000
def v781 : W := 0xc0007003800f000000000000000
def v782 : W := 0xc78000038380001000000802000
def v783 : W := 0xfffff03fffff03ff5b009ffef00
def v784 : W := 0xc780700393ff325c11849c4b78c
def v785 : W := 0xc780703f8007001801001802100
def v786 : W := 0xc780703f8007019a41501a82150
def v787 : W := 0xc780703f838700180100980a300
def v788 : W := 0xc780703f800f019a41509a8a350
def v789 : W := 0xc780703f800f00180100980a300
def v790 : W := 0xc780703f8387019a41509a8a350
def v791 : W := 0xc7fff03c0000000ef72a7000000
def v792 : W := 0xc7ff800383f000175a000926c00
def v793 : W := 0xd00c733f93ff3240208cc44928c
def v794 : W := 0xd00c7303907f3244308c444148c
def v795 : W := 0xd78c700393f7025c11841c42584
def v796 : W := 0xd78c000393f003f652000ed2400
def v797 : W := 0xd78c030393f03254308c4c4348c
def v798 : W := 0xd78c003f93f0025c3108dc4b708
def v799 : W := 0xd78c000393ff325410008c4b78c
def v800 : W := 0xd78c033f93f832543008cc4b608
def v801 : W := 0xd78c73039077325c318c5c4358c
def v802 : W := 0xd78c733c13f8324c318cd009208
def v803 : W := 0xd78c733c1070324c318c544148c
def v804 : W := 0xd78c733c03f0025c318cd80b708
def v805 : W := 0xf8007fc3fc0ffc0000000000000
def v806 : W := 0xffff8003fff0001108000926800
def v807 : W := 0xfffffffc7c00ffeef7ff76d00d5
def v808 : W := 0xfffffffc00000008a52a7000000
def v809 : W := 0xffffffff800f03eef7ff7000000
def v810 : W := 0xffff8fc3fff0fff75ad50ff6cd5
def v811 : W := 0xfffff003ffff03f75a000ff6c00
def v812 : W := 0xd78c733f93ff33fe738cdedb78c
def v813 : W := 0xd78c733f93ff33de71dcdecb7dc
def v814 : W := 0xd78c733f93ff33fc31dddedb7dd
def v815 : W := 0xd78c733ffffffe5c318cdedb7dd
def v816 : W := 0xd78c733ff3fff25d318cdfcf7fc
def v817 : W := 0xd78c733f93ff33fe73dddc4b78c
def v818 : W := 0xd78c7f3f93fff25cb1fcfc4b7fc
def v819 : W := 0xe7f07c3ff3fff19bc170bfcf7fc
def v820 : W := 0xd7fc733f93ff325ff1acfd4f7ac
def v821 : W := 0xd78c7fff93fffe5c31dddc4b7dd
def v822 : W := 0xeff38003ec0003f75a000ff6c00
def v823 : W := 0xe7fc7c3fe3ffc19ff178fb8f778
def v824 : W := 0xf78c7f3ff3fff3dc31dcdecb7dc
def v825 : W := 0xf7fc0003f3f003d750000fc6400
def v826 : W := 0xf8738003fc0003e34a0007f4800
def v827 : W := 0xf7fc7f3ff3fff19be178fb8f378
def v828 : W := 0xf7fc7f3f93ff33def1fcfc4b78c
def v829 : W := 0xf7fc7c3ff3ffc3dfd170bfce770
def v830 : W := 0xf7fc7f3ff3fff25db1acfd4f7ac
def v831 : W := 0xff8c0003fff003f410000ed2400
def v832 : W := 0xf873ffc3fc0fffe18cf727f48f7
def v833 : W := 0xff8c733fffff33fc318cdedb78c
def v834 : W := 0xff8c7fff93ff33fc31dddc4b78c
def v835 : W := 0xfffffffc6c00cfefffff7124822
def v836 : W := 0xfffff33f93ff33fe738cdc4b78c
def v837 : W := 0xffff80006c0003e75a0003b4800
def v838 : W := 0xfffc7ffffffffffff1fdffdf7fd
def v839 : W := 0xfffffffc13f833eef7fff009208
def v840 : W := 0xfffffffc03f003fef7fff80b708
def v841 : W := 0xfffffffc6c0003efffff73b4800
def v842 : W := 0xffffffff93ff325cb5aefc4b78c
def v843 : W := 0xfffffffff3fff3fff7ffffcf7fc
def v844 : W := 0xc780703f93ff001801009c4a700
def v845 : W := 0xc780703f838f001a4100980a300
def v846 : W := 0xc780703f838f00180150980a350
def v847 : W := 0xc780703f838f019a4150980a300
def v848 : W := 0xc780703f838f019a41009a8a300
def v849 : W := 0xc780703f838f019801509a8a350
def v850 : W := 0xc780703f838fc0180100980a370
def v851 : W := 0xc780703fe38fc01801009a8a350
def v852 : W := 0xc780703fe38f001901009b8e300
def v853 : W := 0xc780703f93ff325c11849c4b78c
def v854 : W := 0xc780703fe38fc0190100990e320
def v855 : W := 0xc780703fe38fc19b41509b8e370
def v856 : W := 0xc780703f838f001801009a8a350
def v857 : W := 0xf7fc733ff3ff33df718cdfcf78c
def v858 : W := 0xc7807c3f8007019ac1703a82150
def v859 : W := 0xc780733f93ff325c318cdc4b78c
def v860 : W := 0xc780733f93ff3018218cdc4b78c
def v861 : W := 0xc7807c3f800fc0188170b80a370
def v862 : W := 0xc7807c3f838fc0180150980a350
def v863 : W := 0xc7807c3f838f00188170b80a300
def v864 : W := 0xc7807c3f838fc0188120b80a320
def v865 : W := 0xc7807c3fe38fc19bc170bb8e370
def v866 : W := 0xc7807c3f838fc19ac170ba8a370
def v867 : W := 0xc7807c3fe38fc0198170bb8e370
def v868 : W := 0xc78c703f83f7001c3108d80b708
def v869 : W := 0xc78c703f83ff00182108d80b308
def v870 : W := 0xc78c703f93ff325c318cdc4b78c
def v871 : W := 0xc78c703f93ff301c3108dc4b78c
def v872 : W := 0xc78c703f83ff025c318cdc4b78c
def v873 : W := 0xc78c733f83ff301c318cd80b78c
def v874 : W := 0xc7f0703f838f00198120b90e320
def v875 : W := 0xc7f0703f8387001bc120b90e320
def v876 : W := 0xc7f07c3f838fc19bc170bb8e370
def v877 : W := 0xc7f0703fe38fc19bc170bb8e370
def v878 : W := 0xc7f0703fe38fc01bc120bb8e370
def v879 : W := 0xc7f0703f838f019bc170bb8e370
def v880 : W := 0xc7f07c3f838fc01bc170b90e370
def v881 : W := 0xc7ff800383f001975a000ba6c00
def v882 : W := 0xc7ff800003f003f75a000926c00
def v883 : W := 0xc7ff800383f002575a000d66c00
def v884 : W := 0xc7fff00383f703f75ad50ff6cd5
def v885 : W := 0xc7ff803c000003eef72a7000000
def v886 : W := 0xc7ff8003fff003f75a000ff6c00
def v887 : W := 0xc78c733f83ff325c318cdc4b78c
def v888 : W := 0xc7fff03c0000024ef7ae7000000
def v889 : W := 0xc7fffffc000003eef7ff7000000
def v890 : W := 0xc7fff03f800703eef7ff76d00d5
def v891 : W := 0xd0007fc3fc0ffe4000d506d00d5
def v892 : W := 0xd780733f938f30180100980a300
def v893 : W := 0xfffff33fffff325d398cdd6ff8c
def v894 : W := 0xd78c703f93f7025c318cdc4b78c
def v895 : W := 0xd78c733f83f7025c318cdc4b78c
def v896 : W := 0xd78c703f93ff325c11009c4b78c
def v897 : W := 0xd78c703f93ff025c3108dc4b708
def v898 : W := 0xd78c703f93ff025c11849c4a784
def v899 : W := 0xd78c733f83ff025c318cd80b708
def v900 : W := 0xd78c733f93ff025c318cdc4a700
def v901 : W := 0xd78c733f93f7325c318cdc4b78c
def v902 : W := 0xd78c733f93ff30182108dc4b78c
def v903 : W := 0xd78c733f93ff3018218cd80b38c
def v904 : W := 0xc7fff03c0000018ef77a7000000
def v905 : W := 0xd7ff800393f003f75a000ff6c00
def v906 : W := 0xd78c733f93ff3258218cdc4b38c
def v907 : W := 0xd78c733f93ff325c3108dc4b708
def v908 : W := 0xd7ff800393f0025518000d66c00
def v909 : W := 0xd7ff800003f002575a000926c00
def v910 : W := 0xd78c733f93ff325c318cd80b308
def v911 : W := 0xd7fff33f900f324ef7ae7440084
def v912 : W := 0xd7fff30393ff32575a840d66c84
def v913 : W := 0xd7ff803c0000024ef72a7000000
def v914 : W := 0xd7ff8003fff002575a000ff6c00
def v915 : W := 0xd7fff33c0000024cb5ae7000000
def v916 : W := 0xd7fff33c000003eef7ff7000000
def v917 : W := 0xdffff3fc0000026ef7af7000000
def v918 : W := 0xdfff80039ff002775a000d76c00
def v919 : W := 0xd7fffffc0000024ef7ff7000000
def v920 : W := 0xdfff80039ff003f75a000ff6c00
def v921 : W := 0xdffff3fc000003eef7ff7000000
def v922 : W := 0xe7807c3f838f01980150980a300
def v923 : W := 0xe0007fc3fc0ffd8000d506d00d5
def v924 : W := 0xe780703fe38f019801009a8a300
def v925 : W := 0xe7807c3fe38fc0180100980a300
def v926 : W := 0xe7807c3fe00fc18801501280050
def v927 : W := 0xe7807c3fe38fc19a41509a8a350
def v928 : W := 0xe7f0703fe387019bc170bb8e370
def v929 : W := 0xe7f0703f838f019a4100980a300
def v930 : W := 0xe7f0703fe38f00190100990e300
def v931 : W := 0xe7f0703fe38f019bc120bb8e320
def v932 : W := 0xe7f0703fe38f019b41509b8e350
def v933 : W := 0xe7f0703fe38fc19b41009b8e370
def v934 : W := 0xfffffc3fe38fc3ffd370bb8e370
def v935 : W := 0xffffffff800703fef7ff7a82150
def v936 : W := 0xe7f07c3f8007018ac1703280050
def v937 : W := 0xffffffffe38fc19be57afb8e370
def v938 : W := 0xe7f07c3f8007019ac1703802100
def v939 : W := 0xe7f07c3f838f019ac170ba8a350
def v940 : W := 0xe7f07c3f838f00188120b80a300
def v941 : W := 0xe7f07c3f800f018ac1703000000
def v942 : W := 0xe7f07c3f8387019bc170bb8e370
def v943 : W := 0xe7f07c3f800fc19ac170ba8a370
def v944 : W := 0xe7f07c3fe007c19bc1703b86170
def v945 : W := 0xe7f07c3f838fc19ac170b80a370
def v946 : W := 0xe7f07c3f838f019bc170b90e320
def v947 : W := 0xe7f07c3fe00fc19bc170bb8e370
def v948 : W := 0xe7f07c3fe38f019bc170bb8e300
def v949 : W := 0xe7f07c3fe387c19bc170bb8e370
def v950 : W := 0xe7f07c3fe387019bc1703b86150
def v951 : W := 0xe7f07c3fe38fc0198120bb8e370
def v952 : W := 0xe7f07c3fe38fc01bc120b90e320
def v953 : W := 0xe7f07c3fe38fc0198170b90e370
def v954 : W := 0xe7f07c3fe38fc1998170bb8e370
def v955 : W := 0xe7f07c3fe38fc19bc120bb8e320
def v956 : W := 0xd78c733f93ff301c3108d80b708
def v957 : W := 0xe8007cc3ec07cfe000d506d00d5
def v958 : W := 0xe7ff803c0000018ef72a7000000
def v959 : W := 0xe7ff800003f001975a000926c00
def v960 : W := 0xe7f07c3fe38fc19bc170b90e320
def v961 : W := 0xe7ff8003e3f0019348000ba6800
def v962 : W := 0xe7ff8003e3f003f75a000ff6c00
def v963 : W := 0xe7ff8003fff001975a000ff6c00
def v964 : W := 0xe7fffc3c0000018ae57a7000000
def v965 : W := 0xe7fffc03e3ffc1975a500ba6c50
def v966 : W := 0xe7fffc3fe00fc18ef77a7280050
def v967 : W := 0xe7fffc3c000003eef7ff7000000
def v968 : W := 0xe7fffffc0000018ef7ff7000000
def v969 : W := 0xeff3fffc000003eef7ff7000000
def v970 : W := 0xe8007fc3ec0fffe000d506d00d5
def v971 : W := 0xeff3fcfc0000018ac5723000000
def v972 : W := 0xeff3fc3c000001aac3703000000
def v973 : W := 0xefff8003eff003f75a000ff6c00
def v974 : W := 0xeffffcfc000003eef7ff7000000
def v975 : W := 0xf7ffff3c000003cef7fe7000000
def v976 : W := 0xf7ff8003f3f003d75a000fe6c00
def v977 : W := 0xf8007fc3fc0003e000d506d0000
def v978 : W := 0xf8007003fc0703e000d506d00d5
def v979 : W := 0xf8000cc3fc00cfe0005106d0051
def v980 : W := 0xf80003c3fc003fe0008506d0085
def v981 : W := 0xf8000fc3fff8fff108008fffe2a
def v982 : W := 0xf8000fc3fc08ffe0000006d0000
def v983 : W := 0xf8007c03fc0fc3e0005006d0050
def v984 : W := 0xf8007303ffff33f108848ffff8c
def v985 : W := 0xf8007303fc0f33e0008406d0084
def v986 : W := 0xf8007c03ffffc3f108508ffef70
def v987 : W := 0xf8007fc06c00cfe000d50290051
def v988 : W := 0xf8007fc01c003fe000d50450085
def v989 : W := 0xf8007fc3900f33e000d50440084
def v990 : W := 0xf8007fc3800703e000d506d00d5
def v991 : W := 0xf8007fc07c08ffe000d50000000
def v992 : W := 0xf8007fc3e00fc3e000d50280050
def v993 : W := 0xf8007fc3fc0ffd80005006d00d5
def v994 : W := 0xf8007fc3fc0ffd8000d502800d5
def v995 : W := 0xf8007ffffc0fffe8a5fff6d93ff
def v996 : W := 0xf8007fc3fffffff108d58fffbff
def v997 : W := 0xf8007fc3fc0fffe000d50280050
def v998 : W := 0xf8007fc3fc0fffc000d406c00d4
def v999 : W := 0xf8007fc3fc0ffe6000850450085
def v1000 : W := 0xf8007fc3fc0ffe4000d504400d5
def v1001 : W := 0xf8007fc3fc0fffe0008406d0084
def v1002 : W := 0xf8007fc3fc0fffe0005006d0050
def v1003 : W := 0xf8007fc3fffffe5108848d6ffae
def v1004 : W := 0xf8007fc3fffffd9108508bafb7a
def v1005 : W := 0xf8007fc3fc0fffe000d50440084
def v1006 : W := 0xf8007fc3fffffff108d58ffeff5
def v1007 : W := 0xf8007fff900f33e8a5fff44938c
def v1008 : W := 0xf8007fc3fffffff108d58ffffff
def v1009 : W := 0xf8007fc3fffffff108d58ffffdd
def v1010 : W := 0xf8007fc3fffffff108d58fffeff
def v1011 : W := 0xf8007ffc7c08ffe8a5fff00922a
def v1012 : W := 0xf8007ffffc0fffe8a5fff6d92ff
def v1013 : W := 0xf8007ffffc0ffe48a5aef4493ae
def v1014 : W := 0xf8007ffffc0ffd88a57af28937a
def v1015 : W := 0xf8007ffffc0fffe8a5fff6d93dd
def v1016 : W := 0xffff800003f003e75a000124800
def v1017 : W := 0xffff80007ff0018348000124800
def v1018 : W := 0xffff80006ff003f75a000bb6c00
def v1019 : W := 0xffff80001ff003f75a000d76c00
def v1020 : W := 0xffff80007ff0024518000124800
def v1021 : W := 0xffff8003fff001975a000ba6c00
def v1022 : W := 0xffff80039ff003f65a000c72c00
def v1023 : W := 0xffff80007ff003e75a000574c00
def v1024 : W := 0xffff80007ff003e75a0003b4800
def v1025 : W := 0xffff800383f003f75a000ff6c00
def v1026 : W := 0xffff80007ff003f75a000926c00
def v1027 : W := 0xffff800393f003f75a000d66c00
def v1028 : W := 0xffff8003e3f003f75a000ba6c00
def v1029 : W := 0xffff8003fff0019348000ff6c00
def v1030 : W := 0xffff8003fff0025518000ff6c00
def v1031 : W := 0xffff8003fff003d758000fe6c00
def v1032 : W := 0xffff8003fff002751a000d76c00
def v1033 : W := 0xffff8003fff002575a000d66c00
def v1034 : W := 0xffff8003fff003f75a000ba6800
def v1035 : W := 0xffff8003fff003f518000ff6c00
def v1036 : W := 0xffff8003fff003f348000ff6800
def v1037 : W := 0xffff803c000003ee73085000000
def v1038 : W := 0xffff803c000003e6f62a6000000
def v1039 : W := 0xffff8003fff003f75a000d66c00
def v1040 : W := 0xffff803c000003eed3203000000
def v1041 : W := 0xf8007fc3fc0ffe40008406d00d5
def v1042 : W := 0xffff8ffc000003eef72a7000000
def v1043 : W := 0xffff8ffc00000182e42a6000000
def v1044 : W := 0xffff83fc000003eef7af7000000
def v1045 : W := 0xffff833c000003e672084000000
def v1046 : W := 0xffff8cfc000003eef77b7000000
def v1047 : W := 0xffff8c3c000003e6d2202000000
def v1048 : W := 0xffff8ffc000003e6f67b6000000
def v1049 : W := 0xffff8ffc00000244b42a6000000
def v1050 : W := 0xffff8ffc000003e6f6af6000000
def v1051 : W := 0xfffff03c000003eef7ff7000000
def v1052 : W := 0xfffff33c0000024c318c5000000
def v1053 : W := 0xfffff33c000003eef7ae7000000
def v1054 : W := 0xfffff33c000003ee73dd5000000
def v1055 : W := 0xfffff3fc000003ee778f5000000
def v1056 : W := 0xffffff3c000003eef3fc7000000
def v1057 : W := 0xfffffc3c000003eef77a7000000
def v1058 : W := 0xfffffc3c000003eed3f53000000
def v1059 : W := 0xfffffffc0000018ae5ff7000000
def v1060 : W := 0xfffffffc0000018ef77a7000000
def v1061 : W := 0xfffffffc000003cef5fe7000000
def v1062 : W := 0xfffffffc0000024ef7ae7000000
def v1063 : W := 0xfffffffc0000024cb5ff7000000
def v1064 : W := 0xfffffffc0000026cb7af7000000
def v1065 : W := 0xfffffffc000003ecb5ff7000000
def v1066 : W := 0xfffffffc000003eae5ff7000000
def v1067 : W := 0xfffffffc000fc3eef7ff7000050
def v1068 : W := 0xfffffffc00003feef7ff7000085
def v1069 : W := 0xfffffffc000003eef7ff7290051
def v1070 : W := 0xfffffffc000003eef7ae7000000
def v1071 : W := 0xfffffffc000003eef77a7000000
def v1072 : W := 0xfffffffc000003eef7ff7290000
def v1073 : W := 0xfffffffc000003eef7ff7280050
def v1074 : W := 0xfffffffc000003eef7ff7450400
def v1075 : W := 0xfffffffc000003eef7ff7450085
def v1076 : W := 0xfffffffc000703eef7ff70000d5
def v1077 : W := 0xfffffffc0000cfeef7ff7000022
def v1078 : W := 0xfffffffc0000c3eef7ff7000070
def v1079 : W := 0xfffffffc00003feef7ff700100a
def v1080 : W := 0xfffffffc0000cfeef7ff7000051
def v1081 : W := 0xfffffffc0008ffeef7ff7000000
def v1082 : W := 0xfffffffc000703eef7ff7000184
def v1083 : W := 0xfffffffc000703eef7ff7000150
def v1084 : W := 0xfffffffc000f33eef7ff7000084
def v1085 : W := 0xfffffffc1c0003eef7ff7450000
def v1086 : W := 0xfffffffc100833eef7ff7000000
def v1087 : W := 0xfffffffc0c000feef7ff7010001
def v1088 : W := 0xfffffffc6000c3eef7ff7280050
def v1089 : W := 0xfffffffc1c0fffeef7ff74500d5
def v1090 : W := 0xfffffffc1c003feef7ff7000000
def v1091 : W := 0xfffffffc6c00cfeef7ff7000000
def v1092 : W := 0xfffffffc6c0003eef7ff7290000
def v1093 : W := 0xfffffffc6008c3eef7ff7000000
def v1094 : W := 0xfffffffc000003eed3f53000000
def v1095 : W := 0xfffffffc7c0fffeef7ff70000d5
def v1096 : W := 0xfffffffc7c0003eef7ff7000000
def v1097 : W := 0xfffffffc7c08ffeef7ff7450085
def v1098 : W := 0xfffffffc7c08ffeef7ff7290051
def v1099 : W := 0xffffffff800703eef7ff7440084
def v1100 : W := 0xffffffff800703eef7ff7280050
def v1101 : W := 0xffffffff800003eef7ff76d0000
def v1102 : W := 0xffffffff900fffeef7ff74400d5
def v1103 : W := 0xffffffff900003eef7ff7440000
def v1104 : W := 0xffffffff800fffeef7ff76d00d5
def v1105 : W := 0xffffffff900f33eef7ff76d00d5
def v1106 : W := 0xffffffff9c0f3feef7ff7450085
def v1107 : W := 0xffffffff9c073feef7ff76d00d5
def v1108 : W := 0xffffffffe00003eef7ff7280000
def v1109 : W := 0xffffffffe00fffeef7ff72800d5
def v1110 : W := 0xffffffffe00fc3eef7ff76d00d5
def v1111 : W := 0xfffffffff00ff3eef7ff76c00d4
def v1112 : W := 0xffff8003fff0cff75a000ff6c22
def v1113 : W := 0xffff8003fff003f75a500ff6c50
def v1114 : W := 0xffff8003fff003f75a510ff6c51
def v1115 : W := 0xffff8003fff003f75a510ff6c00
def v1116 : W := 0xffff8003fff03ff75a000ff6c85
def v1117 : W := 0xffff8003fff003f75a850ff6c85
def v1118 : W := 0xffff8003fff003f75a850ff6c00
def v1119 : W := 0xffff8003fff0c3f75a000ff6c70
def v1120 : W := 0xffff8003fff8fff75a000ff6c00
def v1121 : W := 0xffff8003fff703f75a000ff6d50
def v1122 : W := 0xffff8003fff703f75a000ff6cd5
def v1123 : W := 0xffff8003fff0cff75a000ff6c51
def v1124 : W := 0xffff8003fff703f75a000ff6d84
def v1125 : W := 0xffff8003ffffc3f75a000ff6c50
def v1126 : W := 0xffff8003ffff33f75a000ff6c84
def v1127 : W := 0xffff8c03fff0c3f75a500ff6c50
def v1128 : W := 0xffff83c3fff03ff75a000ff6c00
def v1129 : W := 0xffff8303fff833f75a000ff6c00
def v1130 : W := 0xffff80c3fff00ff75a010ff6c01
def v1131 : W := 0xffff83c3fff003f75a850ff6c00
def v1132 : W := 0xffff83c3fffffff75a850ff6cd5
def v1133 : W := 0xffff8cc3fff0cff75a000ff6c00
def v1134 : W := 0xffff8cc3fff003f75a510ff6c00
def v1135 : W := 0xffff8c03fff8c3f75a000ff6c00
def v1136 : W := 0xffff8fc3fff003f75a000ff6c00
def v1137 : W := 0xffff8cc3fffffff75a510ff6cd5
def v1138 : W := 0xfffffffc6c0fffeef7ff72900d5
def v1139 : W := 0xffff8fc3fff8fff75a510ff6c51
def v1140 : W := 0xffff8fc3fffffff75a000ff6cd5
def v1141 : W := 0xffff8fc3fff8fff75a850ff6c85
def v1142 : W := 0xfffff003fff703f75a840ff6c84
def v1143 : W := 0xfffff003fff703f75a500ff6c50
def v1144 : W := 0xfffff003fff003f75ad50ff6c00
def v1145 : W := 0xfffff003fffffff75ad50ff6cd5
def v1146 : W := 0xfffff303fff003f75a840ff6c00
def v1147 : W := 0xfffff303ffff33f75ad50ff6cd5
def v1148 : W := 0xfffff303fffffff75a840ff6cd5
def v1149 : W := 0xfffffc03fff003f75a500ff6c00
def v1150 : W := 0xfffff3c3ffff3ff75a850ff6c85
def v1151 : W := 0xfffff3c3fff73ff75ad50ff6cd5
def v1152 : W := 0xfffffc03fffffff75a500ff6cd5
def v1153 : W := 0xfffffc03ffffc3f75ad50ff6cd5
def v1154 : W := 0xfffffcc3fff7cff75ad50ff6cd5
def v1155 : W := 0xffffff03fffff3f75ad40ff6cd4
def v1156 : W := 0xf8007fc3fc0fffe242d506d00d5
def v1157 : W := 0xf8007fc3fc0fffe240d506d00d5
def v1158 : W := 0xf8007fc3ffffffe108d587fdaff
def v1159 : W := 0xf8007fc3fc0fffe412d506d04d5
def v1160 : W := 0xf8007fc3fc0fffe412d506d00d5
def v1161 : W := 0xf8007fc3ff8ffff100d58fde3f5
def v1162 : W := 0xf8007ffffc0fffe0a4ffe6d92ff
def v1163 : W := 0xf8007ffffc0fffe821ddd6d93dd
def v1164 : W := 0xf80fffc3fc0fffe412d506d00d5
def v1165 : W := 0xf873ffc3fc0fffe242d506d00d5
def v1166 : W := 0xff807fc3fc0fffe652d506d00d5
def v1167 : W := 0xf87fffc3fc0fffe000d506d00d5
def v1168 : W := 0xff8c7fc3fc0fffe410d506d00d5
def v1169 : W := 0xfff07fc3fc0fffe240d506d00d5
def v1170 : W := 0xe7f07c3fe38fc1bbc171bb9e371
def v1171 : W := 0xe7f07c3fe38ffd9bc170bb8f37a
def v1172 : W := 0xe7f07c3fe38fc1bbc371bb8e370
def v1173 : W := 0xe7f07c3fe38fc1bbc370bb9e370
def v1174 : W := 0xf8007ffffc0fffe881f5b6d83f5
def v1175 : W := 0xeff07cffe38fc1bbc171bb8e370
def v1176 : W := 0xe7f07cffe38fcd9bc572bb8e372
def v1177 : W := 0xe7f07c3ff3fff19bc170bb8f378
def v1178 : W := 0xe7f07c3fef8fcd9bc970bbaeb72
def v1179 : W := 0xe7f07c3fef8fcd9bc170bb9e371
def v1180 : W := 0xe7f07c3fffffc19bc970bbaeb70
def v1181 : W := 0xe7f07c3fff8ffd9bc170bb8e370
def v1182 : W := 0xe7f07cffe38fc19bc573bb8e370
def v1183 : W := 0xe7f07cffe38fcd9bc171bb8e371
def v1184 : W := 0xe7f07fffe38ffd9bc170bb8e370
def v1185 : W := 0xe7f3fc3fe38fc19bcd72bbaeb72
def v1186 : W := 0xef807cffef8fcdb801519a9a351
def v1187 : W := 0xeff07c3fef8fc1bbc170bb9e370
def v1188 : W := 0xeff3fc3fef8fc19bc970bbaeb70
def v1189 : W := 0xeff07cffef8fcd9bc170bb8e370
def v1190 : W := 0xeff3fc3fe38fc1bbc370bb8e370
def v1191 : W := 0xeff3fcff838f01bac773b80a300
def v1192 : W := 0xf7fc7c3ff3ffc19bc170bb8e370
def v1193 : W := 0xeff3fcffef8fc1bbcf73bbbeb70
def v1194 : W := 0xeff3fcffef8fcdbbcd73bbbeb73
def v1195 : W := 0xeff3fcfffffffd9bcd72bbafb7a
def v1196 : W := 0xeff3fcffef8fcdbbcf73bbaeb72
def v1197 : W := 0xeff3fcffef8fcdbbcf72bbbeb72
def v1198 : W := 0xf7f07f3ff38ff19bc170bb8e370
def v1199 : W := 0xfff07fffe38fc19bc170bb8e370
def v1200 : W := 0xfff07c3fff8fc19bc170bb8e370
def v1201 : W := 0xfff3ffffff8ffd9bcd72bbaeb72
def v1202 : W := 0xfff07fffff8ffdbbc171bb9e371
def v1203 : W := 0xfffffc3fe38fc19bc170bb8e370
def v1204 : W := 0xeff3fcffe38fc19bc572bb8e370
def v1205 : W := 0xdf8c73ff93ff327c318ddc4b78c
def v1206 : W := 0xd78c733f93fffe5c318cdc4b7ae
def v1207 : W := 0xfffffc3ffffffd9bc970bbafb7a
def v1208 : W := 0xfffffc3fffffc1bbcb70bbbeb70
def v1209 : W := 0xfffffcffffffcd9bcd72bbaeb72
def v1210 : W := 0xd78c733f93ff327c338cdc5b78c
def v1211 : W := 0xd78c733f93ff327c318ddc5b78d
def v1212 : W := 0xd78c733f93ff327c338ddc4b78c
def v1213 : W := 0xd78c73ff93ff3e5c358edc4b78e
def v1214 : W := 0xd78c73ff93ff325c358fdc4b78c
def v1215 : W := 0xd78c733ffffffe5c318cdc4b78c
def v1216 : W := 0xd78c733f9fff3e5c318cdc5b78d
def v1217 : W := 0xd78c73ff93ff3e5c318ddc4b78d
def v1218 : W := 0xd80073c39c0f3e6000850450085
def v1219 : W := 0xd78c7fff93fffe5c318cdc4b78c
def v1220 : W := 0xdf8c733f9fff327c318cdc5b78c
def v1221 : W := 0xdf8ff3ff93ff325c358edc4b78c
def v1222 : W := 0xdf8c73ff9fff3e5c318cdc4b78c
def v1223 : W := 0xdf8ff33f93ff327c338cdc4b78c
def v1224 : W := 0xdf8ff3fc0000026c378f5000000
def v1225 : W := 0xfffff33f93ff325c318cdc4b78c
def v1226 : W := 0xff8c733fffff325c318cdc4b78c
def v1227 : W := 0xff8c7fff93ff325c318cdc4b78c
def v1228 : W := 0xff8c7ffffffffe7c318ddc5b78d
def v1229 : W := 0xf87ffffffffffc01ac2ae12da2a
def v1230 : W := 0xf78c7f3ff3fff25c318cdc4b78c
def v1231 : W := 0xe7f07c3fef8fc19bc970bbbeb70
def v1232 : W := 0x1a242000290000
def v1233 : W := 0x1a000510290051
def v1234 : W := 0x18240500280050
def v1235 : W := 0x1a242510000000
def v1236 : W := 0xffc00000000000d5
def v1237 : W := 0x26412000450400
def v1238 : W := 0x26000850450085
def v1239 : W := 0x26412850000000
def v1240 : W := 0xfc00000008008370
def v1241 : W := 0x6c00cc0000000290051
def v1242 : W := 0x1c003c0000000450085
def v1243 : W := 0x6000c00100000384070
def v1244 : W := 0x1c703c000800002180a
def v1245 : W := 0x1c70000008000470c00
def v1246 : W := 0x6388c0010000810c220
def v1247 : W := 0x7ff0000108000124800
def v1248 : W := 0x7c08fc0000000000000
def v1249 : W := 0x380070000000006d00d5
def v1250 : W := 0x38000001000000ed2400
def v1251 : W := 0x38007001000000c42584
def v1252 : W := 0x38007001000000a82150
def v1253 : W := 0x3900f300000000440084
def v1254 : W := 0x3e380001100000b86000
def v1255 : W := 0x3e00fc00000000280050
def v1256 : W := 0x3ff8ffc1100008fde3f5
def v1257 : W := 0x3fffffc01080087fdaff
def v1258 : W := 0x3c000003c0000850000085
def v1259 : W := 0x3c000000000248f4000000
def v1260 : W := 0x33c000830002008c009208
def v1261 : W := 0xc000000c00080702000070
def v1262 : W := 0x3c000003c00240a400100a
def v1263 : W := 0xfc00008fc0000000000000
def v1264 : W := 0xcc00000cc0000510000051
def v1265 : W := 0xcc00000000084732000000
def v1266 : W := 0xcc00000cc0084222000022
def v1267 : W := 0xffc00000000a42a6000000
def v1268 : W := 0xffc7ff8fc01ac2ae12da2a
def v1269 : W := 0xc3c0008c0008020a008220
def v1270 : W := 0x733c00000008218c5000000
def v1271 : W := 0x70000007000801501000150
def v1272 : W := 0x70000007000000d500000d5
def v1273 : W := 0x70000007000801841000184
def v1274 : W := 0x7300000f300000840000084
def v1275 : W := 0x7c3c0000000881703000000
def v1276 : W := 0x7c00000fc00000500000050
def v1277 : W := 0x7f3c000ff008a1fcf0093fc
def v1278 : W := 0x7c3fe38fc0198170bb8e370
def v1279 : W := 0x7ffc000ffc0881f5b0083f5
def v1280 : W := 0x7ffc000ffc00a4ffe0092ff
def v1281 : W := 0x7ffc000fc008a5fff008370
def v1282 : W := 0x7ffc000ffc0821ddd0093dd
def v1283 : W := 0xf8000007000002c0a402180a
def v1284 : W := 0x70003c038000018020a10c220
def v1285 : W := 0x70000000000003c0202104020
def v1286 : W := 0x7f803c7ff8fc01ac2ae12da2a
def v1287 : W := 0x7f8ffc03f8fc01ac2ae12da2a
def v1288 : W := 0x78000000000001c11001802500
def v1289 : W := 0x78000000000001a41001802100
def v1290 : W := 0x7f07c3c038fc01bc170b90e370
def v1291 : W := 0x7f0003fe38fc01bc120bb8e370
def v1292 : W := 0x70000000000801d51000000
def v1293 : W := 0x80380c00000002006030000000
def v1294 : W := 0x80000c00c000c2000010010001
def v1295 : W := 0x100003001008300000000000000
def v1296 : W := 0x100c033c0000000020084000000
def v1297 : W := 0x100c033c7ff8fc012808c12da2a
def v1298 : W := 0x107f833c13f83001ac2ae12da2a
def v1299 : W := 0x180003c00000026000850000000
def v1300 : W := 0x180000001c00026000000450000
def v1301 : W := 0x180003c01c003c0000000000000
def v1302 : W := 0x180f80001c70000008000020800
def v1303 : W := 0x180f80000000026412000000000
def v1304 : W := 0x180f8003fff002751a000ff6c00
def v1305 : W := 0x180f83c000000000240a4000000
def v1306 : W := 0x180f83c01c7002643e8f4470c00
def v1307 : W := 0x180f83fc1ff83c002c0ac029a0a
def v1308 : W := 0x180f83c01c703e643e0a4471c0a
def v1309 : W := 0x180f83c01c703e602c8f447188f
def v1310 : W := 0x180f83c01c703e643e8f402180a
def v1311 : W := 0x187f83fc1ff03c01ac2ae12da2a
def v1312 : W := 0x180ffffc0000026cb7ff7000000
def v1313 : W := 0x180f8ffc1c78fc00ac2ae029a2a
def v1314 : W := 0x207000006380000100000104000
def v1315 : W := 0x20000c006000c18000500280050
def v1316 : W := 0x207000006000018340000384000
def v1317 : W := 0x20000c006008c00000000000000
def v1318 : W := 0x20700c006000c00180202104020
def v1319 : W := 0x20700c0000000182c0702000000
def v1320 : W := 0x20700c3c0000000080202000000
def v1321 : W := 0x20700c3fe38fc0118020ab8e370
def v1322 : W := 0x20700c3c6388c183c070a38c270
def v1323 : W := 0x20707c3c638fc0098170b10c370
def v1324 : W := 0x20707c3c600fc18bc170b38c370
def v1325 : W := 0x20700ffc6388fc01a42ae10d22a
def v1326 : W := 0x27f00c3c6380c19bc170bb8e370
def v1327 : W := 0x207f8c3c63f8c001ac2ae12da2a
def v1328 : W := 0x28000cc0000001a000510000000
def v1329 : W := 0x280000006c0001a000000290000
def v1330 : W := 0x28000cc06c00cc0000000000000
def v1331 : W := 0x28738000000001a242000000000
def v1332 : W := 0x28738003fff001b34a000ff6c00
def v1333 : W := 0x28738cc00000000084222000000
def v1334 : W := 0x27f00c3c6388c01bc120b90e320
def v1335 : W := 0x28738cc07ff8fc018c22a12da2a
def v1336 : W := 0x287f8cfc6ff0cc01ac2ae12da2a
def v1337 : W := 0x2873fffc000001aae7ff7000000
def v1338 : W := 0x38000fc00000000000000000000
def v1339 : W := 0x380000007c00000000000000000
def v1340 : W := 0x387f80000000000000000000000
def v1341 : W := 0x387f833c7ff830012808c12da08
def v1342 : W := 0x387f80007ff8fc010800812da2a
def v1343 : W := 0x387f80007ff001a34a0003b4800
def v1344 : W := 0x387f803c7ff00001ac2ae12da2a
def v1345 : W := 0x387f8003fff0001108000ff6c00
def v1346 : W := 0x387f8cc07ff0cc018c222124822
def v1347 : W := 0x387f8ffc00000264b6af6000000
def v1348 : W := 0x387f8ffc000001a2e67b6000000
def v1349 : W := 0x387f8ffc03f00001ac2ae12da2a
def v1350 : W := 0x387f8ffc0008fc00a42ae00922a
def v1351 : W := 0x387f8ffc6388c001a42ae10c220
def v1352 : W := 0x387f8ffc1c703c00ac2a602180a
def v1353 : W := 0x387f8ffc7ff8fe61acafe57daaf
def v1354 : W := 0x387f8ffc7ff8fda3ee2ae3bda2a
def v1355 : W := 0x387f8ffc7ff8fda1ac7be3bda7b
def v1356 : W := 0x387f8ffc7ff8fda3ee7be12da2a
def v1357 : W := 0x387f8ffc7ff8fe65beafe12da2a
def v1358 : W := 0x387f8ffc7ff8fe65be2ae57de2a
def v1359 : W := 0x387f8ffffffffc01ac2ae7fdaff
def v1360 : W := 0x387ffffc00000008a5ff7000000
def v1361 : W := 0x387ffffc7ffffc01acffe12daff
def v1362 : W := 0xc00070038007024000840440084
def v1363 : W := 0xc0000003800003e0000006d0000
def v1364 : W := 0xc00070038007018000500280050
def v1365 : W := 0xc0007000000003e000d50000000
def v1366 : W := 0xc78000038000025410000c42400
def v1367 : W := 0xc78000038000019240000a82000
def v1368 : W := 0xc7800000000003e652000000000
def v1369 : W := 0xc78070000000024c11841000000
def v1370 : W := 0xc78070000000018a41501000000
def v1371 : W := 0xc7800003fff003f75a000ff6c00
def v1372 : W := 0xc7807003800003fe53d51ed2400
def v1373 : W := 0xc7807003800703de51d41ec25d4
def v1374 : W := 0xc7807003800703fe53841ed2584
def v1375 : W := 0xc7807003800703fa41d51ed21d5
def v1376 : W := 0xc7807003800703fe53501ed2550
def v1377 : W := 0xc7807003800703fc11d51ed25d5
def v1378 : W := 0xc7807003800703fe53d51c42584
def v1379 : W := 0xc7807003800703fe53d51a82150
def v1380 : W := 0xc7807003e38fc19b41509b8e370
def v1381 : W := 0xc7807ffc000003eef7ff7000000
def v1382 : W := 0xc780733f800f325c318cdc4b78c
def v1383 : W := 0xd00000039000024000000440000
def v1384 : W := 0xd00073000000024000840000000
def v1385 : W := 0xd78c00000000024410000000000
def v1386 : W := 0xd0007303900f33e000d506d00d5
def v1387 : W := 0xd7807303900f325c11841c42584
def v1388 : W := 0xd78c0003fff0025518000ff6c00
def v1389 : W := 0xd78c733c000f324c318cd00938c
def v1390 : W := 0xd78c733c000003ee73dd5000000
def v1391 : W := 0xd78c733f8007025c318c5c42584
def v1392 : W := 0xd78c7ffc0000024cb5ff7000000
def v1393 : W := 0xdf8f80039ff002741a000c72c00
def v1394 : W := 0xdf8f80039c7003f65a000ef2c00
def v1395 : W := 0xdf8ff3c0000003ee77df5000000
def v1396 : W := 0xe0000003e000018000000280000
def v1397 : W := 0xe0007c000000018000500000000
def v1398 : W := 0xe0007c03e00fc3e000d506d00d5
def v1399 : W := 0xe7f000000000018240000000000
def v1400 : W := 0xe0707c3fe38fc1818070a38c270
def v1401 : W := 0xe0707c03e00fc183c0702384070
def v1402 : W := 0xe7807c03e00fc19a41501a82150
def v1403 : W := 0xe7f00c3fe388c193c020ab8e220
def v1404 : W := 0xe7f00003fff0019348000ff6c00
def v1405 : W := 0xe7f00003e38fc19340008b8e370
def v1406 : W := 0xe7f00003e38003f752000fd6400
def v1407 : W := 0xe7f00c03e380c193c0702b86070
def v1408 : W := 0xe7f0003fe380019bc120bb8e320
def v1409 : W := 0xe7f07003e387019b41501b86150
def v1410 : W := 0xe7f07c03e007c19bc1703b86170
def v1411 : W := 0xd80073c39c073fe000d506d00d5
def v1412 : W := 0xe7f07c3c0380019bc170b90e320
def v1413 : W := 0xe7f07c3c000fc18ac170b008370
def v1414 : W := 0xe7f07c3c000003eed3f53000000
def v1415 : W := 0xe7f07c3c6388c18bc170b10c220
def v1416 : W := 0xe7f07c3c6000c18bc1703384070
def v1417 : W := 0xe7f07f3fe38ff19be1fcfb8f3fc
def v1418 : W := 0xe7f07c3fe38fc3ffd370bfde770
def v1419 : W := 0xe7f07c3fe38fc3fbc1f5bfde3f5
def v1420 : W := 0xe7f07c3fe38fc3dfd1f4bfce7f4
def v1421 : W := 0xe7f07c3fff8ffd9bc170bfde3f5
def v1422 : W := 0xe7f07c3fe38fc3ffd3f5bb8e370
def v1423 : W := 0xe7f07fffe38ffd9bc1f5bb8e3f5
def v1424 : W := 0xe7f07fffe38fc19be5fffb8e370
def v1425 : W := 0xe7f07ffc0000018ae5ff7000000
def v1426 : W := 0xe7f07c3fe380019bc1703b86000
def v1427 : W := 0xeff3fcc0000003eed7f73000000
def v1428 : W := 0xf0007f03f00ff3c000d406c00d4
def v1429 : W := 0xf7fc7f3fe38fc3dff1fcfb8e370
def v1430 : W := 0xf7f07f3ff38ff3dbc1f4bfce3f4
def v1431 : W := 0xf7fc7f3c000003cef1fc7000000
def v1432 : W := 0xf8000000000003e000000000000
def v1433 : W := 0xf80fffc0000003e436df4000000
def v1434 : W := 0xf80f8003fc7003e41a0006f0c00
def v1435 : W := 0xf87ffffc000003e0a4ff6000000
def v1436 : W := 0xf8707fffff8fffe180f5a7dc2f5
def v1437 : W := 0xf80fffc3fc7fffe02cdf46f18df
def v1438 : W := 0xf8707fc3fc0fffe3c0f527d40f5
def v1439 : W := 0xf873ffc0000003e2c6f72000000
def v1440 : W := 0xf87f8003fff003e1080007f4800
def v1441 : W := 0xf87f8ffffff8ffe1ac2ae7fda2a
def v1442 : W := 0xf87ffffc7ff8ffe1acffe12da2a
def v1443 : W := 0xff807fc0000003ee53d51000000
def v1444 : W := 0xff800003fc0003f652000ed2400
def v1445 : W := 0xfff00003ff8003f340000fd6000
def v1446 : W := 0xff807fc3fc0ffffc11d51ed25d5
def v1447 : W := 0xff8c7ffc000003ec31dd5000000
def v1448 : W := 0xfff07ffc000003eac1f53000000
def v1449 : W := 0xfff07c3fff8fc3fbc170bfde370
def v1450 : W := 0xfff07fffe38fc3fbc1f5bb8e370
def v1451 : W := 0xffff80001c7003e65a000470c00
def v1452 : W := 0xffff8003800003f652000ed2400
def v1453 : W := 0xffff8003e38003f752000b86000
def v1454 : W := 0xff807fc3fc0ffffa41d51ed21d5
def v1455 : W := 0xffff83c0000003e6768f4000000
def v1456 : W := 0xffff803ffff003f7fe2aefffe2a
def v1457 : W := 0xffff803ffff003ffdb20bffef20
def v1458 : W := 0xffff803ffff003ff7b08dffff08
def v1459 : W := 0xffff833ffff833f77a08cfffe08
def v1460 : W := 0xffff8cc3fff003f7de732ff6c00
def v1461 : W := 0xffff83c3fff003f77e8f4ff6c00
def v1462 : W := 0xffff83c3fff03ff77e0a4ff7c0a
def v1463 : W := 0xffff8cc0000003e6d6732000000
def v1464 : W := 0xffff8c3ffff8c3f7da20affee20
def v1465 : W := 0xffff8cc3fff0cff7de222ff6c22
def v1466 : W := 0xfffff000000003ee53d51000000
def v1467 : W := 0xfffff003fff703ff5b501ff6d50
def v1468 : W := 0xfffff003fff003ff5bd51ff6c00
def v1469 : W := 0xfffff003fff703ff5b841ff6d84
def v1470 : W := 0xffffff3ffffff3fffbfcffffffc
def v1471 : W := 0xfffffffc000fc3eef7fff008370
def v1472 : W := 0xfffffffc038003fff7fff90e320
def v1473 : W := 0xfffffffc1c703feeffff702180a
def v1474 : W := 0xfffffffc1c7003eeffff7470c00
def v1475 : W := 0xfffffffc6388c3eff7fff10c220
def v1476 : W := 0xfffffffc6000c3eff7ff7384070
def v1477 : W := 0xffffffff800003fef7ff7ed2400
def v1478 : W := 0xffffffff800703fef7ff7c42584
def v1479 : W := 0xfffffffc03f003effffff12da2a
def v1480 : W := 0xffffffffffffc3fffffffffef70
def v1481 : W := 0xffffffffe38003fff7ff7b86000
def v1482 : W := 0xffffffffffff33fffffffffff8c
def v1483 : W := 0xfffffffffff8ffffffffffffe2a
def v1484 : W := 0xfffffffffffffffbedffffffbff
def v1485 : W := 0xffffffffffffffdffdfeffefffe
def v1486 : W := 0xfffffffffffffffdbdfffffffff
def v1487 : W := 0xffffffffffffffffff7afffff7a
def v1488 : W := 0xfffffffffffffffffffffbafb7a
def v1489 : W := 0xfffffffffffffffffffffd6ffae
def v1490 : W := 0xffffffffffffffffffaefffffae

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 108, Nat.testBit (3941264000 * 2 ^ 32 + 3934841344) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_2 : BinaryTree (List W) := (.node [v6,v7,v8] (.node [v9,v0,v8] .nil .nil) (.node [v0,v7,v10] .nil .nil))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_2 : everyKey (rowOK 1 tree_1) tree_2 = true := by decide +kernel
theorem closed_2 : Closed 2 tree_2 := closed_next 1 (by decide) tree_2 tree_1 closed_1 ok_tree_2
def tree_3l : BinaryTree (List W) := (.node [v11,v1,v2,v12] (.node [v13,v1,v14,v15] (.node [v16,v2,v17,v15] (.node [v18,v0,v19,v4] (.node [v20,v21,v0,v8] .nil .nil) (.node [v22,v23,v0,v8] .nil .nil)) (.node [v24,v0,v1,v8] (.node [v16,v2,v8,v25] .nil .nil) (.node [v26,v0,v1,v15] .nil .nil))) (.node [v9,v0,v3,v4] (.node [v27,v0,v2,v15] (.node [v28,v0,v2,v8] .nil .nil) (.node [v29,v0,v8,v15] .nil .nil)) (.node [v11,v1,v30,v15] (.node [v11,v31,v2,v15] .nil .nil) .nil))) (.node [v32,v1,v33,v15] (.node [v6,v34,v8,v15] (.node [v35,v1,v2,v36] (.node [v35,v37,v2,v8] .nil .nil) (.node [v6,v7,v3,v4] .nil .nil)) (.node [v6,v1,v38,v8] (.node [v6,v39,v2,v8] .nil .nil) (.node [v40,v41,v2,v15] .nil .nil))) (.node [v0,v7,v8,v42] (.node [v0,v7,v3,v43] (.node [v44,v1,v2,v45] .nil .nil) (.node [v0,v7,v3,v46] .nil .nil)) (.node [v0,v34,v47,v15] (.node [v0,v34,v48,v45] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3l : everyKey (rowOK 2 tree_2) tree_3l = true := by decide +kernel
def tree_3r : BinaryTree (List W) := (.node [v0,v1,v38,v10] (.node [v0,v49,v8,v15] (.node [v0,v50,v8,v15] (.node [v0,v34,v10,v15] (.node [v0,v34,v51,v5] .nil .nil) (.node [v0,v34,v8,v52] .nil .nil)) (.node [v0,v19,v53,v15] (.node [v0,v54,v8,v15] .nil .nil) (.node [v0,v19,v8,v15] .nil .nil))) (.node [v0,v55,v2,v45] (.node [v0,v41,v2,v56] (.node [v0,v57,v8,v15] .nil .nil) (.node [v0,v39,v2,v10] .nil .nil)) (.node [v0,v58,v2,v45] (.node [v0,v59,v8,v15] .nil .nil) .nil))) (.node [v0,v60,v38,v8] (.node [v0,v1,v61,v8] (.node [v0,v1,v62,v8] (.node [v0,v1,v63,v8] .nil .nil) (.node [v0,v1,v64,v8] .nil .nil)) (.node [v0,v1,v8,v65] (.node [v0,v1,v66,v8] .nil .nil) .nil)) (.node [v67,v1,v2,v15] (.node [v68,v49,v3,v4] (.node [v69,v57,v3,v5] .nil .nil) (.node [v70,v1,v2,v8] .nil .nil)) (.node [v2,v71,v8,v15] (.node [v1,v72,v8,v15] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3r : everyKey (rowOK 2 tree_2) tree_3r = true := by decide +kernel
def tree_3 : BinaryTree (List W) := .node [v0,v34,v45,v73] tree_3l tree_3r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by
  change (_ && everyKey _ tree_3l && everyKey _ tree_3r) = true
  rw [ok_tree_3l, ok_tree_3r]
  decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4llll : BinaryTree (List W) := (.node [v74,v0,v34,v3,v43] (.node [v75,v0,v1,v2,v8] (.node [v76,v77,v1,v2,v8] (.node [v78,v79,v0,v1,v8] (.node [v80,v0,v1,v2,v45] (.node [v81,v0,v1,v2,v45] .nil .nil) .nil) (.node [v76,v0,v1,v38,v8] .nil .nil)) (.node [v20,v0,v34,v8,v15] (.node [v20,v21,v0,v3,v4] (.node [v20,v23,v0,v2,v8] .nil .nil) .nil) (.node [v82,v0,v1,v38,v8] .nil .nil))) (.node [v83,v84,v0,v1,v2] (.node [v85,v0,v1,v2,v8] (.node [v86,v0,v1,v2,v8] (.node [v86,v84,v0,v1,v2] .nil .nil) .nil) (.node [v87,v0,v1,v2,v8] .nil .nil)) (.node [v88,v89,v49,v3,v4] (.node [v83,v0,v1,v2,v8] .nil .nil) (.node [v74,v90,v0,v3,v4] .nil .nil)))) (.node [v91,v0,v34,v3,v4] (.node [v92,v0,v34,v8,v15] (.node [v92,v0,v34,v3,v43] (.node [v92,v21,v0,v3,v4] (.node [v92,v90,v0,v3,v4] .nil .nil) .nil) (.node [v92,v0,v34,v4,v45] .nil .nil)) (.node [v93,v0,v34,v3,v4] (.node [v94,v0,v34,v3,v43] (.node [v92,v0,v95,v3,v4] .nil .nil) .nil) (.node [v96,v0,v34,v3,v4] .nil .nil))) (.node [v97,v98,v0,v1,v3] (.node [v99,v100,v0,v2,v3] (.node [v101,v69,v1,v2,v3] (.node [v102,v0,v34,v3,v4] .nil .nil) .nil) (.node [v103,v0,v57,v3,v4] .nil .nil)) (.node [v104,v0,v105,v3,v4] (.node [v104,v0,v49,v3,v4] .nil .nil) (.node [v104,v1,v72,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llll : everyKey (rowOK 3 tree_3) tree_4llll = true := by decide +kernel
def tree_4lllr : BinaryTree (List W) := (.node [v106,v0,v1,v2,v3] (.node [v107,v0,v1,v2,v3] (.node [v108,v0,v1,v2,v15] (.node [v109,v110,v0,v1,v15] (.node [v111,v112,v0,v2,v15] (.node [v113,v114,v1,v2,v15] .nil .nil) .nil) (.node [v115,v0,v1,v2,v15] .nil .nil)) (.node [v116,v0,v1,v2,v45] (.node [v116,v0,v1,v2,v3] (.node [v84,v0,v1,v2,v15] .nil .nil) .nil) (.node [v117,v0,v1,v2,v3] .nil .nil))) (.node [v118,v119,v0,v2,v3] (.node [v120,v121,v0,v1,v2] (.node [v122,v0,v1,v61,v4] (.node [v122,v0,v19,v4,v15] .nil .nil) .nil) (.node [v123,v68,v1,v2,v3] .nil .nil)) (.node [v124,v2,v71,v3,v5] (.node [v125,v1,v72,v3,v5] .nil .nil) (.node [v126,v0,v1,v2,v3] .nil .nil)))) (.node [v127,v18,v0,v1,v2] (.node [v128,v0,v1,v2,v3] (.node [v121,v0,v1,v2,v3] (.node [v121,v0,v34,v1,v3] (.node [v121,v129,v0,v1,v3] .nil .nil) .nil) (.node [v121,v0,v1,v2,v45] .nil .nil)) (.node [v130,v0,v131,v4,v5] (.node [v130,v0,v34,v8,v15] (.node [v130,v132,v0,v4,v5] .nil .nil) .nil) (.node [v133,v0,v34,v3,v5] .nil .nil))) (.node [v127,v29,v0,v3,v5] (.node [v127,v119,v0,v2,v3] (.node [v127,v134,v0,v1,v5] (.node [v127,v135,v0,v1,v3] .nil .nil) .nil) (.node [v127,v136,v0,v2,v5] .nil .nil)) (.node [v127,v0,v34,v137,v5] (.node [v127,v0,v34,v3,v138] .nil .nil) (.node [v127,v0,v34,v139,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lllr : everyKey (rowOK 3 tree_3) tree_4lllr = true := by decide +kernel
def tree_4lll : BinaryTree (List W) := .node [v140,v2,v71,v3,v4] tree_4llll tree_4lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by
  change (_ && everyKey _ tree_4llll && everyKey _ tree_4lllr) = true
  rw [ok_tree_4llll, ok_tree_4lllr]
  decide +kernel
def tree_4llrl : BinaryTree (List W) := (.node [v141,v0,v34,v3,v43] (.node [v127,v2,v71,v3,v5] (.node [v127,v0,v57,v3,v5] (.node [v127,v0,v49,v3,v5] (.node [v127,v0,v19,v3,v15] (.node [v127,v0,v19,v3,v5] .nil .nil) .nil) (.node [v127,v0,v142,v3,v5] .nil .nil)) (.node [v127,v68,v1,v2,v3] (.node [v127,v143,v1,v2,v5] (.node [v127,v0,v1,v61,v3] .nil .nil) .nil) (.node [v127,v1,v72,v3,v5] .nil .nil))) (.node [v141,v100,v0,v2,v3] (.node [v141,v98,v0,v1,v3] (.node [v141,v144,v0,v1,v2] (.node [v145,v18,v0,v1,v2] .nil .nil) .nil) (.node [v141,v134,v0,v1,v4] .nil .nil)) (.node [v141,v29,v0,v3,v4] (.node [v141,v136,v0,v2,v4] .nil .nil) (.node [v141,v0,v34,v146,v3] .nil .nil)))) (.node [v147,v0,v34,v3,v4] (.node [v141,v0,v57,v3,v4] (.node [v141,v0,v49,v3,v4] (.node [v141,v0,v19,v4,v15] (.node [v141,v0,v19,v3,v4] .nil .nil) .nil) (.node [v141,v0,v148,v3,v4] .nil .nil)) (.node [v141,v1,v72,v3,v4] (.node [v141,v69,v1,v2,v3] (.node [v141,v143,v1,v2,v4] .nil .nil) .nil) (.node [v141,v2,v71,v3,v4] .nil .nil))) (.node [v18,v129,v0,v1,v4] (.node [v149,v0,v34,v4,v15] (.node [v150,v2,v71,v4,v5] (.node [v151,v1,v72,v4,v5] .nil .nil) .nil) (.node [v152,v0,v1,v2,v45] .nil .nil)) (.node [v18,v0,v34,v1,v4] (.node [v18,v79,v0,v1,v4] .nil .nil) (.node [v18,v0,v1,v38,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llrl : everyKey (rowOK 3 tree_3) tree_4llrl = true := by decide +kernel
def tree_4llrr : BinaryTree (List W) := (.node [v129,v0,v1,v61,v8] (.node [v144,v0,v1,v2,v153] (.node [v144,v154,v0,v1,v2] (.node [v18,v0,v1,v2,v53] (.node [v18,v0,v1,v2,v155] (.node [v18,v0,v1,v2,v4] .nil .nil) .nil) (.node [v18,v0,v1,v2,v8] .nil .nil)) (.node [v144,v0,v1,v2,v156] (.node [v144,v0,v34,v1,v5] (.node [v144,v129,v0,v1,v5] .nil .nil) .nil) (.node [v144,v0,v1,v2,v5] .nil .nil))) (.node [v129,v119,v0,v3,v4] (.node [v157,v0,v1,v8,v15] (.node [v144,v0,v1,v2,v15] (.node [v144,v0,v1,v2,v158] .nil .nil) .nil) (.node [v129,v159,v0,v8,v15] .nil .nil)) (.node [v129,v136,v0,v4,v5] (.node [v129,v100,v0,v3,v5] .nil .nil) (.node [v129,v0,v34,v8,v15] .nil .nil)))) (.node [v129,v69,v1,v3,v5] (.node [v129,v0,v1,v8,v158] (.node [v129,v0,v1,v53,v15] (.node [v129,v0,v1,v45,v160] (.node [v129,v0,v1,v161,v8] .nil .nil) .nil) (.node [v129,v0,v1,v8,v162] .nil .nil)) (.node [v129,v0,v1,v8,v52] (.node [v129,v0,v1,v8,v15] .nil .nil) (.node [v129,v143,v1,v4,v5] .nil .nil))) (.node [v16,v0,v34,v8,v15] (.node [v22,v23,v0,v3,v4] (.node [v129,v71,v3,v4,v5] (.node [v129,v68,v1,v3,v4] .nil .nil) .nil) (.node [v22,v0,v1,v8,v15] .nil .nil)) (.node [v16,v2,v163,v4,v164] (.node [v16,v2,v163,v165,v5] .nil .nil) (.node [v16,v2,v3,v4,v25] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llrr : everyKey (rowOK 3 tree_3) tree_4llrr = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := .node [v18,v0,v1,v2,v166] tree_4llrl tree_4llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by
  change (_ && everyKey _ tree_4llrl && everyKey _ tree_4llrr) = true
  rw [ok_tree_4llrl, ok_tree_4llrr]
  decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v127,v0,v50,v3,v5] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrll : BinaryTree (List W) := (.node [v167,v0,v1,v8,v15] (.node [v79,v0,v19,v8,v15] (.node [v168,v0,v1,v8,v15] (.node [v169,v0,v34,v3,v4] (.node [v16,v170,v3,v4,v5] (.node [v16,v2,v8,v15,v171] .nil .nil) .nil) (.node [v168,v136,v0,v4,v5] .nil .nil)) (.node [v172,v119,v0,v3,v4] (.node [v173,v0,v1,v8,v15] (.node [v173,v100,v0,v3,v5] .nil .nil) .nil) (.node [v172,v0,v1,v8,v15] .nil .nil))) (.node [v174,v175,v1,v8,v15] (.node [v79,v0,v1,v8,v15] (.node [v79,v0,v1,v53,v15] (.node [v79,v0,v1,v38,v8] .nil .nil) .nil) (.node [v79,v0,v60,v8,v15] .nil .nil)) (.node [v176,v71,v3,v4,v5] (.node [v176,v0,v1,v8,v15] .nil .nil) (.node [v177,v0,v1,v8,v15] .nil .nil)))) (.node [v98,v178,v0,v3,v5] (.node [v135,v0,v105,v3,v4] (.node [v179,v0,v1,v8,v15] (.node [v180,v0,v1,v8,v15] (.node [v181,v0,v1,v8,v15] .nil .nil) .nil) (.node [v24,v0,v1,v3,v4] .nil .nil)) (.node [v135,v0,v182,v3,v4] (.node [v135,v0,v1,v3,v8] (.node [v135,v0,v1,v3,v4] .nil .nil) .nil) (.node [v26,v0,v1,v3,v5] .nil .nil))) (.node [v134,v183,v0,v1,v5] (.node [v98,v0,v1,v3,v5] (.node [v98,v0,v1,v3,v184] (.node [v98,v0,v185,v3,v5] .nil .nil) .nil) (.node [v98,v0,v1,v3,v15] .nil .nil)) (.node [v134,v0,v186,v4,v5] (.node [v134,v187,v0,v1,v4] .nil .nil) (.node [v134,v0,v1,v188,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrll : everyKey (rowOK 3 tree_3) tree_4lrll = true := by decide +kernel
def tree_4lrlr : BinaryTree (List W) := (.node [v112,v0,v34,v8,v15] (.node [v13,v1,v3,v14,v5] (.node [v134,v0,v1,v189,v5] (.node [v134,v0,v1,v4,v190] (.node [v134,v0,v1,v4,v191] (.node [v134,v0,v1,v4,v5] .nil .nil) .nil) (.node [v134,v0,v1,v4,v15] .nil .nil)) (.node [v134,v0,v192,v4,v5] (.node [v134,v0,v1,v8,v5] (.node [v134,v0,v1,v193,v5] .nil .nil) .nil) (.node [v13,v1,v194,v195,v5] .nil .nil))) (.node [v196,v197,v2,v8,v15] (.node [v178,v0,v2,v8,v15] (.node [v198,v0,v34,v8,v15] (.node [v13,v1,v8,v15,v199] .nil .nil) .nil) (.node [v196,v0,v34,v8,v15] .nil .nil)) (.node [v200,v72,v3,v4,v5] (.node [v200,v0,v2,v8,v15] .nil .nil) (.node [v23,v0,v1,v38,v8] .nil .nil)))) (.node [v119,v0,v2,v3,v4] (.node [v119,v0,v34,v3,v4] (.node [v201,v0,v2,v8,v15] (.node [v202,v0,v2,v8,v15] (.node [v203,v0,v2,v8,v15] .nil .nil) .nil) (.node [v28,v0,v2,v3,v4] .nil .nil)) (.node [v119,v0,v204,v3,v4] (.node [v119,v0,v205,v3,v4] .nil .nil) (.node [v119,v0,v2,v3,v43] .nil .nil))) (.node [v206,v1,v3,v4,v5] (.node [v27,v0,v2,v3,v5] (.node [v119,v0,v207,v3,v4] (.node [v119,v0,v2,v3,v8] .nil .nil) .nil) (.node [v208,v209,v3,v4,v5] .nil .nil)) (.node [v100,v0,v210,v3,v5] (.node [v100,v0,v34,v3,v5] .nil .nil) (.node [v100,v0,v211,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrlr : everyKey (rowOK 3 tree_3) tree_4lrlr = true := by decide +kernel
def tree_4lrl : BinaryTree (List W) := .node [v134,v0,v1,v212,v4] tree_4lrll tree_4lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by
  change (_ && everyKey _ tree_4lrll && everyKey _ tree_4lrlr) = true
  rw [ok_tree_4lrll, ok_tree_4lrlr]
  decide +kernel
def tree_4lrrl : BinaryTree (List W) := (.node [v29,v0,v213,v3,v4] (.node [v136,v0,v214,v4,v5] (.node [v136,v215,v0,v2,v4] (.node [v100,v0,v216,v3,v5] (.node [v100,v0,v2,v3,v15] (.node [v100,v0,v2,v3,v5] .nil .nil) .nil) (.node [v136,v217,v0,v2,v5] .nil .nil)) (.node [v136,v0,v218,v2,v5] (.node [v136,v0,v219,v4,v5] (.node [v136,v0,v34,v4,v5] .nil .nil) .nil) (.node [v136,v0,v220,v2,v4] .nil .nil))) (.node [v136,v0,v2,v221,v5] (.node [v136,v0,v2,v4,v222] (.node [v136,v0,v2,v4,v223] (.node [v136,v0,v2,v4,v5] .nil .nil) .nil) (.node [v136,v0,v2,v4,v15] .nil .nil)) (.node [v136,v0,v2,v8,v5] (.node [v136,v0,v2,v224,v5] .nil .nil) (.node [v136,v0,v225,v4,v5] .nil .nil)))) (.node [v11,v31,v2,v3,v5] (.node [v226,v0,v3,v4,v5] (.node [v29,v0,v3,v4,v15] (.node [v29,v0,v3,v4,v138] (.node [v29,v0,v3,v4,v5] .nil .nil) .nil) (.node [v29,v0,v3,v8,v5] .nil .nil)) (.node [v227,v0,v3,v4,v5] (.node [v228,v1,v2,v3,v229] (.node [v228,v57,v3,v230,v5] .nil .nil) .nil) (.node [v21,v0,v1,v8,v15] .nil .nil))) (.node [v231,v0,v1,v3,v4] (.node [v11,v1,v2,v3,v232] (.node [v11,v1,v2,v3,v233] (.node [v11,v1,v30,v3,v5] .nil .nil) .nil) (.node [v11,v1,v2,v15,v234] .nil .nil)) (.node [v235,v0,v2,v3,v4] (.node [v235,v0,v34,v3,v4] .nil .nil) (.node [v236,v1,v2,v3,v237] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrrl : everyKey (rowOK 3 tree_3) tree_4lrrl = true := by decide +kernel
def tree_4lrrr : BinaryTree (List W) := (.node [v0,v238,v1,v3,v5] (.node [v6,v1,v2,v8,v15] (.node [v239,v0,v1,v2,v45] (.node [v35,v1,v2,v3,v240] (.node [v35,v1,v2,v3,v241] (.node [v35,v37,v2,v3,v4] .nil .nil) .nil) (.node [v35,v1,v2,v8,v242] .nil .nil)) (.node [v6,v39,v2,v3,v4] (.node [v6,v34,v3,v4,v15] (.node [v6,v34,v3,v4,v5] .nil .nil) .nil) (.node [v6,v1,v38,v3,v4] .nil .nil))) (.node [v44,v1,v2,v3,v243] (.node [v32,v1,v33,v3,v5] (.node [v40,v1,v2,v8,v15] (.node [v40,v41,v2,v3,v5] .nil .nil) .nil) (.node [v32,v1,v2,v8,v15] .nil .nil)) (.node [v44,v1,v2,v3,v244] (.node [v44,v1,v2,v3,v245] .nil .nil) (.node [v44,v1,v2,v8,v15] .nil .nil)))) (.node [v0,v34,v246,v45,v5] (.node [v0,v7,v3,v4,v247] (.node [v0,v248,v1,v8,v15] (.node [v0,v249,v34,v3,v43] (.node [v0,v250,v1,v4,v5] .nil .nil) .nil) (.node [v0,v7,v1,v8,v15] .nil .nil)) (.node [v0,v34,v246,v3,v251] (.node [v0,v7,v3,v4,v42] .nil .nil) (.node [v0,v34,v246,v3,v252] .nil .nil))) (.node [v0,v34,v1,v45,v160] (.node [v0,v34,v253,v3,v43] (.node [v0,v34,v41,v8,v15] (.node [v0,v34,v246,v8,v15] .nil .nil) .nil) (.node [v0,v34,v48,v3,v243] .nil .nil)) (.node [v0,v34,v1,v8,v158] (.node [v0,v34,v1,v53,v15] .nil .nil) (.node [v0,v34,v1,v8,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrrr : everyKey (rowOK 3 tree_3) tree_4lrrr = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := .node [v35,v0,v1,v38,v8] tree_4lrrl tree_4lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by
  change (_ && everyKey _ tree_4lrrl && everyKey _ tree_4lrrr) = true
  rw [ok_tree_4lrrl, ok_tree_4lrrr]
  decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v100,v0,v2,v3,v252] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v16,v2,v3,v17,v5] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rlll : BinaryTree (List W) := (.node [v0,v34,v3,v4,v254] (.node [v0,v34,v3,v255,v5] (.node [v0,v34,v3,v256,v5] (.node [v0,v34,v3,v243,v73] (.node [v0,v34,v257,v8,v15] (.node [v0,v34,v258,v3,v43] .nil .nil) .nil) (.node [v0,v34,v3,v259,v5] .nil .nil)) (.node [v0,v34,v3,v43,v15] (.node [v0,v34,v3,v43,v5] (.node [v0,v34,v3,v260,v5] .nil .nil) .nil) (.node [v0,v34,v3,v261,v5] .nil .nil))) (.node [v0,v34,v3,v4,v262] (.node [v0,v34,v3,v4,v263] (.node [v0,v34,v3,v46,v15] (.node [v0,v34,v3,v46,v5] .nil .nil) .nil) (.node [v0,v34,v3,v4,v264] .nil .nil)) (.node [v0,v34,v3,v4,v265] (.node [v0,v34,v3,v4,v138] .nil .nil) (.node [v0,v34,v3,v4,v266] .nil .nil)))) (.node [v0,v34,v267,v8,v5] (.node [v0,v34,v3,v8,v138] (.node [v0,v34,v3,v47,v5] (.node [v0,v34,v3,v4,v52] (.node [v0,v34,v3,v4,v268] .nil .nil) .nil) (.node [v0,v34,v3,v10,v5] .nil .nil)) (.node [v0,v34,v269,v8,v5] (.node [v0,v34,v270,v4,v5] (.node [v0,v34,v271,v4,v15] .nil .nil) .nil) (.node [v0,v34,v272,v4,v5] .nil .nil))) (.node [v0,v34,v8,v15,v42] (.node [v0,v34,v273,v8,v15] (.node [v0,v34,v139,v4,v15] (.node [v0,v34,v137,v4,v15] .nil .nil) .nil) (.node [v0,v34,v8,v247,v15] .nil .nil)) (.node [v0,v274,v1,v8,v15] (.node [v0,v275,v1,v8,v15] .nil .nil) (.node [v0,v276,v1,v8,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlll : everyKey (rowOK 3 tree_3) tree_4rlll = true := by decide +kernel
def tree_4rllr : BinaryTree (List W) := (.node [v0,v49,v3,v8,v5] (.node [v0,v19,v3,v4,v15] (.node [v0,v19,v2,v8,v15] (.node [v0,v54,v3,v4,v15] (.node [v0,v54,v3,v4,v5] (.node [v0,v50,v3,v4,v15] .nil .nil) .nil) (.node [v0,v19,v1,v8,v15] .nil .nil)) (.node [v0,v19,v3,v4,v191] (.node [v0,v19,v3,v4,v5] (.node [v0,v19,v277,v4,v15] .nil .nil) .nil) (.node [v0,v19,v3,v4,v222] .nil .nil))) (.node [v0,v19,v8,v15] (.node [v0,v19,v4,v8,v15] (.node [v0,v19,v3,v8,v15] (.node [v0,v19,v3,v8,v5] .nil .nil) .nil) (.node [v0,v19,v8,v5,v15] .nil .nil)) (.node [v0,v49,v3,v4,v5] (.node [v0,v278,v3,v4,v5] .nil .nil) (.node [v0,v49,v3,v4,v15] .nil .nil)))) (.node [v0,v279,v1,v8,v15] (.node [v0,v105,v3,v4,v138] (.node [v0,v105,v2,v8,v15] (.node [v0,v280,v3,v4,v281] (.node [v0,v280,v3,v4,v5] .nil .nil) .nil) (.node [v0,v105,v194,v4,v5] .nil .nil)) (.node [v0,v105,v3,v4,v190] (.node [v0,v105,v3,v4,v191] .nil .nil) (.node [v0,v205,v1,v8,v15] .nil .nil))) (.node [v0,v186,v213,v3,v4] (.node [v0,v142,v3,v4,v5] (.node [v0,v282,v2,v8,v15] (.node [v0,v210,v1,v8,v15] .nil .nil) .nil) (.node [v0,v186,v2,v8,v15] .nil .nil)) (.node [v0,v186,v269,v4,v5] (.node [v0,v186,v3,v283,v4] .nil .nil) (.node [v0,v284,v1,v8,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rllr : everyKey (rowOK 3 tree_3) tree_4rllr = true := by decide +kernel
def tree_4rll : BinaryTree (List W) := .node [v0,v50,v3,v4,v5] tree_4rlll tree_4rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by
  change (_ && everyKey _ tree_4rlll && everyKey _ tree_4rllr) = true
  rw [ok_tree_4rlll, ok_tree_4rllr]
  decide +kernel
def tree_4rlrl : BinaryTree (List W) := (.node [v0,v285,v3,v4,v5] (.node [v0,v57,v3,v195,v5] (.node [v0,v148,v3,v4,v5] (.node [v0,v286,v2,v3,v4] (.node [v0,v287,v3,v4,v5] (.node [v0,v288,v3,v4,v5] .nil .nil) .nil) (.node [v0,v289,v2,v3,v5] .nil .nil)) (.node [v0,v246,v290,v3,v5] (.node [v0,v246,v2,v3,v291] (.node [v0,v246,v211,v3,v252] .nil .nil) .nil) (.node [v0,v246,v3,v292,v5] .nil .nil))) (.node [v0,v185,v293,v3,v184] (.node [v0,v57,v3,v4,v15] (.node [v0,v57,v3,v4,v5] (.node [v0,v57,v3,v4,v294] .nil .nil) .nil) (.node [v0,v57,v3,v8,v5] .nil .nil)) (.node [v0,v185,v295,v3,v5] (.node [v0,v185,v2,v8,v15] .nil .nil) (.node [v0,v185,v3,v195,v5] .nil .nil)))) (.node [v0,v55,v2,v3,v243] (.node [v0,v253,v2,v3,v47] (.node [v0,v41,v2,v15,v296] (.node [v0,v41,v2,v3,v297] (.node [v0,v41,v2,v3,v252] .nil .nil) .nil) (.node [v0,v253,v204,v3,v43] .nil .nil)) (.node [v0,v39,v2,v8,v42] (.node [v0,v39,v2,v3,v46] (.node [v0,v39,v2,v3,v43] .nil .nil) .nil) (.node [v0,v48,v1,v2,v45] .nil .nil))) (.node [v0,v209,v298,v3,v4] (.node [v0,v209,v2,v8,v15] (.node [v0,v59,v3,v8,v5] (.node [v0,v59,v3,v4,v5] .nil .nil) .nil) (.node [v0,v209,v213,v3,v4] .nil .nil)) (.node [v0,v37,v2,v8,v15] (.node [v0,v209,v3,v4,v184] .nil .nil) (.node [v0,v31,v2,v8,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlrl : everyKey (rowOK 3 tree_3) tree_4rlrl = true := by decide +kernel
def tree_4rlrr : BinaryTree (List W) := (.node [v0,v1,v38,v8,v15] (.node [v0,v1,v299,v4,v45] (.node [v0,v1,v300,v3,v4] (.node [v0,v58,v2,v3,v244] (.node [v0,v58,v2,v3,v245] (.node [v0,v58,v2,v3,v243] .nil .nil) .nil) (.node [v0,v58,v2,v8,v15] .nil .nil)) (.node [v0,v1,v211,v8,v15] (.node [v0,v1,v214,v8,v15] (.node [v0,v1,v301,v3,v5] .nil .nil) .nil) (.node [v0,v1,v33,v15,v302] .nil .nil))) (.node [v0,v1,v38,v245,v8] (.node [v0,v1,v38,v3,v43] (.node [v0,v1,v204,v8,v15] (.node [v0,v1,v299,v8,v15] .nil .nil) .nil) (.node [v0,v1,v38,v3,v46] .nil .nil)) (.node [v0,v1,v38,v45,v8] (.node [v0,v1,v38,v4,v45] .nil .nil) (.node [v0,v1,v38,v53,v15] .nil .nil)))) (.node [v0,v1,v303,v8,v15] (.node [v0,v1,v304,v8,v15] (.node [v0,v1,v305,v8,v15] (.node [v0,v1,v38,v8,v42] (.node [v0,v1,v38,v8,v306] .nil .nil) .nil) (.node [v0,v1,v307,v8,v15] .nil .nil)) (.node [v0,v1,v308,v8,v15] (.node [v0,v1,v309,v8,v15] .nil .nil) (.node [v0,v1,v30,v8,v15] .nil .nil))) (.node [v0,v1,v2,v3,v310] (.node [v0,v1,v2,v61,v8] (.node [v0,v1,v311,v8,v15] (.node [v0,v1,v312,v8,v15] .nil .nil) .nil) (.node [v0,v1,v2,v313,v3] .nil .nil)) (.node [v0,v1,v2,v3,v314] (.node [v0,v1,v2,v3,v315] .nil .nil) (.node [v0,v1,v2,v3,v316] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlrr : everyKey (rowOK 3 tree_3) tree_4rlrr = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := .node [v0,v317,v2,v8,v15] tree_4rlrl tree_4rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by
  change (_ && everyKey _ tree_4rlrl && everyKey _ tree_4rlrr) = true
  rw [ok_tree_4rlrl, ok_tree_4rlrr]
  decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v0,v219,v1,v8,v15] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrll : BinaryTree (List W) := (.node [v0,v1,v2,v45,v160] (.node [v0,v1,v2,v318,v8] (.node [v0,v1,v2,v319,v45] (.node [v0,v1,v2,v4,v320] (.node [v0,v1,v2,v161,v8] (.node [v0,v1,v2,v321,v322] .nil .nil) .nil) (.node [v0,v1,v2,v323,v8] .nil .nil)) (.node [v0,v1,v2,v291,v8] (.node [v0,v1,v2,v324,v45] (.node [v0,v1,v2,v229,v8] .nil .nil) .nil) (.node [v0,v1,v2,v325,v45] .nil .nil))) (.node [v0,v1,v2,v47,v15] (.node [v0,v1,v2,v326,v5] (.node [v0,v1,v2,v327,v15] (.node [v0,v1,v2,v328,v45] .nil .nil) .nil) (.node [v0,v1,v2,v237,v15] .nil .nil)) (.node [v0,v1,v2,v45,v329] (.node [v0,v1,v2,v45,v330] .nil .nil) (.node [v0,v1,v2,v45,v73] .nil .nil)))) (.node [v0,v1,v2,v17,v15] (.node [v0,v1,v2,v331,v15] (.node [v0,v1,v2,v332,v15] (.node [v0,v1,v2,v53,v15] (.node [v0,v1,v2,v45,v333] .nil .nil) .nil) (.node [v0,v1,v2,v334,v15] .nil .nil)) (.node [v0,v1,v2,v335,v15] (.node [v0,v1,v2,v336,v15] (.node [v0,v1,v2,v337,v15] .nil .nil) .nil) (.node [v0,v1,v2,v14,v15] .nil .nil))) (.node [v0,v1,v2,v10,v15] (.node [v0,v1,v2,v338,v15] (.node [v0,v1,v2,v36,v15] (.node [v0,v1,v2,v51,v5] .nil .nil) .nil) (.node [v0,v1,v2,v339,v15] .nil .nil)) (.node [v0,v1,v2,v340,v15] (.node [v0,v1,v2,v340,v341] .nil .nil) (.node [v0,v1,v2,v342,v343] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrll : everyKey (rowOK 3 tree_3) tree_4rrll = true := by decide +kernel
def tree_4rrlr : BinaryTree (List W) := (.node [v0,v1,v2,v8,v15] (.node [v0,v1,v2,v8,v344] (.node [v0,v1,v2,v8,v345] (.node [v0,v1,v2,v8,v158] (.node [v0,v1,v2,v8,v162] (.node [v0,v1,v2,v8,v346] .nil .nil) .nil) (.node [v0,v1,v2,v8,v347] .nil .nil)) (.node [v0,v1,v2,v8,v348] (.node [v0,v1,v2,v8,v349] (.node [v0,v1,v2,v8,v350] .nil .nil) .nil) (.node [v0,v1,v2,v8,v351] .nil .nil))) (.node [v0,v1,v2,v8,v56] (.node [v0,v1,v2,v8,v352] (.node [v0,v1,v2,v8,v12] (.node [v0,v1,v2,v8,v25] .nil .nil) .nil) (.node [v0,v1,v2,v8,v353] .nil .nil)) (.node [v0,v1,v2,v8,v341] (.node [v0,v1,v2,v8,v354] .nil .nil) (.node [v0,v1,v2,v8,v343] .nil .nil)))) (.node [v0,v1,v355,v4,v5] (.node [v0,v1,v356,v8,v15] (.node [v0,v1,v357,v8,v15] (.node [v0,v1,v358,v8,v15] (.node [v0,v1,v2,v8,v52] .nil .nil) .nil) (.node [v0,v1,v359,v8,v15] .nil .nil)) (.node [v0,v1,v360,v213,v8] (.node [v0,v1,v361,v3,v4] .nil .nil) (.node [v0,v1,v360,v161,v4] .nil .nil))) (.node [v0,v1,v213,v194,v4] (.node [v0,v1,v63,v3,v4] (.node [v0,v1,v362,v3,v5] (.node [v0,v1,v225,v8,v15] .nil .nil) .nil) (.node [v0,v1,v216,v8,v15] .nil .nil)) (.node [v0,v1,v363,v3,v4] (.node [v0,v1,v213,v364,v4] .nil .nil) (.node [v0,v1,v365,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrlr : everyKey (rowOK 3 tree_3) tree_4rrlr = true := by decide +kernel
def tree_4rrl : BinaryTree (List W) := .node [v0,v1,v2,v342,v15] tree_4rrll tree_4rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by
  change (_ && everyKey _ tree_4rrll && everyKey _ tree_4rrlr) = true
  rw [ok_tree_4rrll, ok_tree_4rrlr]
  decide +kernel
def tree_4rrrl : BinaryTree (List W) := (.node [v0,v182,v2,v8,v15] (.node [v0,v1,v366,v8,v15] (.node [v0,v1,v61,v3,v8] (.node [v0,v1,v62,v3,v4] (.node [v0,v1,v207,v8,v15] (.node [v0,v1,v367,v3,v4] .nil .nil) .nil) (.node [v0,v1,v61,v3,v4] .nil .nil)) (.node [v0,v1,v61,v8,v5] (.node [v0,v1,v61,v8] (.node [v0,v1,v61,v4,v8] .nil .nil) .nil) (.node [v0,v1,v61,v8,v15] .nil .nil))) (.node [v0,v1,v368,v8,v15] (.node [v0,v1,v3,v4,v66] (.node [v0,v1,v369,v8,v15] (.node [v0,v1,v370,v8,v15] .nil .nil) .nil) (.node [v0,v1,v371,v8,v15] .nil .nil)) (.node [v0,v192,v2,v8,v15] (.node [v0,v1,v8,v15,v372] .nil .nil) (.node [v0,v182,v38,v3,v4] .nil .nil)))) (.node [v143,v284,v1,v4,v5] (.node [v373,v1,v2,v3,v5] (.node [v0,v2,v374,v8,v15] (.node [v0,v60,v2,v8,v15] (.node [v0,v60,v38,v3,v4] .nil .nil) .nil) (.node [v375,v1,v2,v3,v4] .nil .nil)) (.node [v143,v34,v1,v4,v5] (.node [v376,v143,v1,v2,v4] (.node [v377,v143,v1,v2,v5] .nil .nil) .nil) (.node [v143,v282,v2,v4,v5] .nil .nil))) (.node [v143,v1,v2,v4,v281] (.node [v143,v1,v2,v4,v5] (.node [v143,v378,v1,v2,v4] (.node [v143,v379,v1,v2,v5] .nil .nil) .nil) (.node [v143,v1,v2,v4,v380] .nil .nil)) (.node [v143,v1,v2,v381,v5] (.node [v143,v1,v2,v4,v15] .nil .nil) (.node [v143,v1,v2,v382,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrrl : everyKey (rowOK 3 tree_3) tree_4rrrl = true := by decide +kernel
def tree_4rrrr : BinaryTree (List W) := (.node [v34,v71,v3,v4,v5] (.node [v68,v1,v299,v3,v4] (.node [v69,v1,v2,v3,v233] (.node [v69,v34,v1,v3,v5] (.node [v143,v2,v374,v4,v5] (.node [v143,v1,v371,v4,v5] .nil .nil) .nil) (.node [v69,v279,v1,v3,v5] .nil .nil)) (.node [v69,v1,v3,v368,v5] (.node [v69,v1,v2,v3,v15] (.node [v69,v1,v2,v3,v5] .nil .nil) .nil) (.node [v68,v34,v1,v3,v4] .nil .nil))) (.node [v383,v1,v2,v8,v15] (.node [v68,v1,v2,v3,v8] (.node [v68,v1,v2,v3,v4] (.node [v68,v1,v2,v3,v241] .nil .nil) .nil) (.node [v68,v1,v356,v3,v4] .nil .nil)) (.node [v70,v1,v2,v3,v4] (.node [v384,v1,v2,v8,v15] .nil .nil) (.node [v67,v1,v2,v3,v5] .nil .nil)))) (.node [v1,v3,v4,v385,v5] (.node [v1,v72,v3,v4,v386] (.node [v1,v72,v194,v4,v5] (.node [v209,v72,v3,v4,v5] (.node [v276,v71,v3,v4,v5] .nil .nil) .nil) (.node [v1,v72,v3,v195,v5] .nil .nil)) (.node [v1,v72,v3,v4,v15] (.node [v1,v72,v3,v4,v5] .nil .nil) (.node [v1,v72,v3,v8,v5] .nil .nil))) (.node [v2,v71,v3,v4,v5] (.node [v2,v71,v3,v165,v5] (.node [v2,v71,v163,v4,v5] (.node [v309,v71,v3,v4,v5] .nil .nil) .nil) (.node [v2,v71,v3,v4,v164] .nil .nil)) (.node [v2,v71,v3,v8,v5] (.node [v2,v71,v3,v4,v15] .nil .nil) (.node [v71,v366,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrrr : everyKey (rowOK 3 tree_3) tree_4rrrr = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := .node [v143,v1,v2,v8,v5] tree_4rrrl tree_4rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by
  change (_ && everyKey _ tree_4rrrl && everyKey _ tree_4rrrr) = true
  rw [ok_tree_4rrrl, ok_tree_4rrrr]
  decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v0,v1,v387,v3,v4] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v1,v2,v3,v388] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v0,v34,v146,v3,v5] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5llllll : BinaryTree (List W) := (.node [v82,v0,v1,v2,v8,v15] (.node [v20,v23,v0,v2,v3,v4] (.node [v78,v79,v0,v1,v3,v4] (.node [v389,v0,v1,v213,v3,v4] (.node [v389,v208,v1,v3,v4,v5] (.node [v390,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v80,v0,v1,v2,v3,v243] (.node [v81,v0,v1,v2,v3,v243] .nil .nil) .nil)) (.node [v76,v0,v1,v2,v8,v15] (.node [v76,v0,v1,v38,v3,v4] (.node [v78,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v76,v77,v1,v2,v3,v4] .nil .nil))) (.node [v82,v391,v0,v1,v2,v3] (.node [v20,v0,v1,v2,v8,v15] (.node [v20,v0,v34,v3,v4,v15] (.node [v20,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v82,v392,v0,v1,v2,v3] .nil .nil)) (.node [v82,v0,v1,v2,v45,v5] (.node [v82,v0,v1,v2,v3,v393] (.node [v82,v0,v1,v38,v3,v4] .nil .nil) .nil) (.node [v82,v0,v1,v2,v8,v5] .nil .nil)))) (.node [v394,v0,v34,v3,v4,v5] (.node [v83,v150,v0,v1,v2,v4] (.node [v86,v0,v1,v2,v3,v4] (.node [v86,v151,v0,v1,v2,v4] (.node [v75,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v87,v0,v1,v2,v3,v4] (.node [v85,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v395,v0,v105,v3,v4,v5] (.node [v395,v0,v34,v3,v4,v5] (.node [v83,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v395,v0,v1,v213,v3,v4] .nil .nil))) (.node [v88,v129,v89,v1,v3,v4] (.node [v88,v92,v0,v34,v3,v4] (.node [v396,v0,v34,v3,v4,v5] (.node [v397,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v88,v127,v89,v1,v2,v3] .nil .nil)) (.node [v88,v0,v1,v2,v3,v241] (.node [v88,v0,v1,v38,v3,v4] (.node [v88,v0,v49,v3,v4,v5] .nil .nil) .nil) (.node [v88,v0,v1,v2,v4,v45] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllll : everyKey (rowOK 4 tree_4) tree_5llllll = true := by decide +kernel
def tree_5lllllr : BinaryTree (List W) := (.node [v92,v141,v0,v34,v3,v4] (.node [v398,v0,v1,v2,v3,v4] (.node [v88,v89,v1,v2,v3,v4] (.node [v88,v399,v1,v2,v3,v4] (.node [v88,v400,v1,v2,v3,v4] (.node [v88,v401,v1,v2,v3,v4] .nil .nil) .nil) (.node [v88,v89,v1,v299,v3,v4] (.node [v88,v89,v34,v1,v3,v4] .nil .nil) .nil)) (.node [v88,v68,v1,v2,v3,v4] (.node [v88,v89,v1,v356,v3,v4] (.node [v88,v89,v1,v2,v3,v8] .nil .nil) .nil) (.node [v88,v77,v1,v2,v3,v4] .nil .nil))) (.node [v74,v0,v34,v3,v4,v247] (.node [v402,v0,v1,v2,v3,v4] (.node [v403,v0,v1,v2,v3,v4] (.node [v403,v127,v0,v1,v2,v3] .nil .nil) .nil) (.node [v74,v404,v0,v1,v3,v4] .nil .nil)) (.node [v92,v127,v405,v0,v2,v3] (.node [v92,v406,v0,v34,v3,v4] (.node [v407,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v92,v127,v0,v34,v3,v5] .nil .nil)))) (.node [v92,v236,v0,v34,v3,v4] (.node [v92,v405,v0,v207,v3,v4] (.node [v92,v405,v0,v205,v3,v4] (.node [v92,v405,v0,v34,v3,v4] (.node [v92,v129,v405,v0,v3,v4] .nil .nil) .nil) (.node [v92,v405,v0,v2,v3,v8] (.node [v92,v405,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v92,v404,v0,v34,v3,v4] (.node [v92,v119,v0,v2,v3,v4] (.node [v92,v23,v0,v2,v3,v4] .nil .nil) .nil) (.node [v92,v404,v0,v2,v3,v4] .nil .nil))) (.node [v92,v0,v34,v3,v4,v15] (.node [v92,v0,v34,v3,v4,v408] (.node [v92,v0,v34,v3,v4,v5] (.node [v92,v0,v34,v3,v243,v4] .nil .nil) .nil) (.node [v92,v0,v34,v3,v4,v247] .nil .nil)) (.node [v92,v0,v1,v2,v3,v43] (.node [v92,v0,v205,v3,v4,v5] (.node [v92,v0,v34,v3,v8,v5] .nil .nil) .nil) (.node [v92,v0,v1,v2,v4,v45] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllr : everyKey (rowOK 4 tree_4) tree_5lllllr = true := by decide +kernel
def tree_5lllll : BinaryTree (List W) := .node [v88,v0,v1,v2,v8,v15] tree_5llllll tree_5lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by
  change (_ && everyKey _ tree_5llllll && everyKey _ tree_5lllllr) = true
  rw [ok_tree_5llllll, ok_tree_5lllllr]
  decide +kernel
def tree_5llllrl : BinaryTree (List W) := (.node [v94,v0,v1,v356,v3,v4] (.node [v94,v172,v0,v1,v3,v4] (.node [v94,v127,v409,v0,v1,v3] (.node [v410,v127,v0,v1,v2,v3] (.node [v92,v0,v411,v2,v3,v4] (.node [v92,v0,v412,v2,v3,v4] .nil .nil) .nil) (.node [v413,v0,v1,v2,v3,v4] (.node [v410,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v94,v409,v0,v1,v3,v8] (.node [v94,v409,v0,v1,v3,v4] (.node [v94,v409,v0,v105,v3,v4] .nil .nil) .nil) (.node [v94,v409,v0,v182,v3,v4] .nil .nil))) (.node [v94,v0,v105,v3,v4,v5] (.node [v94,v404,v0,v1,v3,v4] (.node [v94,v135,v0,v1,v3,v4] (.node [v94,v79,v0,v1,v3,v4] .nil .nil) .nil) (.node [v94,v0,v34,v3,v4,v247] .nil .nil)) (.node [v94,v0,v1,v2,v8,v15] (.node [v94,v0,v1,v2,v4,v45] (.node [v94,v0,v1,v2,v3,v43] .nil .nil) .nil) (.node [v94,v0,v1,v414,v3,v4] .nil .nil)))) (.node [v415,v0,v34,v3,v4,v5] (.node [v416,v0,v1,v2,v3,v4] (.node [v94,v0,v182,v2,v3,v4] (.node [v94,v0,v1,v207,v3,v4] (.node [v94,v0,v1,v213,v3,v4] .nil .nil) .nil) (.node [v417,v0,v1,v2,v3,v4] (.node [v417,v127,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v102,v0,v1,v2,v3,v4] (.node [v96,v0,v1,v216,v3,v4] (.node [v96,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v102,v0,v1,v366,v3,v4] .nil .nil))) (.node [v418,v141,v0,v1,v2,v166] (.node [v418,v141,v129,v0,v1,v4] (.node [v418,v127,v141,v0,v1,v2] (.node [v419,v0,v1,v2,v8,v5] .nil .nil) .nil) (.node [v418,v141,v0,v34,v1,v4] .nil .nil)) (.node [v418,v141,v0,v1,v2,v8] (.node [v418,v141,v0,v1,v2,v155] (.node [v418,v141,v0,v1,v2,v4] .nil .nil) .nil) (.node [v418,v18,v0,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrl : everyKey (rowOK 4 tree_4) tree_5llllrl = true := by decide +kernel
def tree_5llllrr : BinaryTree (List W) := (.node [v406,v0,v1,v2,v8,v15] (.node [v406,v391,v0,v1,v2,v3] (.node [v418,v0,v1,v2,v8,v15] (.node [v418,v0,v1,v2,v327,v5] (.node [v418,v0,v1,v2,v4,v156] (.node [v418,v0,v34,v1,v8,v5] .nil .nil) .nil) (.node [v418,v0,v1,v2,v8,v5] (.node [v418,v0,v1,v2,v53,v5] .nil .nil) .nil)) (.node [v406,v392,v0,v34,v1,v3] (.node [v406,v392,v129,v0,v1,v3] (.node [v406,v420,v0,v1,v2,v3] .nil .nil) .nil) (.node [v406,v392,v0,v1,v2,v3] .nil .nil))) (.node [v406,v0,v1,v2,v3,v322] (.node [v406,v0,v1,v38,v3,v4] (.node [v406,v0,v1,v299,v3,v4] (.node [v406,v121,v0,v1,v2,v3] .nil .nil) .nil) (.node [v406,v0,v1,v2,v3,v393] .nil .nil)) (.node [v406,v0,v1,v2,v3,v421] (.node [v406,v0,v1,v2,v3,v422] (.node [v406,v0,v1,v2,v3,v423] .nil .nil) .nil) (.node [v406,v0,v1,v2,v45,v5] .nil .nil)))) (.node [v101,v228,v1,v2,v3,v230] (.node [v424,v0,v1,v2,v3,v4] (.node [v425,v0,v1,v2,v3,v4] (.node [v426,v0,v1,v2,v3,v4] (.node [v427,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v428,v0,v1,v2,v3,v4] .nil .nil)) (.node [v101,v127,v0,v1,v2,v3] (.node [v429,v0,v1,v2,v3,v4] (.node [v430,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v101,v129,v0,v1,v3,v4] .nil .nil))) (.node [v431,v0,v1,v2,v3,v4] (.node [v101,v0,v1,v2,v3,v8] (.node [v101,v0,v1,v2,v3,v4] (.node [v101,v0,v34,v1,v3,v4] .nil .nil) .nil) (.node [v431,v0,v34,v1,v3,v4] .nil .nil)) (.node [v99,v129,v0,v1,v3,v4] (.node [v99,v127,v0,v1,v2,v3] (.node [v432,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v99,v173,v0,v1,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrr : everyKey (rowOK 4 tree_4) tree_5llllrr = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := .node [v418,v129,v0,v1,v8,v5] tree_5llllrl tree_5llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by
  change (_ && everyKey _ tree_5llllrl && everyKey _ tree_5llllrr) = true
  rw [ok_tree_5llllrl, ok_tree_5llllrr]
  decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v92,v0,v1,v2,v8,v15] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrll : BinaryTree (List W) := (.node [v433,v0,v1,v2,v3,v4] (.node [v97,v0,v185,v2,v3,v4] (.node [v103,v0,v1,v3,v4,v368] (.node [v99,v0,v1,v2,v3,v4] (.node [v99,v0,v1,v211,v3,v4] (.node [v99,v0,v246,v2,v3,v434] .nil .nil) .nil) (.node [v103,v0,v1,v2,v3,v4] (.node [v99,v0,v1,v2,v3,v8] .nil .nil) .nil)) (.node [v97,v178,v0,v2,v3,v4] (.node [v97,v129,v0,v1,v3,v4] (.node [v97,v127,v0,v1,v2,v3] .nil .nil) .nil) (.node [v97,v0,v34,v1,v3,v4] .nil .nil))) (.node [v435,v0,v34,v3,v4,v5] (.node [v97,v0,v1,v2,v3,v8] (.node [v97,v0,v1,v2,v3,v4] (.node [v97,v0,v1,v293,v3,v436] .nil .nil) .nil) (.node [v437,v0,v1,v2,v3,v4] .nil .nil)) (.node [v438,v0,v1,v2,v8,v15] (.node [v438,v392,v0,v1,v2,v3] (.node [v438,v420,v0,v1,v2,v3] .nil .nil) .nil) (.node [v433,v0,v34,v1,v3,v4] .nil .nil)))) (.node [v104,v0,v1,v2,v194,v4] (.node [v104,v13,v1,v3,v4,v199] (.node [v104,v151,v0,v1,v2,v4] (.node [v104,v127,v0,v1,v2,v3] (.node [v104,v125,v0,v1,v2,v3] .nil .nil) .nil) (.node [v104,v409,v0,v1,v3,v4] (.node [v104,v129,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v104,v0,v209,v2,v3,v4] (.node [v104,v0,v34,v1,v3,v4] (.node [v104,v200,v0,v2,v3,v4] .nil .nil) .nil) (.node [v104,v0,v1,v258,v3,v4] .nil .nil))) (.node [v140,v124,v0,v1,v2,v3] (.node [v104,v0,v1,v2,v3,v8] (.node [v104,v0,v1,v2,v3,v4] (.node [v104,v0,v1,v2,v3,v195] .nil .nil) .nil) (.node [v104,v0,v1,v356,v3,v4] .nil .nil)) (.node [v140,v129,v0,v1,v3,v4] (.node [v140,v150,v0,v1,v2,v4] (.node [v140,v127,v0,v1,v2,v3] .nil .nil) .nil) (.node [v140,v16,v2,v3,v4,v171] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrll : everyKey (rowOK 4 tree_4) tree_5lllrll = true := by decide +kernel
def tree_5lllrlr : BinaryTree (List W) := (.node [v111,v0,v1,v2,v8,v15] (.node [v439,v0,v1,v2,v3,v4] (.node [v140,v0,v1,v2,v3,v8] (.node [v140,v0,v1,v2,v163,v4] (.node [v140,v0,v1,v309,v3,v4] (.node [v140,v0,v34,v1,v3,v4] .nil .nil) .nil) (.node [v140,v0,v1,v2,v3,v4] (.node [v140,v0,v1,v2,v3,v165] .nil .nil) .nil)) (.node [v440,v0,v1,v2,v3,v8] (.node [v440,v0,v1,v2,v3,v4] (.node [v441,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v442,v0,v1,v2,v3,v4] .nil .nil))) (.node [v443,v0,v1,v2,v3,v8] (.node [v444,v0,v1,v2,v3,v4] (.node [v445,v0,v1,v2,v3,v4] (.node [v439,v0,v1,v2,v3,v8] .nil .nil) .nil) (.node [v443,v0,v1,v2,v3,v4] .nil .nil)) (.node [v113,v114,v1,v2,v3,v5] (.node [v113,v0,v1,v2,v8,v15] (.node [v446,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v111,v112,v0,v2,v3,v5] .nil .nil)))) (.node [v84,v150,v0,v1,v2,v5] (.node [v420,v0,v1,v2,v4,v15] (.node [v420,v0,v1,v2,v447,v3] (.node [v109,v0,v1,v2,v8,v15] (.node [v109,v110,v0,v1,v3,v5] .nil .nil) .nil) (.node [v420,v0,v1,v2,v4,v45] .nil .nil)) (.node [v108,v0,v1,v2,v3,v5] (.node [v115,v0,v1,v2,v3,v5] (.node [v420,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v84,v151,v0,v1,v2,v5] .nil .nil))) (.node [v448,v141,v449,v1,v2,v3] (.node [v450,v0,v1,v295,v3,v5] (.node [v451,v1,v3,v4,v5,v452] (.node [v84,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v453,v0,v1,v3,v4,v5] .nil .nil)) (.node [v448,v0,v1,v2,v3,v233] (.node [v448,v0,v34,v246,v3,v5] (.node [v448,v129,v449,v1,v3,v5] .nil .nil) .nil) (.node [v448,v0,v1,v2,v45,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlr : everyKey (rowOK 4 tree_4) tree_5lllrlr = true := by decide +kernel
def tree_5lllrl : BinaryTree (List W) := .node [v140,v176,v0,v1,v3,v4] tree_5lllrll tree_5lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by
  change (_ && everyKey _ tree_5lllrll && everyKey _ tree_5lllrlr) = true
  rw [ok_tree_5lllrll, ok_tree_5lllrlr]
  decide +kernel
def tree_5lllrrl : BinaryTree (List W) := (.node [v454,v100,v0,v2,v3,v5] (.node [v455,v0,v1,v2,v3,v5] (.node [v448,v449,v1,v2,v3,v15] (.node [v448,v456,v1,v2,v3,v5] (.node [v448,v457,v1,v2,v3,v5] (.node [v448,v458,v1,v2,v3,v5] .nil .nil) .nil) (.node [v448,v449,v1,v2,v3,v5] (.node [v448,v449,v34,v1,v3,v5] .nil .nil) .nil)) (.node [v459,v141,v0,v1,v2,v3] (.node [v448,v114,v1,v2,v3,v5] (.node [v448,v69,v1,v2,v3,v5] .nil .nil) .nil) (.node [v459,v0,v1,v2,v3,v5] .nil .nil))) (.node [v454,v198,v0,v210,v3,v5] (.node [v454,v129,v198,v0,v3,v5] (.node [v454,v141,v198,v0,v2,v3] (.node [v460,v461,v0,v1,v3,v5] .nil .nil) .nil) (.node [v454,v198,v0,v34,v3,v5] .nil .nil)) (.node [v454,v198,v0,v216,v3,v5] (.node [v454,v198,v0,v2,v3,v15] (.node [v454,v198,v0,v2,v3,v5] .nil .nil) .nil) (.node [v454,v112,v0,v2,v3,v5] .nil .nil)))) (.node [v462,v463,v0,v1,v3,v5] (.node [v464,v141,v0,v1,v2,v3] (.node [v454,v0,v1,v2,v8,v15] (.node [v454,v0,v1,v2,v45,v5] (.node [v454,v0,v1,v2,v3,v252] .nil .nil) .nil) (.node [v454,v0,v465,v2,v3,v5] (.node [v454,v0,v466,v2,v3,v5] .nil .nil) .nil)) (.node [v467,v0,v34,v3,v4,v5] (.node [v468,v0,v1,v2,v3,v5] (.node [v464,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v462,v141,v463,v0,v1,v3] .nil .nil))) (.node [v462,v469,v0,v1,v3,v5] (.node [v462,v98,v0,v1,v3,v5] (.node [v462,v110,v0,v1,v3,v5] (.node [v462,v463,v0,v1,v3,v15] .nil .nil) .nil) (.node [v462,v461,v0,v1,v3,v5] .nil .nil)) (.node [v462,v0,v1,v470,v3,v5] (.node [v462,v0,v1,v2,v8,v15] (.node [v462,v0,v209,v3,v4,v5] .nil .nil) .nil) (.node [v462,v0,v1,v3,v195,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrl : everyKey (rowOK 4 tree_4) tree_5lllrrl = true := by decide +kernel
def tree_5lllrrr : BinaryTree (List W) := (.node [v120,v141,v0,v1,v2,v4] (.node [v122,v129,v0,v1,v4,v15] (.node [v122,v127,v0,v1,v2,v156] (.node [v122,v127,v141,v0,v1,v2] (.node [v471,v0,v1,v2,v4,v15] (.node [v472,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v122,v127,v0,v34,v1,v5] (.node [v122,v127,v129,v0,v1,v5] .nil .nil) .nil)) (.node [v122,v127,v0,v1,v2,v15] (.node [v122,v127,v0,v1,v2,v153] (.node [v122,v127,v0,v1,v2,v5] .nil .nil) .nil) (.node [v122,v144,v0,v1,v2,v5] .nil .nil))) (.node [v122,v0,v1,v2,v4,v323] (.node [v122,v0,v1,v38,v4,v15] (.node [v122,v0,v34,v1,v4,v15] (.node [v122,v79,v0,v1,v4,v15] .nil .nil) .nil) (.node [v122,v0,v1,v2,v166,v5] .nil .nil)) (.node [v122,v0,v1,v2,v8,v15] (.node [v122,v0,v1,v2,v4,v15] (.node [v122,v0,v1,v2,v4,v158] .nil .nil) .nil) (.node [v120,v127,v0,v1,v2,v5] .nil .nil)))) (.node [v392,v0,v34,v246,v3,v5] (.node [v120,v0,v1,v2,v4,v156] (.node [v120,v0,v1,v2,v243,v160] (.node [v120,v0,v34,v1,v4,v5] (.node [v120,v129,v0,v1,v4,v5] .nil .nil) .nil) (.node [v120,v0,v1,v2,v166,v5] .nil .nil)) (.node [v120,v0,v1,v2,v8,v5] (.node [v120,v0,v1,v2,v4,v15] (.node [v120,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v392,v121,v0,v1,v2,v3] .nil .nil))) (.node [v392,v0,v1,v2,v4,v45] (.node [v392,v0,v1,v2,v3,v473] (.node [v392,v0,v1,v2,v3,v321] (.node [v392,v0,v1,v2,v447,v3] .nil .nil) .nil) (.node [v392,v0,v1,v2,v3,v474] .nil .nil)) (.node [v475,v0,v1,v2,v3,v5] (.node [v476,v0,v1,v2,v3,v5] (.node [v392,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v477,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrr : everyKey (rowOK 4 tree_4) tree_5lllrrr = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := .node [v462,v0,v1,v3,v368,v5] tree_5lllrrl tree_5lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by
  change (_ && everyKey _ tree_5lllrrl && everyKey _ tree_5lllrrr) = true
  rw [ok_tree_5lllrrl, ok_tree_5lllrrr]
  decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v448,v0,v1,v2,v8,v15] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v99,v0,v34,v1,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrlll : BinaryTree (List W) := (.node [v125,v141,v0,v1,v2,v3] (.node [v118,v172,v0,v1,v3,v5] (.node [v123,v0,v1,v2,v3,v5] (.node [v123,v129,v0,v1,v3,v5] (.node [v123,v141,v0,v1,v2,v3] (.node [v478,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v123,v0,v34,v1,v3,v5] (.node [v123,v236,v1,v2,v3,v479] .nil .nil) .nil)) (.node [v118,v141,v0,v1,v2,v3] (.node [v480,v0,v1,v2,v3,v5] (.node [v123,v0,v1,v2,v3,v15] .nil .nil) .nil) (.node [v118,v129,v0,v1,v3,v5] .nil .nil))) (.node [v118,v0,v1,v2,v3,v5] (.node [v118,v0,v253,v2,v3,v247] (.node [v118,v0,v34,v3,v5,v247] (.node [v118,v0,v34,v1,v3,v5] .nil .nil) .nil) (.node [v118,v0,v1,v204,v3,v5] .nil .nil)) (.node [v481,v0,v34,v1,v3,v5] (.node [v482,v0,v1,v2,v3,v5] (.node [v118,v0,v1,v2,v3,v15] .nil .nil) .nil) (.node [v481,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v124,v141,v0,v1,v2,v3] (.node [v125,v0,v209,v2,v3,v5] (.node [v125,v13,v1,v3,v5,v199] (.node [v125,v129,v0,v1,v3,v5] (.node [v125,v151,v0,v1,v2,v5] .nil .nil) .nil) (.node [v125,v0,v34,v1,v3,v5] (.node [v125,v200,v0,v2,v3,v5] .nil .nil) .nil)) (.node [v125,v0,v1,v2,v3,v5] (.node [v125,v0,v1,v2,v3,v386] (.node [v125,v0,v1,v2,v194,v5] .nil .nil) .nil) (.node [v125,v0,v1,v2,v3,v15] .nil .nil))) (.node [v124,v0,v34,v1,v3,v5] (.node [v124,v16,v2,v3,v5,v171] (.node [v124,v129,v0,v1,v3,v5] (.node [v124,v150,v0,v1,v2,v5] .nil .nil) .nil) (.node [v124,v176,v0,v1,v3,v5] .nil .nil)) (.node [v124,v0,v1,v2,v3,v164] (.node [v124,v0,v1,v2,v163,v5] (.node [v124,v0,v1,v309,v3,v5] .nil .nil) .nil) (.node [v124,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlll : everyKey (rowOK 4 tree_4) tree_5llrlll = true := by decide +kernel
def tree_5llrllr : BinaryTree (List W) := (.node [v483,v0,v1,v484,v3,v4] (.node [v121,v0,v1,v2,v3,v243] (.node [v485,v0,v1,v2,v3,v5] (.node [v486,v0,v1,v2,v3,v5] (.node [v391,v0,v1,v2,v8,v15] (.node [v487,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v488,v0,v1,v2,v3,v5] (.node [v486,v0,v1,v2,v3,v15] .nil .nil) .nil)) (.node [v489,v0,v1,v2,v3,v5] (.node [v490,v0,v1,v2,v3,v15] (.node [v490,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v121,v0,v1,v2,v3] .nil .nil))) (.node [v491,v0,v186,v3,v4,v5] (.node [v121,v0,v1,v2,v3,v160] (.node [v121,v0,v1,v2,v3,v5] (.node [v121,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v491,v0,v34,v3,v4,v5] .nil .nil)) (.node [v492,v0,v1,v3,v4,v5] (.node [v492,v0,v282,v3,v4,v5] (.node [v491,v0,v1,v360,v4,v5] .nil .nil) .nil) (.node [v493,v0,v34,v3,v4,v5] .nil .nil)))) (.node [v494,v127,v495,v1,v2,v5] (.node [v496,v0,v34,v3,v4,v5] (.node [v497,v0,v498,v2,v3,v4] (.node [v499,v0,v34,v3,v4,v5] (.node [v500,v0,v1,v501,v3,v5] .nil .nil) .nil) (.node [v496,v127,v0,v34,v3,v5] .nil .nil)) (.node [v502,v503,v1,v2,v3,v4] (.node [v504,v505,v1,v2,v3,v5] (.node [v496,v0,v506,v2,v3,v5] .nil .nil) .nil) (.node [v494,v130,v0,v34,v4,v5] .nil .nil))) (.node [v494,v376,v495,v1,v2,v4] (.node [v494,v0,v1,v2,v8,v15] (.node [v494,v129,v495,v1,v4,v5] (.node [v494,v141,v495,v1,v2,v4] .nil .nil) .nil) (.node [v494,v377,v495,v1,v2,v5] .nil .nil)) (.node [v494,v495,v34,v1,v4,v5] (.node [v494,v507,v1,v2,v4,v5] (.node [v494,v508,v1,v2,v4,v5] .nil .nil) .nil) (.node [v494,v495,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllr : everyKey (rowOK 4 tree_4) tree_5llrllr = true := by decide +kernel
def tree_5llrll : BinaryTree (List W) := .node [v124,v0,v1,v2,v3,v15] tree_5llrlll tree_5llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by
  change (_ && everyKey _ tree_5llrlll && everyKey _ tree_5llrllr) = true
  rw [ok_tree_5llrlll, ok_tree_5llrllr]
  decide +kernel
def tree_5llrlrl : BinaryTree (List W) := (.node [v130,v509,v0,v2,v4,v5] (.node [v510,v0,v511,v2,v3,v4] (.node [v512,v513,v1,v2,v3,v5] (.node [v494,v495,v1,v2,v8,v5] (.node [v494,v495,v1,v2,v382,v5] (.node [v494,v495,v1,v2,v4,v15] .nil .nil) .nil) (.node [v514,v515,v1,v2,v3,v4] (.node [v494,v143,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v516,v0,v34,v3,v4,v5] (.node [v516,v127,v0,v34,v3,v5] (.node [v517,v518,v0,v1,v4,v5] .nil .nil) .nil) (.node [v516,v0,v519,v2,v3,v5] .nil .nil))) (.node [v130,v129,v509,v0,v4,v5] (.node [v130,v141,v509,v0,v2,v4] (.node [v130,v127,v0,v34,v3,v5] (.node [v130,v127,v509,v0,v2,v5] .nil .nil) .nil) (.node [v130,v141,v0,v34,v3,v4] .nil .nil)) (.node [v130,v509,v0,v218,v2,v5] (.node [v130,v509,v0,v219,v4,v5] (.node [v130,v509,v0,v34,v4,v5] .nil .nil) .nil) (.node [v130,v509,v0,v220,v2,v4] .nil .nil)))) (.node [v130,v0,v34,v3,v4,v5] (.node [v130,v136,v0,v2,v4,v5] (.node [v130,v509,v0,v2,v221,v5] (.node [v130,v509,v0,v2,v4,v15] (.node [v130,v509,v0,v2,v4,v223] .nil .nil) .nil) (.node [v130,v509,v0,v225,v4,v5] (.node [v130,v509,v0,v2,v8,v5] .nil .nil) .nil)) (.node [v130,v520,v0,v34,v4,v5] (.node [v130,v518,v0,v2,v4,v5] (.node [v130,v518,v0,v34,v4,v5] .nil .nil) .nil) (.node [v130,v521,v0,v2,v4,v5] .nil .nil))) (.node [v130,v0,v219,v3,v4,v5] (.node [v130,v0,v34,v522,v4,v5] (.node [v130,v0,v34,v3,v8,v5] (.node [v130,v0,v34,v3,v4,v15] .nil .nil) .nil) (.node [v130,v0,v34,v273,v4,v5] .nil .nil)) (.node [v130,v0,v309,v3,v4,v5] (.node [v130,v0,v523,v2,v4,v5] (.node [v130,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v130,v0,v2,v163,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrl : everyKey (rowOK 4 tree_4) tree_5llrlrl = true := by decide +kernel
def tree_5llrlrr : BinaryTree (List W) := (.node [v524,v0,v1,v2,v8,v15] (.node [v524,v525,v0,v1,v4,v191] (.node [v524,v141,v525,v0,v1,v4] (.node [v526,v0,v1,v527,v3,v5] (.node [v528,v0,v34,v3,v4,v5] (.node [v529,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v524,v127,v525,v0,v1,v5] (.node [v530,v0,v1,v531,v3,v4] .nil .nil) .nil)) (.node [v524,v525,v0,v1,v212,v4] (.node [v524,v525,v0,v1,v188,v5] (.node [v524,v525,v0,v186,v4,v5] .nil .nil) .nil) (.node [v524,v525,v0,v1,v4,v5] .nil .nil))) (.node [v524,v134,v0,v1,v4,v5] (.node [v524,v525,v0,v1,v8,v5] (.node [v524,v525,v0,v1,v189,v5] (.node [v524,v525,v0,v1,v4,v15] .nil .nil) .nil) (.node [v524,v525,v0,v192,v4,v5] .nil .nil)) (.node [v524,v0,v186,v3,v4,v5] (.node [v524,v532,v0,v1,v4,v5] (.node [v524,v518,v0,v1,v4,v5] .nil .nil) .nil) (.node [v524,v0,v209,v3,v4,v5] .nil .nil)))) (.node [v533,v0,v1,v2,v3,v5] (.node [v534,v0,v1,v2,v3,v4] (.node [v524,v0,v1,v371,v4,v5] (.node [v524,v0,v1,v194,v4,v5] (.node [v524,v0,v1,v535,v4,v5] .nil .nil) .nil) (.node [v534,v129,v0,v1,v3,v4] .nil .nil)) (.node [v536,v0,v1,v2,v3,v330] (.node [v536,v0,v1,v2,v3,v319] (.node [v537,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v536,v0,v1,v2,v3,v160] .nil .nil))) (.node [v133,v0,v1,v2,v3,v5] (.node [v538,v150,v0,v1,v2,v5] (.node [v539,v0,v1,v2,v3,v5] (.node [v539,v151,v0,v1,v2,v5] .nil .nil) .nil) (.node [v538,v0,v1,v2,v3,v5] .nil .nil)) (.node [v127,v141,v0,v1,v2,v3] (.node [v127,v141,v0,v34,v1,v3] (.node [v127,v141,v129,v0,v1,v3] .nil .nil) .nil) (.node [v127,v141,v0,v1,v2,v8] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrr : everyKey (rowOK 4 tree_4) tree_5llrlrr = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := .node [v130,v0,v2,v374,v4,v5] tree_5llrlrl tree_5llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by
  change (_ && everyKey _ tree_5llrlrl && everyKey _ tree_5llrlrr) = true
  rw [ok_tree_5llrlrl, ok_tree_5llrlrr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v494,v495,v1,v2,v4,v281] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrll : BinaryTree (List W) := (.node [v127,v174,v175,v1,v3,v5] (.node [v127,v129,v0,v1,v8,v5] (.node [v127,v129,v0,v34,v3,v5] (.node [v127,v144,v0,v1,v2,v5] (.node [v127,v150,v0,v1,v2,v5] (.node [v127,v151,v0,v1,v2,v5] .nil .nil) .nil) (.node [v127,v129,v159,v0,v3,v5] (.node [v127,v154,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v127,v129,v0,v1,v3,v138] (.node [v127,v129,v0,v1,v3,v5] (.node [v127,v129,v0,v1,v213,v3] .nil .nil) .nil) (.node [v127,v129,v0,v1,v3,v15] .nil .nil))) (.node [v127,v168,v0,v1,v3,v5] (.node [v127,v540,v0,v1,v3,v5] (.node [v127,v16,v2,v3,v5,v171] (.node [v127,v16,v0,v34,v3,v5] .nil .nil) .nil) (.node [v127,v541,v0,v1,v2,v5] .nil .nil)) (.node [v127,v79,v0,v1,v3,v5] (.node [v127,v172,v0,v1,v3,v5] (.node [v127,v173,v0,v1,v3,v5] .nil .nil) .nil) (.node [v127,v79,v0,v1,v3,v15] .nil .nil)))) (.node [v127,v215,v0,v1,v2,v3] (.node [v127,v198,v0,v34,v3,v5] (.node [v127,v13,v1,v3,v5,v199] (.node [v127,v187,v0,v1,v2,v3] (.node [v127,v176,v0,v1,v3,v5] .nil .nil) .nil) (.node [v127,v542,v0,v1,v2,v5] (.node [v127,v543,v0,v2,v3,v5] .nil .nil) .nil)) (.node [v127,v196,v197,v2,v3,v5] (.node [v127,v196,v0,v34,v3,v5] (.node [v127,v178,v0,v2,v3,v5] .nil .nil) .nil) (.node [v127,v200,v0,v2,v3,v5] .nil .nil))) (.node [v127,v0,v376,v1,v2,v3] (.node [v127,v236,v1,v2,v3,v479] (.node [v127,v544,v0,v1,v2,v5] (.node [v127,v520,v1,v2,v545,v5] .nil .nil) .nil) (.node [v127,v0,v546,v1,v2,v3] .nil .nil)) (.node [v127,v0,v34,v1,v3,v5] (.node [v127,v0,v34,v246,v3,v5] (.node [v127,v0,v547,v1,v2,v5] .nil .nil) .nil) (.node [v127,v0,v34,v1,v3,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrll : everyKey (rowOK 4 tree_4) tree_5llrrll = true := by decide +kernel
def tree_5llrrlr : BinaryTree (List W) := (.node [v127,v0,v1,v548,v2,v3] (.node [v127,v0,v186,v2,v3,v5] (.node [v127,v0,v205,v1,v3,v5] (.node [v127,v0,v34,v3,v5,v247] (.node [v127,v0,v34,v3,v273,v5] (.node [v127,v0,v34,v257,v3,v5] .nil .nil) .nil) (.node [v127,v0,v105,v2,v3,v5] (.node [v127,v0,v276,v1,v3,v5] .nil .nil) .nil)) (.node [v127,v0,v282,v2,v3,v5] (.node [v127,v0,v210,v1,v3,v5] (.node [v127,v0,v279,v1,v3,v5] .nil .nil) .nil) (.node [v127,v0,v549,v2,v3,v5] .nil .nil))) (.node [v127,v0,v550,v2,v273,v5] (.node [v127,v0,v219,v1,v3,v5] (.node [v127,v0,v551,v1,v3,v5] (.node [v127,v0,v284,v1,v3,v5] .nil .nil) .nil) (.node [v127,v0,v378,v1,v2,v3] .nil .nil)) (.node [v127,v0,v253,v2,v3,v247] (.node [v127,v0,v185,v2,v3,v5] (.node [v127,v0,v552,v1,v2,v5] .nil .nil) .nil) (.node [v127,v0,v209,v2,v3,v5] .nil .nil)))) (.node [v127,v0,v1,v204,v3,v5] (.node [v127,v0,v1,v214,v3,v5] (.node [v127,v0,v1,v553,v2,v5] (.node [v127,v0,v1,v554,v555,v5] (.node [v127,v0,v1,v220,v2,v3] .nil .nil) .nil) (.node [v127,v0,v1,v556,v3,v5] .nil .nil)) (.node [v127,v0,v1,v258,v3,v557] (.node [v127,v0,v1,v211,v3,v5] (.node [v127,v0,v1,v558,v3,v5] .nil .nil) .nil) (.node [v127,v0,v1,v299,v3,v5] .nil .nil))) (.node [v127,v0,v1,v2,v559,v3] (.node [v127,v0,v1,v305,v3,v5] (.node [v127,v0,v1,v38,v3,v15] (.node [v127,v0,v1,v38,v3,v5] .nil .nil) .nil) (.node [v127,v0,v1,v309,v3,v5] .nil .nil)) (.node [v127,v0,v1,v2,v277,v15] (.node [v127,v0,v1,v2,v213,v3] (.node [v127,v0,v1,v2,v212,v3] .nil .nil) .nil) (.node [v127,v0,v1,v2,v560,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrlr : everyKey (rowOK 4 tree_4) tree_5llrrlr = true := by decide +kernel
def tree_5llrrl : BinaryTree (List W) := .node [v127,v0,v34,v1,v8,v5] tree_5llrrll tree_5llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by
  change (_ && everyKey _ tree_5llrrll && everyKey _ tree_5llrrlr) = true
  rw [ok_tree_5llrrll, ok_tree_5llrrlr]
  decide +kernel
def tree_5llrrrl : BinaryTree (List W) := (.node [v127,v0,v1,v2,v137,v5] (.node [v127,v0,v1,v2,v3,v191] (.node [v127,v0,v1,v2,v3,v386] (.node [v127,v0,v1,v2,v3,v233] (.node [v127,v0,v1,v2,v3,v156] (.node [v127,v0,v1,v2,v163,v5] .nil .nil) .nil) (.node [v127,v0,v1,v2,v3,v184] (.node [v127,v0,v1,v2,v3,v252] .nil .nil) .nil)) (.node [v127,v0,v1,v2,v3,v153] (.node [v127,v0,v1,v2,v3,v5] (.node [v127,v0,v1,v2,v3,v164] .nil .nil) .nil) (.node [v127,v0,v1,v2,v3,v138] .nil .nil))) (.node [v127,v0,v1,v2,v3,v190] (.node [v127,v0,v1,v2,v3,v281] (.node [v127,v0,v1,v2,v3,v380] (.node [v127,v0,v1,v2,v3,v223] .nil .nil) .nil) (.node [v127,v0,v1,v2,v3,v222] .nil .nil)) (.node [v127,v0,v1,v2,v321,v5] (.node [v127,v0,v1,v2,v3,v15] (.node [v127,v0,v1,v2,v3,v158] .nil .nil) .nil) (.node [v127,v0,v1,v2,v561,v5] .nil .nil)))) (.node [v127,v0,v1,v562,v3,v5] (.node [v127,v0,v1,v2,v8,v5] (.node [v127,v0,v1,v2,v139,v5] (.node [v127,v0,v1,v2,v563,v5] (.node [v127,v0,v1,v2,v564,v5] .nil .nil) .nil) (.node [v127,v0,v1,v2,v45,v5] (.node [v127,v0,v1,v2,v565,v5] .nil .nil) .nil)) (.node [v127,v0,v1,v356,v3,v5] (.node [v127,v0,v1,v357,v3,v5] (.node [v127,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v127,v0,v1,v566,v3,v5] .nil .nil))) (.node [v127,v0,v1,v3,v371,v5] (.node [v127,v0,v1,v207,v3,v5] (.node [v127,v0,v1,v216,v3,v5] (.node [v127,v0,v1,v225,v3,v5] .nil .nil) .nil) (.node [v127,v0,v1,v366,v3,v5] .nil .nil)) (.node [v127,v0,v182,v2,v3,v5] (.node [v127,v0,v192,v2,v3,v5] (.node [v127,v0,v1,v3,v368,v5] .nil .nil) .nil) (.node [v127,v0,v2,v3,v374,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrl : everyKey (rowOK 4 tree_4) tree_5llrrrl = true := by decide +kernel
def tree_5llrrrr : BinaryTree (List W) := (.node [v567,v0,v1,v2,v3,v4] (.node [v145,v129,v0,v1,v3,v5] (.node [v568,v0,v1,v2,v3,v5] (.node [v569,v0,v1,v2,v3,v5] (.node [v569,v0,v1,v2,v194,v5] (.node [v570,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v571,v0,v1,v2,v3,v5] (.node [v572,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v573,v0,v1,v2,v3,v5] (.node [v574,v0,v1,v2,v3,v5] (.node [v575,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v145,v141,v0,v1,v2,v3] .nil .nil))) (.node [v576,v0,v1,v2,v3,v5] (.node [v145,v0,v1,v2,v3,v5] (.node [v145,v0,v1,v2,v277,v15] (.node [v145,v0,v34,v1,v3,v5] .nil .nil) .nil) (.node [v145,v0,v1,v2,v3,v15] .nil .nil)) (.node [v577,v0,v1,v2,v3,v4] (.node [v577,v151,v0,v1,v2,v4] (.node [v578,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v567,v150,v0,v1,v2,v4] .nil .nil)))) (.node [v141,v129,v0,v1,v4,v15] (.node [v141,v18,v0,v1,v2,v4] (.node [v141,v151,v0,v1,v2,v4] (.node [v579,v0,v1,v2,v3,v4] (.node [v580,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v141,v150,v0,v1,v2,v4] .nil .nil)) (.node [v141,v129,v0,v1,v3,v4] (.node [v141,v129,v0,v34,v3,v4] (.node [v141,v129,v159,v0,v3,v4] .nil .nil) .nil) (.node [v141,v129,v0,v1,v3,v8] .nil .nil))) (.node [v141,v168,v0,v1,v3,v4] (.node [v141,v581,v0,v1,v3,v4] (.node [v141,v16,v2,v3,v4,v171] (.node [v141,v16,v0,v34,v3,v4] .nil .nil) .nil) (.node [v141,v582,v0,v1,v2,v4] .nil .nil)) (.node [v141,v79,v0,v1,v3,v4] (.node [v141,v172,v0,v1,v3,v4] (.node [v141,v173,v0,v1,v3,v4] .nil .nil) .nil) (.node [v141,v79,v0,v1,v4,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrr : everyKey (rowOK 4 tree_4) tree_5llrrrr = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := .node [v570,v0,v1,v2,v163,v5] tree_5llrrrl tree_5llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by
  change (_ && everyKey _ tree_5llrrrl && everyKey _ tree_5llrrrr) = true
  rw [ok_tree_5llrrrl, ok_tree_5llrrrr]
  decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v127,v0,v1,v2,v194,v5] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v127,v141,v0,v1,v2,v15] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v583,v0,v1,v2,v3,v5] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrllll : BinaryTree (List W) := (.node [v141,v0,v34,v1,v4,v15] (.node [v141,v520,v1,v2,v545,v4] (.node [v141,v178,v0,v2,v3,v4] (.node [v141,v13,v1,v3,v4,v199] (.node [v141,v183,v0,v1,v2,v3] (.node [v141,v176,v0,v1,v3,v4] .nil .nil) .nil) (.node [v141,v198,v0,v34,v3,v4] (.node [v141,v584,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v141,v200,v0,v2,v3,v4] (.node [v141,v196,v197,v2,v3,v4] (.node [v141,v196,v0,v34,v3,v4] .nil .nil) .nil) (.node [v141,v217,v0,v1,v2,v3] .nil .nil))) (.node [v141,v0,v585,v1,v2,v4] (.node [v141,v0,v586,v1,v2,v3] (.node [v141,v228,v1,v2,v3,v230] (.node [v141,v587,v0,v1,v2,v4] .nil .nil) .nil) (.node [v141,v0,v377,v1,v2,v3] .nil .nil)) (.node [v141,v0,v34,v1,v3,v4] (.node [v141,v0,v34,v246,v3,v4] (.node [v141,v0,v34,v498,v3,v4] .nil .nil) .nil) (.node [v141,v0,v34,v1,v3,v8] .nil .nil)))) (.node [v141,v0,v186,v2,v3,v4] (.node [v141,v0,v105,v2,v3,v4] (.node [v141,v0,v34,v3,v273,v4] (.node [v141,v0,v34,v257,v3,v4] (.node [v141,v0,v34,v511,v3,v4] .nil .nil) .nil) (.node [v141,v0,v276,v1,v3,v4] (.node [v141,v0,v34,v3,v4,v247] .nil .nil) .nil)) (.node [v141,v0,v210,v1,v3,v4] (.node [v141,v0,v279,v1,v3,v4] (.node [v141,v0,v205,v1,v3,v4] .nil .nil) .nil) (.node [v141,v0,v282,v2,v3,v4] .nil .nil))) (.node [v141,v0,v379,v1,v2,v3] (.node [v141,v0,v588,v1,v3,v4] (.node [v141,v0,v284,v1,v3,v4] (.node [v141,v0,v589,v1,v3,v4] .nil .nil) .nil) (.node [v141,v0,v219,v1,v3,v4] .nil .nil)) (.node [v141,v0,v590,v2,v3,v4] (.node [v141,v0,v591,v1,v2,v4] (.node [v141,v0,v550,v2,v273,v4] .nil .nil) .nil) (.node [v141,v0,v246,v2,v3,v434] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllll : everyKey (rowOK 4 tree_4) tree_5lrllll = true := by decide +kernel
def tree_5lrlllr : BinaryTree (List W) := (.node [v141,v0,v1,v2,v3,v241] (.node [v141,v0,v1,v204,v3,v4] (.node [v141,v0,v1,v214,v3,v4] (.node [v141,v0,v1,v218,v2,v3] (.node [v141,v0,v1,v146,v2,v3] (.node [v141,v0,v209,v2,v3,v4] .nil .nil) .nil) (.node [v141,v0,v1,v592,v2,v4] (.node [v141,v0,v1,v554,v555,v4] .nil .nil) .nil)) (.node [v141,v0,v1,v211,v3,v4] (.node [v141,v0,v1,v293,v3,v436] (.node [v141,v0,v1,v593,v3,v4] .nil .nil) .nil) (.node [v141,v0,v1,v299,v3,v4] .nil .nil))) (.node [v141,v0,v1,v2,v594,v8] (.node [v141,v0,v1,v309,v3,v4] (.node [v141,v0,v1,v38,v4,v15] (.node [v141,v0,v1,v38,v3,v4] .nil .nil) .nil) (.node [v141,v0,v1,v2,v188,v3] .nil .nil)) (.node [v141,v0,v1,v2,v163,v4] (.node [v141,v0,v1,v2,v194,v4] (.node [v141,v0,v1,v2,v595,v4] .nil .nil) .nil) (.node [v141,v0,v1,v2,v3,v166] .nil .nil)))) (.node [v141,v0,v1,v2,v3,v224] (.node [v141,v0,v1,v2,v3,v155] (.node [v141,v0,v1,v2,v3,v165] (.node [v141,v0,v1,v2,v3,v195] (.node [v141,v0,v1,v2,v3,v43] .nil .nil) .nil) (.node [v141,v0,v1,v2,v3,v4] .nil .nil)) (.node [v141,v0,v1,v2,v3,v381] (.node [v141,v0,v1,v2,v3,v221] (.node [v141,v0,v1,v2,v3,v189] .nil .nil) .nil) (.node [v141,v0,v1,v2,v3,v382] .nil .nil))) (.node [v141,v0,v1,v2,v596,v4] (.node [v141,v0,v1,v2,v3,v8] (.node [v141,v0,v1,v2,v3,v53] (.node [v141,v0,v1,v2,v3,v193] .nil .nil) .nil) (.node [v141,v0,v1,v2,v322,v4] .nil .nil)) (.node [v141,v0,v1,v2,v597,v4] (.node [v141,v0,v1,v2,v598,v4] (.node [v141,v0,v1,v2,v599,v4] .nil .nil) .nil) (.node [v141,v0,v1,v2,v600,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllr : everyKey (rowOK 4 tree_4) tree_5lrlllr = true := by decide +kernel
def tree_5lrlll : BinaryTree (List W) := .node [v141,v0,v185,v2,v3,v4] tree_5lrllll tree_5lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by
  change (_ && everyKey _ tree_5lrllll && everyKey _ tree_5lrlllr) = true
  rw [ok_tree_5lrllll, ok_tree_5lrlllr]
  decide +kernel
def tree_5lrllrl : BinaryTree (List W) := (.node [v147,v129,v0,v1,v3,v4] (.node [v141,v0,v1,v3,v601,v4] (.node [v141,v0,v1,v225,v3,v4] (.node [v141,v0,v1,v2,v8,v15] (.node [v141,v0,v1,v2,v4,v15] (.node [v141,v0,v1,v2,v4,v45] .nil .nil) .nil) (.node [v141,v0,v1,v602,v3,v4] (.node [v141,v0,v1,v356,v3,v4] .nil .nil) .nil)) (.node [v141,v0,v1,v366,v3,v4] (.node [v141,v0,v1,v207,v3,v4] (.node [v141,v0,v1,v216,v3,v4] .nil .nil) .nil) (.node [v141,v0,v1,v3,v371,v4] .nil .nil))) (.node [v141,v0,v2,v3,v374,v4] (.node [v141,v0,v192,v2,v3,v4] (.node [v141,v0,v603,v2,v3,v4] (.node [v141,v0,v1,v3,v4,v368] .nil .nil) .nil) (.node [v141,v0,v182,v2,v3,v4] .nil .nil)) (.node [v604,v0,v1,v2,v194,v4] (.node [v605,v0,v1,v2,v3,v4] (.node [v605,v0,v1,v2,v163,v4] .nil .nil) .nil) (.node [v604,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v151,v0,v209,v2,v4,v5] (.node [v606,v0,v1,v2,v4,v5] (.node [v607,v0,v1,v2,v4,v15] (.node [v608,v0,v1,v2,v4,v15] (.node [v147,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v606,v0,v34,v1,v4,v5] (.node [v609,v0,v1,v2,v8,v5] .nil .nil) .nil)) (.node [v151,v200,v0,v2,v4,v5] (.node [v151,v13,v1,v4,v5,v199] (.node [v151,v129,v0,v1,v4,v5] .nil .nil) .nil) (.node [v151,v0,v34,v1,v4,v5] .nil .nil))) (.node [v151,v0,v1,v2,v8,v5] (.node [v151,v0,v1,v2,v4,v5] (.node [v151,v0,v1,v2,v4,v386] (.node [v151,v0,v1,v2,v195,v5] .nil .nil) .nil) (.node [v151,v0,v1,v2,v4,v15] .nil .nil)) (.node [v150,v176,v0,v1,v4,v5] (.node [v150,v16,v2,v4,v5,v171] (.node [v150,v129,v0,v1,v4,v5] .nil .nil) .nil) (.node [v150,v0,v34,v1,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrl : everyKey (rowOK 4 tree_4) tree_5lrllrl = true := by decide +kernel
def tree_5lrllrr : BinaryTree (List W) := (.node [v610,v0,v1,v2,v3,v4] (.node [v152,v0,v1,v2,v3,v243] (.node [v149,v0,v34,v3,v4,v5] (.node [v150,v0,v1,v2,v4,v5] (.node [v150,v0,v1,v2,v4,v164] (.node [v150,v0,v1,v2,v165,v5] .nil .nil) .nil) (.node [v150,v0,v1,v2,v8,v5] (.node [v150,v0,v1,v2,v4,v15] .nil .nil) .nil)) (.node [v611,v0,v1,v2,v8,v5] (.node [v612,v0,v1,v2,v8,v5] (.node [v149,v0,v1,v2,v4,v15] .nil .nil) .nil) (.node [v613,v0,v1,v2,v4,v5] .nil .nil))) (.node [v18,v0,v1,v2,v277,v4] (.node [v614,v0,v1,v2,v4,v5] (.node [v152,v0,v1,v2,v8,v5] (.node [v152,v0,v1,v2,v4,v15] .nil .nil) .nil) (.node [v615,v0,v1,v2,v4,v5] .nil .nil)) (.node [v18,v0,v1,v2,v4,v5] (.node [v18,v0,v1,v2,v4] (.node [v18,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v18,v0,v1,v2,v4,v15] .nil .nil)))) (.node [v144,v0,v1,v2,v5] (.node [v616,v0,v1,v2,v3,v4] (.node [v617,v0,v1,v2,v3,v4] (.node [v618,v0,v1,v2,v3,v4] (.node [v619,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v620,v0,v1,v2,v3,v4] .nil .nil)) (.node [v144,v0,v1,v2,v4,v5] (.node [v144,v0,v1,v2,v3,v5] (.node [v144,v0,v1,v2,v594,v5] .nil .nil) .nil) (.node [v144,v0,v1,v2,v8,v5] .nil .nil))) (.node [v154,v0,v1,v2,v3,v8] (.node [v154,v0,v1,v2,v594,v8] (.node [v154,v0,v34,v1,v3,v4] (.node [v154,v129,v0,v1,v3,v4] .nil .nil) .nil) (.node [v154,v0,v1,v2,v3,v4] .nil .nil)) (.node [v621,v0,v34,v3,v4,v5] (.node [v622,v0,v34,v3,v4,v5] (.node [v623,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v624,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrr : everyKey (rowOK 4 tree_4) tree_5lrllrr = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := .node [v150,v0,v1,v309,v4,v5] tree_5lrllrl tree_5lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by
  change (_ && everyKey _ tree_5lrllrl && everyKey _ tree_5lrllrr) = true
  rw [ok_tree_5lrllrl, ok_tree_5lrllrr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v141,v0,v1,v2,v625,v4] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrll : BinaryTree (List W) := (.node [v129,v159,v0,v3,v4,v5] (.node [v626,v0,v34,v3,v4,v5] (.node [v627,v0,v34,v3,v4,v5] (.node [v628,v0,v34,v3,v4,v5] (.node [v629,v0,v1,v269,v4,v5] (.node [v629,v0,v1,v213,v3,v4] .nil .nil) .nil) (.node [v628,v0,v1,v3,v630,v5] (.node [v628,v0,v185,v3,v4,v5] .nil .nil) .nil)) (.node [v157,v0,v1,v3,v4,v5] (.node [v631,v0,v1,v3,v4,v5] (.node [v632,v0,v1,v3,v4,v138] .nil .nil) .nil) (.node [v157,v0,v1,v3,v4,v15] .nil .nil))) (.node [v129,v633,v0,v1,v3,v4] (.node [v129,v16,v3,v4,v5,v171] (.node [v626,v634,v1,v3,v4,v5] (.node [v626,v0,v209,v3,v4,v5] .nil .nil) .nil) (.node [v129,v635,v0,v1,v3,v5] .nil .nil)) (.node [v129,v187,v0,v1,v3,v4] (.node [v129,v183,v0,v1,v3,v5] (.node [v129,v169,v0,v1,v3,v4] .nil .nil) .nil) (.node [v129,v159,v0,v213,v3,v4] .nil .nil)))) (.node [v129,v29,v0,v3,v4,v5] (.node [v129,v636,v0,v3,v4,v5] (.node [v129,v159,v0,v3,v8,v5] (.node [v129,v159,v0,v3,v4,v15] (.node [v129,v159,v0,v3,v4,v138] .nil .nil) .nil) (.node [v129,v178,v0,v3,v4,v5] (.node [v129,v637,v0,v3,v4,v5] .nil .nil) .nil)) (.node [v129,v217,v0,v1,v3,v5] (.node [v129,v200,v0,v3,v4,v5] (.node [v129,v196,v197,v3,v4,v5] .nil .nil) .nil) (.node [v129,v215,v0,v1,v3,v4] .nil .nil))) (.node [v129,v0,v376,v1,v3,v4] (.node [v129,v236,v1,v3,v4,v479] (.node [v129,v228,v1,v3,v230,v5] (.node [v129,v520,v1,v545,v4,v5] .nil .nil) .nil) (.node [v129,v0,v377,v1,v3,v5] .nil .nil)) (.node [v129,v0,v34,v3,v4,v138] (.node [v129,v0,v34,v3,v4,v5] (.node [v129,v0,v34,v213,v3,v4] .nil .nil) .nil) (.node [v129,v0,v34,v3,v4,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrll : everyKey (rowOK 4 tree_4) tree_5lrlrll = true := by decide +kernel
def tree_5lrlrlr : BinaryTree (List W) := (.node [v129,v0,v1,v638,v4,v5] (.node [v129,v0,v185,v3,v4,v5] (.node [v129,v0,v379,v1,v3,v5] (.node [v129,v0,v639,v3,v4,v5] (.node [v129,v0,v105,v3,v4,v5] (.node [v129,v0,v640,v3,v4,v5] .nil .nil) .nil) (.node [v129,v0,v186,v3,v4,v5] (.node [v129,v0,v282,v3,v4,v5] .nil .nil) .nil)) (.node [v129,v0,v641,v3,v4,v5] (.node [v129,v0,v550,v273,v4,v5] (.node [v129,v0,v378,v1,v3,v4] .nil .nil) .nil) (.node [v129,v0,v246,v3,v434,v5] .nil .nil))) (.node [v129,v0,v1,v220,v3,v4] (.node [v129,v0,v209,v3,v4,v5] (.node [v129,v0,v642,v3,v4,v5] (.node [v129,v0,v253,v3,v4,v247] .nil .nil) .nil) (.node [v129,v0,v1,v218,v3,v5] .nil .nil)) (.node [v129,v0,v1,v212,v3,v4] (.node [v129,v0,v1,v188,v3,v5] (.node [v129,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v129,v0,v1,v360,v8,v5] .nil .nil)))) (.node [v129,v0,v1,v194,v4,v5] (.node [v129,v0,v1,v643,v3,v4] (.node [v129,v0,v1,v298,v3,v4] (.node [v129,v0,v1,v213,v3,v8] (.node [v129,v0,v1,v213,v3,v4] .nil .nil) .nil) (.node [v129,v0,v1,v61,v3,v4] .nil .nil)) (.node [v129,v0,v1,v594,v8,v5] (.node [v129,v0,v1,v644,v3,v4] (.node [v129,v0,v1,v645,v3,v5] .nil .nil) .nil) (.node [v129,v0,v1,v277,v4,v15] .nil .nil))) (.node [v129,v0,v1,v3,v243,v160] (.node [v129,v0,v1,v3,v283,v4] (.node [v129,v0,v1,v163,v4,v5] (.node [v129,v0,v1,v364,v4,v5] .nil .nil) .nil) (.node [v129,v0,v1,v3,v161,v4] .nil .nil)) (.node [v129,v0,v1,v3,v43,v5] (.node [v129,v0,v1,v3,v241,v5] (.node [v129,v0,v1,v3,v166,v5] .nil .nil) .nil) (.node [v129,v0,v1,v3,v195,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlr : everyKey (rowOK 4 tree_4) tree_5lrlrlr = true := by decide +kernel
def tree_5lrlrl : BinaryTree (List W) := .node [v129,v0,v34,v3,v8,v5] tree_5lrlrll tree_5lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by
  change (_ && everyKey _ tree_5lrlrll && everyKey _ tree_5lrlrlr) = true
  rw [ok_tree_5lrlrll, ok_tree_5lrlrlr]
  decide +kernel
def tree_5lrlrrl : BinaryTree (List W) := (.node [v129,v0,v1,v3,v4,v380] (.node [v129,v0,v1,v3,v4,v646] (.node [v129,v0,v1,v3,v4,v647] (.node [v129,v0,v1,v3,v4,v233] (.node [v129,v0,v1,v3,v4,v156] (.node [v129,v0,v1,v3,v165,v5] .nil .nil) .nil) (.node [v129,v0,v1,v3,v4,v184] (.node [v129,v0,v1,v3,v4,v252] .nil .nil) .nil)) (.node [v129,v0,v1,v3,v4,v164] (.node [v129,v0,v1,v3,v4,v648] (.node [v129,v0,v1,v3,v4,v386] .nil .nil) .nil) (.node [v129,v0,v1,v3,v4,v5] .nil .nil))) (.node [v129,v0,v1,v3,v4,v264] (.node [v129,v0,v1,v3,v4,v263] (.node [v129,v0,v1,v3,v4,v153] (.node [v129,v0,v1,v3,v4,v649] .nil .nil) .nil) (.node [v129,v0,v1,v3,v4,v650] .nil .nil)) (.node [v129,v0,v1,v3,v4,v191] (.node [v129,v0,v1,v3,v4,v138] (.node [v129,v0,v1,v3,v4,v262] .nil .nil) .nil) (.node [v129,v0,v1,v3,v4,v223] .nil .nil)))) (.node [v129,v0,v1,v3,v189,v5] (.node [v129,v0,v1,v3,v4,v15] (.node [v129,v0,v1,v3,v4,v190] (.node [v129,v0,v1,v3,v4,v222] (.node [v129,v0,v1,v3,v4,v281] .nil .nil) .nil) (.node [v129,v0,v1,v3,v4,v158] (.node [v129,v0,v1,v3,v4,v162] .nil .nil) .nil)) (.node [v129,v0,v1,v3,v155,v5] (.node [v129,v0,v1,v3,v651,v5] (.node [v129,v0,v1,v3,v4,v52] .nil .nil) .nil) (.node [v129,v0,v1,v3,v652,v5] .nil .nil))) (.node [v129,v0,v1,v3,v193,v5] (.node [v129,v0,v1,v3,v382,v5] (.node [v129,v0,v1,v3,v381,v5] (.node [v129,v0,v1,v3,v221,v5] .nil .nil) .nil) (.node [v129,v0,v1,v3,v224,v5] .nil .nil)) (.node [v129,v0,v1,v3,v8,v5] (.node [v129,v0,v1,v3,v53,v5] (.node [v129,v0,v1,v3,v653,v5] .nil .nil) .nil) (.node [v129,v0,v1,v3,v8,v138] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrl : everyKey (rowOK 4 tree_4) tree_5lrlrrl = true := by decide +kernel
def tree_5lrlrrr : BinaryTree (List W) := (.node [v654,v0,v1,v3,v4,v5] (.node [v129,v0,v655,v3,v4,v5] (.node [v129,v0,v1,v8,v5,v15] (.node [v129,v0,v1,v269,v8,v5] (.node [v129,v0,v1,v270,v4,v5] (.node [v129,v0,v1,v656,v4,v5] .nil .nil) .nil) (.node [v129,v0,v1,v4,v8,v15] (.node [v129,v0,v1,v4,v45,v5] .nil .nil) .nil)) (.node [v129,v0,v657,v3,v4,v5] (.node [v129,v0,v192,v3,v4,v5] (.node [v129,v0,v1,v8,v15] .nil .nil) .nil) (.node [v129,v0,v182,v3,v4,v5] .nil .nil))) (.node [v658,v0,v1,v3,v4,v5] (.node [v659,v0,v1,v3,v4,v5] (.node [v660,v0,v1,v3,v4,v5] (.node [v129,v0,v3,v374,v4,v5] .nil .nil) .nil) (.node [v661,v0,v1,v3,v4,v5] .nil .nil)) (.node [v22,v0,v1,v3,v4,v15] (.node [v22,v0,v1,v3,v4,v5] (.node [v662,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v663,v0,v1,v3,v4,v5] .nil .nil)))) (.node [v16,v0,v34,v3,v4,v15] (.node [v664,v0,v34,v3,v4,v5] (.node [v665,v0,v1,v3,v4,v5] (.node [v666,v0,v1,v3,v4,v5] (.node [v667,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v664,v405,v0,v2,v3,v4] .nil .nil)) (.node [v16,v668,v34,v3,v4,v5] (.node [v16,v196,v34,v3,v4,v5] (.node [v16,v176,v3,v4,v5,v171] .nil .nil) .nil) (.node [v16,v0,v34,v3,v4,v5] .nil .nil))) (.node [v16,v34,v3,v4,v5,v171] (.node [v16,v0,v309,v3,v4,v5] (.node [v16,v0,v1,v2,v8,v15] (.node [v16,v0,v34,v3,v8,v5] .nil .nil) .nil) (.node [v16,v34,v3,v4,v5,v452] .nil .nil)) (.node [v16,v2,v163,v4,v5,v171] (.node [v16,v2,v71,v3,v4,v5] (.node [v16,v309,v3,v4,v5,v171] .nil .nil) .nil) (.node [v16,v2,v3,v165,v5,v171] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrr : everyKey (rowOK 4 tree_4) tree_5lrlrrr = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := .node [v129,v0,v1,v3,v8,v15] tree_5lrlrrl tree_5lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by
  change (_ && everyKey _ tree_5lrlrrl && everyKey _ tree_5lrlrrr) = true
  rw [ok_tree_5lrlrrl, ok_tree_5lrlrrr]
  decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v129,v0,v1,v3,v669,v5] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v670,v0,v1,v2,v3,v4] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrlll : BinaryTree (List W) := (.node [v633,v0,v1,v2,v3,v4] (.node [v671,v0,v34,v3,v4,v5] (.node [v672,v0,v34,v3,v4,v5] (.node [v16,v2,v3,v4,v15,v171] (.node [v16,v2,v3,v4,v5,v171] (.node [v16,v2,v3,v4,v5,v452] .nil .nil) .nil) (.node [v673,v0,v34,v3,v4,v5] (.node [v16,v2,v3,v8,v5,v171] .nil .nil) .nil)) (.node [v674,v0,v1,v3,v4,v5] (.node [v675,v0,v1,v3,v4,v5] (.node [v676,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v677,v0,v34,v3,v4,v5] .nil .nil))) (.node [v678,v0,v34,v3,v4,v5] (.node [v540,v0,v1,v3,v4,v5] (.node [v581,v0,v1,v3,v4,v5] (.node [v679,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v680,v0,v1,v3,v4,v5] .nil .nil)) (.node [v635,v0,v1,v2,v3,v5] (.node [v681,v0,v1,v2,v3,v5] (.node [v682,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v683,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v684,v0,v1,v3,v4,v5] (.node [v525,v0,v1,v269,v4,v5] (.node [v525,v0,v105,v3,v4,v5] (.node [v525,v134,v0,v1,v4,v5] (.node [v169,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v525,v0,v1,v213,v3,v4] (.node [v525,v0,v1,v2,v8,v15] .nil .nil) .nil)) (.node [v541,v0,v1,v2,v4,v15] (.node [v582,v0,v1,v2,v8,v5] (.node [v525,v0,v1,v596,v4,v5] .nil .nil) .nil) (.node [v685,v0,v1,v2,v4,v5] .nil .nil))) (.node [v168,v159,v0,v3,v4,v5] (.node [v686,v0,v1,v3,v4,v5] (.node [v687,v0,v1,v3,v4,v5] (.node [v688,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v686,v0,v3,v374,v4,v5] .nil .nil)) (.node [v168,v0,v1,v689,v3,v4] (.node [v168,v0,v550,v273,v4,v5] (.node [v168,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v168,v0,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlll : everyKey (rowOK 4 tree_4) tree_5lrrlll = true := by decide +kernel
def tree_5lrrllr : BinaryTree (List W) := (.node [v409,v0,v1,v2,v8,v15] (.node [v173,v0,v246,v3,v434,v5] (.node [v463,v0,v1,v501,v3,v5] (.node [v168,v0,v192,v3,v4,v5] (.node [v168,v0,v1,v3,v8,v5] (.node [v168,v0,v1,v3,v4,v15] .nil .nil) .nil) (.node [v463,v0,v185,v3,v4,v5] (.node [v463,v98,v0,v1,v3,v5] .nil .nil) .nil)) (.node [v690,v0,v1,v3,v4,v5] (.node [v463,v0,v1,v3,v630,v5] (.node [v463,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v691,v0,v1,v3,v4,v5] .nil .nil))) (.node [v409,v135,v0,v1,v3,v4] (.node [v173,v0,v1,v3,v4,v15] (.node [v173,v0,v1,v3,v4,v5] (.node [v173,v0,v1,v3,v4,v252] .nil .nil) .nil) (.node [v173,v0,v1,v3,v8,v5] .nil .nil)) (.node [v409,v0,v1,v484,v3,v4] (.node [v409,v0,v209,v3,v4,v5] (.node [v409,v0,v186,v3,v4,v5] .nil .nil) .nil) (.node [v409,v0,v1,v38,v3,v4] .nil .nil)))) (.node [v692,v0,v1,v3,v4,v5] (.node [v693,v0,v1,v3,v4,v5] (.node [v409,v0,v1,v3,v4,v191] (.node [v409,v0,v1,v3,v4,v138] (.node [v409,v0,v1,v194,v4,v5] .nil .nil) .nil) (.node [v409,v0,v1,v3,v4,v190] .nil .nil)) (.node [v694,v0,v1,v3,v4,v5] (.node [v695,v0,v1,v3,v4,v281] (.node [v695,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v694,v0,v1,v3,v4,v222] .nil .nil))) (.node [v172,v0,v1,v3,v43,v5] (.node [v172,v0,v253,v3,v4,v247] (.node [v172,v0,v34,v3,v4,v5] (.node [v172,v159,v0,v3,v4,v5] .nil .nil) .nil) (.node [v172,v0,v1,v258,v3,v4] .nil .nil)) (.node [v172,v0,v1,v3,v4,v15] (.node [v172,v0,v1,v3,v4,v138] (.node [v172,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v172,v0,v1,v3,v8,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllr : everyKey (rowOK 4 tree_4) tree_5lrrllr = true := by decide +kernel
def tree_5lrrll : BinaryTree (List W) := .node [v168,v0,v1,v3,v4,v266] tree_5lrrlll tree_5lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by
  change (_ && everyKey _ tree_5lrrlll && everyKey _ tree_5lrrllr) = true
  rw [ok_tree_5lrrlll, ok_tree_5lrrllr]
  decide +kernel
def tree_5lrrlrl : BinaryTree (List W) := (.node [v174,v175,v1,v3,v4,v5] (.node [v79,v0,v1,v3,v8,v15] (.node [v79,v0,v1,v277,v4,v15] (.node [v79,v0,v1,v258,v3,v4] (.node [v79,v0,v19,v3,v4,v15] (.node [v79,v0,v19,v3,v4,v5] .nil .nil) .nil) (.node [v79,v0,v1,v2,v8,v15] (.node [v79,v0,v1,v38,v3,v4] .nil .nil) .nil)) (.node [v79,v0,v1,v3,v4,v15] (.node [v79,v0,v1,v3,v4,v191] (.node [v79,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v79,v0,v1,v3,v8,v5] .nil .nil))) (.node [v79,v0,v60,v3,v4,v15] (.node [v79,v0,v1,v8,v15] (.node [v79,v0,v1,v8,v5,v15] (.node [v79,v0,v1,v4,v8,v15] .nil .nil) .nil) (.node [v79,v0,v60,v3,v4,v5] .nil .nil)) (.node [v174,v0,v1,v2,v8,v15] (.node [v174,v0,v209,v3,v4,v5] (.node [v696,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v174,v634,v1,v3,v4,v5] .nil .nil)))) (.node [v177,v0,v1,v3,v4,v5] (.node [v176,v0,v1,v3,v4,v164] (.node [v174,v1,v72,v3,v4,v5] (.node [v174,v175,v1,v3,v8,v5] (.node [v174,v175,v1,v3,v4,v15] .nil .nil) .nil) (.node [v176,v0,v1,v3,v165,v5] (.node [v176,v0,v1,v163,v4,v5] .nil .nil) .nil)) (.node [v176,v0,v1,v3,v8,v5] (.node [v176,v0,v1,v3,v4,v15] (.node [v176,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v110,v0,v1,v2,v8,v15] .nil .nil))) (.node [v697,v0,v1,v3,v4,v5] (.node [v167,v0,v1,v3,v8,v5] (.node [v167,v0,v1,v3,v4,v5] (.node [v177,v0,v1,v3,v4,v15] .nil .nil) .nil) (.node [v698,v0,v1,v3,v4,v5] .nil .nil)) (.node [v181,v0,v1,v3,v4,v15] (.node [v181,v0,v1,v3,v4,v5] (.node [v699,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v181,v0,v1,v3,v8,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrl : everyKey (rowOK 4 tree_4) tree_5lrrlrl = true := by decide +kernel
def tree_5lrrlrr : BinaryTree (List W) := (.node [v700,v0,v1,v2,v3,v5] (.node [v98,v0,v1,v2,v3,v5] (.node [v135,v0,v1,v2,v3,v4] (.node [v179,v0,v1,v3,v8,v5] (.node [v179,v0,v1,v3,v4,v5] (.node [v180,v0,v1,v3,v4,v15] .nil .nil) .nil) (.node [v135,v0,v1,v258,v3,v4] (.node [v701,v175,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v135,v0,v1,v3,v4,v557] (.node [v135,v0,v1,v3,v4,v5] (.node [v135,v0,v1,v3,v4] .nil .nil) .nil) (.node [v98,v0,v1,v293,v3,v5] .nil .nil))) (.node [v134,v0,v1,v2,v4,v5] (.node [v98,v0,v1,v3,v5] (.node [v98,v0,v1,v3,v436,v5] (.node [v98,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v134,v0,v1,v554,v4,v5] .nil .nil)) (.node [v134,v0,v1,v4,v5] (.node [v134,v0,v1,v555,v4,v5] (.node [v134,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v702,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v703,v0,v1,v2,v3,v4] (.node [v183,v0,v1,v2,v3,v190] (.node [v183,v0,v1,v554,v555,v5] (.node [v183,v0,v34,v1,v3,v5] (.node [v183,v187,v0,v1,v2,v3] .nil .nil) .nil) (.node [v183,v0,v1,v2,v3,v5] .nil .nil)) (.node [v704,v0,v1,v2,v3,v4] (.node [v705,v0,v1,v2,v3,v5] (.node [v183,v0,v1,v2,v3,v15] .nil .nil) .nil) (.node [v706,v0,v1,v2,v3,v5] .nil .nil))) (.node [v187,v0,v1,v2,v3,v8] (.node [v187,v0,v1,v2,v3,v4] (.node [v187,v0,v1,v554,v555,v4] (.node [v187,v0,v34,v1,v3,v4] .nil .nil) .nil) (.node [v187,v0,v1,v2,v3,v193] .nil .nil)) (.node [v159,v29,v0,v3,v4,v5] (.node [v707,v0,v1,v2,v3,v4] (.node [v708,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v159,v0,v1,v2,v8,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrr : everyKey (rowOK 4 tree_4) tree_5lrrlrr = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := .node [v180,v0,v1,v3,v4,v5] tree_5lrrlrl tree_5lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by
  change (_ && everyKey _ tree_5lrrlrl && everyKey _ tree_5lrrlrr) = true
  rw [ok_tree_5lrrlrl, ok_tree_5lrrlrr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v172,v0,v182,v3,v4,v5] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrll : BinaryTree (List W) := (.node [v543,v0,v2,v3,v4,v5] (.node [v13,v209,v3,v4,v5,v199] (.node [v709,v0,v356,v3,v4,v5] (.node [v159,v0,v366,v3,v4,v5] (.node [v159,v0,v216,v3,v4,v5] (.node [v159,v0,v2,v3,v4,v138] .nil .nil) .nil) (.node [v709,v0,v2,v3,v4,v5] (.node [v710,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v13,v0,v209,v3,v4,v5] (.node [v13,v200,v3,v4,v5,v199] (.node [v711,v0,v2,v3,v4,v247] .nil .nil) .nil) (.node [v13,v0,v1,v2,v8,v15] .nil .nil))) (.node [v13,v1,v3,v4,v5,v452] (.node [v13,v1,v3,v195,v5,v199] (.node [v13,v1,v194,v4,v5,v199] (.node [v13,v1,v72,v3,v4,v5] .nil .nil) .nil) (.node [v13,v1,v3,v4,v386,v199] .nil .nil)) (.node [v13,v1,v3,v8,v5,v199] (.node [v13,v1,v3,v4,v15,v199] (.node [v13,v1,v3,v4,v5,v199] .nil .nil) .nil) (.node [v712,v1,v3,v4,v5,v199] .nil .nil)))) (.node [v713,v0,v34,v3,v4,v5] (.node [v509,v136,v0,v2,v4,v5] (.node [v714,v0,v1,v2,v3,v5] (.node [v715,v0,v1,v2,v3,v5] (.node [v716,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v717,v0,v1,v2,v3,v4] (.node [v718,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v542,v0,v1,v2,v4,v15] (.node [v584,v0,v1,v2,v8,v5] (.node [v509,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v719,v0,v1,v2,v4,v5] .nil .nil))) (.node [v198,v0,v34,v3,v8,v5] (.node [v198,v0,v34,v3,v4,v5] (.node [v198,v0,v34,v246,v3,v5] (.node [v198,v100,v0,v2,v3,v5] .nil .nil) .nil) (.node [v198,v0,v34,v3,v4,v15] .nil .nil)) (.node [v198,v0,v211,v3,v4,v5] (.node [v198,v0,v1,v2,v8,v15] (.node [v198,v0,v506,v2,v3,v5] .nil .nil) .nil) (.node [v198,v0,v2,v3,v720,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrll : everyKey (rowOK 4 tree_4) tree_5lrrrll = true := by decide +kernel
def tree_5lrrrlr : BinaryTree (List W) := (.node [v196,v0,v170,v3,v4,v5] (.node [v405,v0,v498,v2,v3,v4] (.node [v178,v0,v2,v3,v4,v5] (.node [v178,v0,v34,v3,v4,v5] (.node [v721,v0,v3,v4,v368,v5] (.node [v721,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v178,v0,v2,v3,v4,v184] (.node [v178,v0,v293,v3,v436,v5] .nil .nil) .nil)) (.node [v178,v0,v216,v3,v4,v5] (.node [v178,v0,v2,v3,v8,v5] (.node [v178,v0,v2,v3,v4,v15] .nil .nil) .nil) (.node [v405,v119,v0,v2,v3,v4] .nil .nil))) (.node [v196,v0,v34,v3,v4,v5] (.node [v722,v0,v34,v3,v4,v5] (.node [v405,v0,v1,v2,v8,v15] (.node [v405,v0,v1,v38,v3,v4] .nil .nil) .nil) (.node [v723,v0,v2,v3,v4,v5] .nil .nil)) (.node [v196,v0,v1,v2,v8,v15] (.node [v196,v0,v34,v3,v8,v5] (.node [v196,v0,v34,v3,v4,v15] .nil .nil) .nil) (.node [v196,v0,v309,v3,v4,v5] .nil .nil)))) (.node [v200,v0,v2,v194,v4,v5] (.node [v196,v197,v2,v3,v4,v15] (.node [v196,v197,v276,v3,v4,v5] (.node [v196,v197,v34,v3,v4,v5] (.node [v196,v724,v2,v3,v4,v5] .nil .nil) .nil) (.node [v196,v197,v2,v3,v4,v5] .nil .nil)) (.node [v196,v2,v71,v3,v4,v5] (.node [v196,v197,v366,v3,v4,v5] (.node [v196,v197,v2,v3,v8,v5] .nil .nil) .nil) (.node [v200,v0,v34,v3,v4,v5] .nil .nil))) (.node [v200,v0,v2,v3,v8,v5] (.node [v200,v0,v2,v3,v4,v5] (.node [v200,v0,v2,v3,v4,v386] (.node [v200,v0,v2,v3,v195,v5] .nil .nil) .nil) (.node [v200,v0,v2,v3,v4,v15] .nil .nil)) (.node [v23,v0,v1,v38,v3,v4] (.node [v725,v0,v34,v3,v4,v5] (.node [v200,v0,v366,v3,v4,v5] .nil .nil) .nil) (.node [v23,v0,v1,v2,v8,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrlr : everyKey (rowOK 4 tree_4) tree_5lrrrlr = true := by decide +kernel
def tree_5lrrrl : BinaryTree (List W) := .node [v198,v0,v290,v3,v4,v5] tree_5lrrrll tree_5lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by
  change (_ && everyKey _ tree_5lrrrll && everyKey _ tree_5lrrrlr) = true
  rw [ok_tree_5lrrrll, ok_tree_5lrrrlr]
  decide +kernel
def tree_5lrrrrl : BinaryTree (List W) := (.node [v208,v0,v34,v3,v4,v5] (.node [v202,v0,v2,v3,v4,v15] (.node [v726,v0,v34,v3,v4,v5] (.node [v203,v0,v2,v3,v4,v5] (.node [v112,v0,v1,v2,v8,v15] (.node [v112,v0,v34,v3,v8,v5] .nil .nil) .nil) (.node [v727,v0,v2,v3,v4,v5] (.node [v203,v0,v2,v3,v8,v5] .nil .nil) .nil)) (.node [v728,v0,v2,v3,v4,v5] (.node [v729,v0,v34,v3,v4,v5] (.node [v730,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v202,v0,v2,v3,v4,v5] .nil .nil))) (.node [v119,v0,v253,v2,v3,v4] (.node [v201,v0,v2,v3,v4,v15] (.node [v201,v0,v2,v3,v4,v5] (.node [v202,v0,v2,v3,v8,v5] .nil .nil) .nil) (.node [v201,v0,v2,v3,v8,v5] .nil .nil)) (.node [v119,v0,v2,v3,v4,v5] (.node [v119,v0,v2,v3,v4] (.node [v119,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v119,v0,v2,v3,v4,v247] .nil .nil)))) (.node [v136,v0,v2,v273,v4,v5] (.node [v100,v0,v2,v3,v434,v5] (.node [v100,v0,v246,v2,v3,v5] (.node [v731,v0,v34,v3,v4,v5] (.node [v208,v1,v3,v4,v5,v199] .nil .nil) .nil) (.node [v100,v0,v2,v3,v4,v5] (.node [v100,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v136,v0,v1,v2,v4,v5] (.node [v136,v0,v550,v2,v4,v5] (.node [v100,v0,v2,v3,v5] .nil .nil) .nil) (.node [v136,v0,v2,v3,v4,v5] .nil .nil))) (.node [v217,v215,v0,v1,v2,v3] (.node [v732,v0,v1,v2,v3,v5] (.node [v733,v0,v1,v2,v3,v4] (.node [v136,v0,v2,v4,v5] .nil .nil) .nil) (.node [v734,v0,v1,v2,v3,v5] .nil .nil)) (.node [v217,v0,v1,v2,v3,v5] (.node [v217,v0,v550,v2,v273,v5] (.node [v217,v0,v34,v1,v3,v5] .nil .nil) .nil) (.node [v217,v0,v1,v2,v3,v222] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrrl = true := by decide +kernel
def tree_5lrrrrr : BinaryTree (List W) := (.node [v520,v282,v2,v545,v4,v5] (.node [v735,v0,v1,v2,v3,v4] (.node [v215,v0,v550,v2,v273,v4] (.node [v736,v0,v1,v2,v3,v5] (.node [v737,v0,v1,v2,v3,v4] (.node [v738,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v215,v0,v34,v1,v3,v4] (.node [v739,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v215,v0,v1,v2,v3,v8] (.node [v215,v0,v1,v2,v3,v224] (.node [v215,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v740,v0,v1,v2,v3,v4] .nil .nil))) (.node [v29,v0,v3,v4,v5] (.node [v29,v0,v2,v3,v4,v5] (.node [v29,v0,v1,v3,v4,v5] (.node [v29,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v29,v0,v257,v3,v4,v5] .nil .nil)) (.node [v520,v143,v1,v2,v4,v5] (.node [v520,v0,v1,v2,v8,v15] (.node [v741,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v520,v34,v1,v545,v4,v5] .nil .nil)))) (.node [v520,v1,v2,v545,v8,v5] (.node [v520,v1,v2,v742,v4,v5] (.node [v520,v378,v1,v2,v545,v4] (.node [v520,v379,v1,v2,v545,v5] (.node [v520,v284,v1,v545,v4,v5] .nil .nil) .nil) (.node [v520,v1,v2,v743,v4,v5] .nil .nil)) (.node [v520,v1,v2,v545,v4,v15] (.node [v520,v1,v2,v545,v4,v380] (.node [v520,v1,v2,v545,v4,v5] .nil .nil) .nil) (.node [v520,v1,v2,v545,v381,v5] .nil .nil))) (.node [v513,v449,v1,v2,v3,v5] (.node [v515,v89,v1,v2,v3,v4] (.node [v520,v2,v545,v374,v4,v5] (.node [v520,v1,v545,v371,v4,v5] .nil .nil) .nil) (.node [v587,v0,v1,v2,v8,v5] .nil .nil)) (.node [v132,v0,v34,v3,v4,v5] (.node [v744,v0,v1,v2,v4,v5] (.node [v544,v0,v1,v2,v4,v15] .nil .nil) .nil) (.node [v132,v0,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrrr = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := .node [v217,v0,v1,v2,v3,v15] tree_5lrrrrl tree_5lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by
  change (_ && everyKey _ tree_5lrrrrl && everyKey _ tree_5lrrrrr) = true
  rw [ok_tree_5lrrrrl, ok_tree_5lrrrrr]
  decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v112,v0,v34,v3,v4,v5] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v159,v0,v2,v3,v43,v5] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v16,v2,v3,v4,v164,v171] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v141,v174,v175,v1,v3,v4] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rlllll : BinaryTree (List W) := (.node [v228,v1,v2,v3,v745,v5] (.node [v228,v0,v1,v2,v3,v233] (.node [v746,v0,v34,v3,v4,v5] (.node [v747,v2,v3,v4,v5,v171] (.node [v747,v0,v34,v3,v4,v5] (.node [v748,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v749,v1,v3,v4,v5,v199] (.node [v750,v175,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v228,v0,v34,v246,v3,v5] (.node [v461,v0,v34,v246,v3,v5] (.node [v746,v197,v2,v3,v4,v5] .nil .nil) .nil) (.node [v228,v0,v57,v3,v4,v5] .nil .nil))) (.node [v228,v34,v1,v3,v230,v5] (.node [v228,v505,v1,v2,v3,v5] (.node [v228,v0,v1,v2,v8,v15] (.node [v228,v0,v1,v2,v45,v5] .nil .nil) .nil) (.node [v228,v69,v1,v2,v3,v5] .nil .nil)) (.node [v228,v1,v2,v3,v751,v5] (.node [v228,v1,v2,v3,v233,v230] (.node [v228,v279,v1,v3,v230,v5] .nil .nil) .nil) (.node [v228,v1,v2,v3,v752,v5] .nil .nil)))) (.node [v21,v0,v1,v3,v4,v5] (.node [v753,v175,v1,v3,v4,v5] (.node [v228,v1,v3,v230,v368,v5] (.node [v228,v1,v2,v3,v230,v15] (.node [v228,v1,v2,v3,v230,v5] .nil .nil) .nil) (.node [v754,v0,v1,v3,v4,v5] (.node [v755,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v90,v0,v1,v3,v4,v5] (.node [v90,v0,v34,v3,v4,v5] (.node [v756,v1,v3,v4,v5,v199] .nil .nil) .nil) (.node [v90,v0,v3,v4,v5,v247] .nil .nil))) (.node [v11,v0,v1,v2,v8,v15] (.node [v668,v175,v1,v3,v4,v5] (.node [v668,v757,v1,v3,v4,v5] (.node [v21,v0,v1,v3,v4,v15] .nil .nil) .nil) (.node [v758,v0,v1,v3,v4,v5] .nil .nil)) (.node [v236,v0,v1,v38,v3,v4] (.node [v11,v1,v2,v3,v5,v234] (.node [v11,v1,v2,v3,v230,v5] .nil .nil) .nil) (.node [v236,v0,v1,v2,v3,v241] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllll : everyKey (rowOK 4 tree_4) tree_5rlllll = true := by decide +kernel
def tree_5rllllr : BinaryTree (List W) := (.node [v6,v1,v2,v3,v4,v15] (.node [v759,v0,v34,v3,v4,v5] (.node [v236,v1,v2,v3,v4,v751] (.node [v236,v68,v1,v2,v3,v4] (.node [v236,v503,v1,v2,v3,v4] (.node [v236,v0,v1,v2,v8,v15] .nil .nil) .nil) (.node [v236,v1,v2,v3,v241,v479] (.node [v236,v34,v1,v3,v4,v479] .nil .nil) .nil)) (.node [v236,v1,v2,v3,v4,v479] (.node [v236,v1,v2,v3,v4,v760] (.node [v236,v1,v2,v3,v4,v761] .nil .nil) .nil) (.node [v236,v1,v2,v3,v8,v479] .nil .nil))) (.node [v35,v1,v2,v3,v4,v242] (.node [v35,v0,v1,v2,v8,v15] (.node [v35,v0,v1,v38,v3,v4] (.node [v762,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v35,v1,v2,v3,v4,v479] .nil .nil)) (.node [v763,v1,v2,v3,v4,v5] (.node [v763,v34,v1,v3,v4,v5] (.node [v239,v0,v1,v2,v3,v243] .nil .nil) .nil) (.node [v6,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v764,v1,v2,v3,v5] (.node [v44,v1,v2,v3,v4,v15] (.node [v32,v1,v2,v3,v4,v5] (.node [v40,v1,v2,v3,v8,v5] (.node [v40,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v44,v1,v2,v3,v4,v5] (.node [v32,v1,v2,v3,v8,v5] .nil .nil) .nil)) (.node [v0,v765,v1,v2,v3,v5] (.node [v0,v634,v1,v213,v3,v4] (.node [v44,v1,v2,v3,v8,v5] .nil .nil) .nil) (.node [v0,v586,v1,v2,v3,v5] .nil .nil))) (.node [v0,v377,v1,v2,v3,v281] (.node [v0,v377,v34,v1,v3,v5] (.node [v0,v377,v376,v1,v2,v3] (.node [v0,v766,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v377,v1,v2,v3,v5] .nil .nil)) (.node [v0,v767,v1,v2,v3,v5] (.node [v0,v768,v1,v2,v3,v5] (.node [v0,v377,v1,v2,v3,v15] .nil .nil) .nil) (.node [v0,v769,v34,v1,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllr : everyKey (rowOK 4 tree_4) tree_5rllllr = true := by decide +kernel
def tree_5rllll : BinaryTree (List W) := .node [v236,v0,v1,v2,v4,v45] tree_5rlllll tree_5rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by
  change (_ && everyKey _ tree_5rlllll && everyKey _ tree_5rllllr) = true
  rw [ok_tree_5rlllll, ok_tree_5rllllr]
  decide +kernel
def tree_5rlllrl : BinaryTree (List W) := (.node [v0,v770,v1,v2,v4,v5] (.node [v0,v771,v1,v2,v3,v4] (.node [v0,v772,v1,v2,v3,v4] (.node [v0,v773,v1,v2,v3,v5] (.node [v0,v774,v1,v2,v3,v4] (.node [v0,v775,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v776,v1,v2,v3,v4] (.node [v0,v546,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v376,v1,v2,v3,v382] (.node [v0,v376,v1,v2,v3,v4] (.node [v0,v376,v34,v1,v3,v4] .nil .nil) .nil) (.node [v0,v376,v1,v2,v3,v8] .nil .nil))) (.node [v0,v777,v1,v2,v3,v4] (.node [v0,v778,v1,v2,v3,v4] (.node [v0,v778,v34,v1,v3,v4] (.node [v0,v779,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v780,v1,v2,v3,v4] .nil .nil)) (.node [v0,v585,v1,v2,v8,v5] (.node [v0,v781,v1,v522,v4,v5] (.node [v0,v495,v1,v2,v8,v15] .nil .nil) .nil) (.node [v0,v547,v1,v2,v4,v15] .nil .nil)))) (.node [v0,v175,v1,v3,v4,v184] (.node [v0,v68,v1,v2,v3,v4] (.node [v0,v782,v1,v3,v783,v5] (.node [v0,v449,v1,v2,v8,v15] (.node [v0,v143,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v89,v1,v2,v8,v15] (.node [v0,v69,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v175,v1,v2,v8,v15] (.node [v0,v175,v185,v3,v4,v5] (.node [v0,v175,v105,v3,v4,v5] .nil .nil) .nil) (.node [v0,v175,v1,v213,v3,v4] .nil .nil))) (.node [v0,v249,v34,v3,v4,v247] (.node [v0,v114,v1,v2,v8,v15] (.node [v0,v77,v1,v2,v8,v15] (.node [v0,v197,v1,v2,v8,v15] .nil .nil) .nil) (.node [v0,v784,v34,v3,v4,v5] .nil .nil)) (.node [v0,v785,v1,v3,v4,v5] (.node [v0,v249,v2,v3,v4,v247] (.node [v0,v249,v1,v3,v4,v408] .nil .nil) .nil) (.node [v0,v786,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrl : everyKey (rowOK 4 tree_4) tree_5rlllrl = true := by decide +kernel
def tree_5rlllrr : BinaryTree (List W) := (.node [v0,v34,v246,v3,v4,v5] (.node [v0,v34,v186,v3,v4,v5] (.node [v0,v787,v282,v3,v4,v5] (.node [v0,v7,v1,v3,v4,v15] (.node [v0,v7,v1,v3,v4,v5] (.node [v0,v248,v1,v3,v8,v5] .nil .nil) .nil) (.node [v0,v788,v1,v3,v4,v5] (.node [v0,v789,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v34,v105,v3,v4,v5] (.node [v0,v790,v1,v3,v4,v5] (.node [v0,v787,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v282,v3,v4,v5] .nil .nil))) (.node [v0,v34,v550,v273,v4,v5] (.node [v0,v34,v791,v1,v3,v4] (.node [v0,v34,v379,v1,v3,v5] (.node [v0,v34,v792,v1,v3,v5] .nil .nil) .nil) (.node [v0,v34,v378,v1,v3,v4] .nil .nil)) (.node [v0,v34,v793,v3,v4,v5] (.node [v0,v34,v794,v3,v4,v5] (.node [v0,v34,v498,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v246,v3,v243,v5] .nil .nil)))) (.node [v0,v34,v795,v3,v4,v5] (.node [v0,v34,v796,v3,v4,v5] (.node [v0,v34,v246,v3,v434,v5] (.node [v0,v34,v246,v3,v783,v5] (.node [v0,v34,v246,v3,v4,v15] .nil .nil) .nil) (.node [v0,v34,v246,v3,v8,v5] .nil .nil)) (.node [v0,v34,v797,v3,v4,v5] (.node [v0,v34,v798,v3,v4,v5] (.node [v0,v34,v799,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v800,v3,v4,v5] .nil .nil))) (.node [v0,v34,v253,v3,v4,v247] (.node [v0,v34,v41,v3,v4,v5] (.node [v0,v34,v801,v3,v4,v5] (.node [v0,v34,v185,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v41,v3,v8,v5] .nil .nil)) (.node [v0,v34,v802,v3,v4,v5] (.node [v0,v34,v803,v3,v4,v5] (.node [v0,v34,v804,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v48,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrr : everyKey (rowOK 4 tree_4) tree_5rlllrr = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := .node [v0,v248,v1,v3,v4,v5] tree_5rlllrl tree_5rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by
  change (_ && everyKey _ tree_5rlllrl && everyKey _ tree_5rlllrr) = true
  rw [ok_tree_5rlllrl, ok_tree_5rlllrr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v0,v769,v1,v2,v3,v5] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrll : BinaryTree (List W) := (.node [v0,v34,v1,v3,v4,v251] (.node [v0,v34,v1,v163,v4,v5] (.node [v0,v34,v1,v213,v3,v4] (.node [v0,v34,v1,v2,v8,v15] (.node [v0,v34,v1,v220,v3,v4] (.node [v0,v34,v1,v218,v3,v5] .nil .nil) .nil) (.node [v0,v34,v1,v212,v3,v4] (.node [v0,v34,v1,v188,v3,v5] .nil .nil) .nil)) (.node [v0,v34,v1,v805,v4,v5] (.node [v0,v34,v1,v277,v4,v15] (.node [v0,v34,v1,v594,v8,v5] .nil .nil) .nil) (.node [v0,v34,v1,v194,v4,v5] .nil .nil))) (.node [v0,v34,v1,v3,v806,v5] (.node [v0,v34,v1,v3,v241,v5] (.node [v0,v34,v1,v3,v166,v5] (.node [v0,v34,v1,v3,v243,v160] .nil .nil) .nil) (.node [v0,v34,v1,v3,v43,v5] .nil .nil)) (.node [v0,v34,v1,v3,v4,v156] (.node [v0,v34,v1,v3,v165,v5] (.node [v0,v34,v1,v3,v195,v5] .nil .nil) .nil) (.node [v0,v34,v1,v3,v4,v233] .nil .nil)))) (.node [v0,v34,v1,v3,v4,v807] (.node [v0,v34,v1,v3,v4,v5] (.node [v0,v34,v1,v3,v4,v808] (.node [v0,v34,v1,v3,v4,v184] (.node [v0,v34,v1,v3,v4,v252] .nil .nil) .nil) (.node [v0,v34,v1,v3,v4,v164] (.node [v0,v34,v1,v3,v4,v386] .nil .nil) .nil)) (.node [v0,v34,v1,v3,v4,v191] (.node [v0,v34,v1,v3,v4,v138] (.node [v0,v34,v1,v3,v4,v153] .nil .nil) .nil) (.node [v0,v34,v1,v3,v4,v223] .nil .nil))) (.node [v0,v34,v1,v3,v4,v190] (.node [v0,v34,v1,v3,v4,v809] (.node [v0,v34,v1,v3,v4,v281] (.node [v0,v34,v1,v3,v4,v380] .nil .nil) .nil) (.node [v0,v34,v1,v3,v4,v222] .nil .nil)) (.node [v0,v34,v1,v3,v155,v5] (.node [v0,v34,v1,v3,v4,v15] (.node [v0,v34,v1,v3,v4,v158] .nil .nil) .nil) (.node [v0,v34,v1,v3,v189,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrll : everyKey (rowOK 4 tree_4) tree_5rllrll = true := by decide +kernel
def tree_5rllrlr : BinaryTree (List W) := (.node [v0,v34,v466,v3,v4,v5] (.node [v0,v34,v1,v4,v8,v15] (.node [v0,v34,v1,v3,v193,v5] (.node [v0,v34,v1,v3,v382,v5] (.node [v0,v34,v1,v3,v381,v5] (.node [v0,v34,v1,v3,v810,v5] .nil .nil) .nil) (.node [v0,v34,v1,v3,v224,v5] (.node [v0,v34,v1,v3,v811,v5] .nil .nil) .nil)) (.node [v0,v34,v1,v3,v8,v15] (.node [v0,v34,v1,v3,v8,v5] (.node [v0,v34,v1,v3,v53,v5] .nil .nil) .nil) (.node [v0,v34,v1,v4,v45,v5] .nil .nil))) (.node [v0,v34,v812,v3,v4,v5] (.node [v0,v34,v813,v3,v4,v5] (.node [v0,v34,v1,v8,v15] (.node [v0,v34,v1,v8,v5,v15] .nil .nil) .nil) (.node [v0,v34,v814,v3,v4,v5] .nil .nil)) (.node [v0,v34,v815,v3,v4,v5] (.node [v0,v34,v816,v3,v4,v5] (.node [v0,v34,v817,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v818,v3,v4,v5] .nil .nil)))) (.node [v0,v34,v819,v3,v4,v5] (.node [v0,v34,v192,v3,v4,v5] (.node [v0,v34,v820,v3,v4,v5] (.node [v0,v34,v465,v3,v4,v5] (.node [v0,v34,v821,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v511,v3,v4,v5] .nil .nil)) (.node [v0,v34,v2,v3,v43,v5] (.node [v0,v34,v258,v3,v4,v247] (.node [v0,v34,v182,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v2,v3,v4,v138] .nil .nil))) (.node [v0,v34,v216,v3,v4,v5] (.node [v0,v34,v295,v3,v4,v5] (.node [v0,v34,v822,v3,v4,v5] (.node [v0,v34,v823,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v290,v3,v4,v5] .nil .nil)) (.node [v0,v34,v824,v3,v4,v5] (.node [v0,v34,v366,v3,v4,v5] (.node [v0,v34,v170,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v825,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlr : everyKey (rowOK 4 tree_4) tree_5rllrlr = true := by decide +kernel
def tree_5rllrl : BinaryTree (List W) := .node [v0,v34,v1,v3,v221,v5] tree_5rllrll tree_5rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by
  change (_ && everyKey _ tree_5rllrll && everyKey _ tree_5rllrlr) = true
  rw [ok_tree_5rllrll, ok_tree_5rllrlr]
  decide +kernel
def tree_5rllrrl : BinaryTree (List W) := (.node [v0,v34,v3,v273,v8,v5] (.node [v0,v34,v3,v826,v4,v5] (.node [v0,v34,v257,v3,v4,v15] (.node [v0,v34,v827,v3,v4,v5] (.node [v0,v34,v828,v3,v4,v5] (.node [v0,v34,v829,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v257,v3,v4,v5] (.node [v0,v34,v830,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v34,v3,v269,v4,v5] (.node [v0,v34,v3,v271,v4,v5] (.node [v0,v34,v257,v3,v8,v5] .nil .nil) .nil) (.node [v0,v34,v3,v267,v4,v5] .nil .nil))) (.node [v0,v34,v3,v139,v4,v5] (.node [v0,v34,v3,v831,v4,v5] (.node [v0,v34,v3,v137,v4,v5] (.node [v0,v34,v3,v832,v4,v5] .nil .nil) .nil) (.node [v0,v34,v3,v833,v4,v5] .nil .nil)) (.node [v0,v34,v3,v273,v4,v5] (.node [v0,v34,v3,v374,v4,v5] (.node [v0,v34,v3,v834,v4,v5] .nil .nil) .nil) (.node [v0,v34,v3,v273,v4,v15] .nil .nil)))) (.node [v0,v34,v3,v4,v5,v835] (.node [v0,v34,v3,v4,v836,v5] (.node [v0,v34,v3,v43,v4,v5] (.node [v0,v34,v3,v837,v4,v5] (.node [v0,v34,v3,v838,v4,v5] .nil .nil) .nil) (.node [v0,v34,v3,v43,v5,v247] (.node [v0,v34,v3,v43,v5] .nil .nil) .nil)) (.node [v0,v34,v3,v4,v5,v839] (.node [v0,v34,v3,v4,v5,v138] (.node [v0,v34,v3,v4,v5,v840] .nil .nil) .nil) (.node [v0,v34,v3,v4,v5,v841] .nil .nil))) (.node [v0,v34,v3,v4,v5,v42] (.node [v0,v34,v3,v4,v5,v247] (.node [v0,v34,v3,v4,v5,v842] (.node [v0,v34,v3,v4,v5,v73] .nil .nil) .nil) (.node [v0,v34,v3,v4,v5,v843] .nil .nil)) (.node [v0,v34,v3,v4,v15,v42] (.node [v0,v34,v3,v4,v247,v15] (.node [v0,v34,v3,v4,v138] .nil .nil) .nil) (.node [v0,v34,v3,v8,v5,v247] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrl : everyKey (rowOK 4 tree_4) tree_5rllrrl = true := by decide +kernel
def tree_5rllrrr : BinaryTree (List W) := (.node [v0,v844,v2,v3,v4,v5] (.node [v0,v276,v1,v3,v4,v15] (.node [v0,v845,v1,v3,v4,v5] (.node [v0,v275,v1,v3,v8,v5] (.node [v0,v275,v1,v3,v4,v5] (.node [v0,v846,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v274,v1,v3,v4,v15] (.node [v0,v274,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v847,v1,v3,v4,v5] (.node [v0,v848,v1,v3,v4,v5] (.node [v0,v849,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v276,v1,v3,v4,v5] .nil .nil))) (.node [v0,v19,v2,v3,v4,v5] (.node [v0,v19,v1,v3,v4,v5] (.node [v0,v850,v1,v3,v4,v5] (.node [v0,v276,v1,v3,v8,v5] .nil .nil) .nil) (.node [v0,v19,v1,v3,v4,v15] .nil .nil)) (.node [v0,v19,v3,v4,v5,v15] (.node [v0,v19,v3,v4,v5] (.node [v0,v19,v2,v3,v4,v15] .nil .nil) .nil) (.node [v0,v19,v3,v4,v15] .nil .nil)))) (.node [v0,v105,v3,v4,v5,v199] (.node [v0,v105,v554,v3,v4,v5] (.node [v0,v49,v356,v3,v4,v5] (.node [v0,v49,v2,v3,v4,v5] (.node [v0,v49,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v49,v3,v4,v5] .nil .nil)) (.node [v0,v105,v2,v3,v8,v5] (.node [v0,v105,v2,v3,v4,v15] (.node [v0,v105,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v105,v3,v4,v5,v557] .nil .nil))) (.node [v0,v205,v1,v3,v4,v5] (.node [v0,v851,v1,v3,v4,v5] (.node [v0,v852,v1,v3,v4,v5] (.node [v0,v853,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v854,v1,v3,v4,v5] .nil .nil)) (.node [v0,v205,v3,v4,v5,v247] (.node [v0,v205,v1,v3,v8,v5] (.node [v0,v205,v1,v3,v4,v15] .nil .nil) .nil) (.node [v0,v855,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrr : everyKey (rowOK 4 tree_4) tree_5rllrrr = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := .node [v0,v856,v1,v3,v4,v5] tree_5rllrrl tree_5rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by
  change (_ && everyKey _ tree_5rllrrl && everyKey _ tree_5rllrrr) = true
  rw [ok_tree_5rllrrl, ok_tree_5rllrrr]
  decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v34,v857,v3,v4,v5] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v34,v209,v3,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrlll : BinaryTree (List W) := (.node [v0,v282,v2,v3,v4,v5] (.node [v0,v210,v1,v3,v4,v5] (.node [v0,v279,v1,v3,v4,v15] (.node [v0,v858,v1,v3,v4,v5] (.node [v0,v859,v2,v3,v4,v5] (.node [v0,v860,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v279,v1,v3,v4,v5] (.node [v0,v861,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v862,v1,v3,v4,v5] (.node [v0,v863,v1,v3,v4,v5] (.node [v0,v279,v1,v3,v8,v5] .nil .nil) .nil) (.node [v0,v864,v1,v3,v4,v5] .nil .nil))) (.node [v0,v865,v1,v3,v4,v5] (.node [v0,v866,v1,v3,v4,v5] (.node [v0,v210,v1,v3,v8,v5] (.node [v0,v210,v1,v3,v4,v15] .nil .nil) .nil) (.node [v0,v867,v1,v3,v4,v5] .nil .nil)) (.node [v0,v282,v379,v2,v3,v5] (.node [v0,v282,v284,v3,v4,v5] (.node [v0,v868,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v282,v378,v2,v3,v4] .nil .nil)))) (.node [v0,v186,v2,v3,v4,v5] (.node [v0,v869,v2,v3,v4,v5] (.node [v0,v282,v2,v3,v381,v5] (.node [v0,v282,v2,v3,v4,v15] (.node [v0,v282,v2,v3,v4,v380] .nil .nil) .nil) (.node [v0,v282,v3,v371,v4,v5] (.node [v0,v282,v2,v3,v8,v5] .nil .nil) .nil)) (.node [v0,v186,v2,v188,v3,v5] (.node [v0,v186,v258,v3,v4,v5] (.node [v0,v549,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v186,v2,v212,v3,v4] .nil .nil))) (.node [v0,v186,v3,v555,v4,v5] (.node [v0,v186,v2,v3,v189,v5] (.node [v0,v186,v2,v3,v4,v15] (.node [v0,v186,v2,v3,v4,v191] .nil .nil) .nil) (.node [v0,v186,v2,v3,v8,v5] .nil .nil)) (.node [v0,v870,v2,v3,v4,v5] (.node [v0,v871,v2,v3,v4,v5] (.node [v0,v872,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v873,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlll : everyKey (rowOK 4 tree_4) tree_5rlrlll = true := by decide +kernel
def tree_5rlrllr : BinaryTree (List W) := (.node [v0,v219,v3,v273,v4,v5] (.node [v0,v874,v1,v3,v4,v5] (.node [v0,v284,v1,v3,v4,v380] (.node [v0,v284,v379,v1,v3,v5] (.node [v0,v875,v1,v3,v4,v5] (.node [v0,v589,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v284,v1,v3,v4,v5] (.node [v0,v284,v378,v1,v3,v4] .nil .nil) .nil)) (.node [v0,v284,v1,v3,v8,v5] (.node [v0,v284,v1,v3,v381,v5] (.node [v0,v284,v1,v3,v4,v15] .nil .nil) .nil) (.node [v0,v284,v3,v374,v4,v5] .nil .nil))) (.node [v0,v219,v1,v3,v4,v5] (.node [v0,v219,v1,v218,v3,v5] (.node [v0,v551,v1,v3,v4,v5] (.node [v0,v588,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v219,v1,v220,v3,v4] .nil .nil)) (.node [v0,v219,v1,v3,v221,v5] (.node [v0,v219,v1,v3,v4,v15] (.node [v0,v219,v1,v3,v4,v223] .nil .nil) .nil) (.node [v0,v219,v1,v3,v8,v5] .nil .nil)))) (.node [v0,v379,v378,v1,v2,v3] (.node [v0,v876,v1,v3,v4,v5] (.node [v0,v877,v1,v3,v4,v5] (.node [v0,v878,v1,v3,v4,v5] (.node [v0,v879,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v880,v1,v3,v4,v5] .nil .nil)) (.node [v0,v881,v1,v2,v3,v5] (.node [v0,v792,v1,v2,v3,v5] (.node [v0,v882,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v883,v1,v2,v3,v5] .nil .nil))) (.node [v0,v379,v2,v3,v374,v5] (.node [v0,v379,v1,v2,v3,v15] (.node [v0,v379,v1,v2,v3,v380] (.node [v0,v379,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v379,v1,v3,v371,v5] .nil .nil)) (.node [v0,v884,v1,v2,v3,v5] (.node [v0,v885,v1,v2,v3,v4] (.node [v0,v886,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v791,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllr : everyKey (rowOK 4 tree_4) tree_5rlrllr = true := by decide +kernel
def tree_5rlrll : BinaryTree (List W) := .node [v0,v887,v2,v3,v4,v5] tree_5rlrlll tree_5rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by
  change (_ && everyKey _ tree_5rlrlll && everyKey _ tree_5rlrllr) = true
  rw [ok_tree_5rlrlll, ok_tree_5rlrllr]
  decide +kernel
def tree_5rlrlrl : BinaryTree (List W) := (.node [v0,v590,v2,v3,v4,v5] (.node [v0,v550,v2,v374,v4,v5] (.node [v0,v378,v2,v3,v374,v4] (.node [v0,v378,v1,v2,v3,v381] (.node [v0,v378,v1,v2,v3,v4] (.node [v0,v888,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v378,v1,v3,v371,v4] (.node [v0,v378,v1,v2,v3,v8] .nil .nil) .nil)) (.node [v0,v550,v1,v2,v8,v15] (.node [v0,v889,v1,v2,v3,v4] (.node [v0,v890,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v550,v214,v273,v4,v5] .nil .nil))) (.node [v0,v550,v2,v273,v8,v5] (.node [v0,v550,v2,v273,v4,v15] (.node [v0,v550,v2,v273,v4,v222] (.node [v0,v550,v2,v273,v4,v5] .nil .nil) .nil) (.node [v0,v550,v2,v273,v224,v5] .nil .nil)) (.node [v0,v891,v1,v2,v4,v5] (.node [v0,v552,v1,v2,v4,v15] (.node [v0,v591,v1,v2,v8,v5] .nil .nil) .nil) (.node [v0,v892,v1,v3,v4,v5] .nil .nil)))) (.node [v0,v246,v2,v3,v434,v5] (.node [v0,v246,v211,v3,v434,v5] (.node [v0,v246,v1,v2,v8,v15] (.node [v0,v246,v1,v2,v45,v5] (.node [v0,v246,v1,v2,v3,v252] .nil .nil) .nil) (.node [v0,v246,v211,v3,v4,v5] (.node [v0,v246,v519,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v246,v2,v3,v836,v5] (.node [v0,v246,v2,v3,v252,v434] (.node [v0,v246,v2,v3,v783,v5] .nil .nil) .nil) (.node [v0,v246,v2,v3,v893,v5] .nil .nil))) (.node [v0,v57,v3,v4,v368,v5] (.node [v0,v57,v1,v3,v4,v5] (.node [v0,v894,v2,v3,v4,v5] (.node [v0,v246,v2,v3,v434,v15] .nil .nil) .nil) (.node [v0,v57,v2,v3,v4,v5] .nil .nil)) (.node [v0,v185,v293,v3,v436,v5] (.node [v0,v185,v293,v3,v4,v5] (.node [v0,v57,v3,v4,v5] .nil .nil) .nil) (.node [v0,v185,v2,v3,v4,v184] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrl : everyKey (rowOK 4 tree_4) tree_5rlrlrl = true := by decide +kernel
def tree_5rlrlrr : BinaryTree (List W) := (.node [v0,v895,v2,v3,v4,v5] (.node [v0,v253,v1,v2,v4,v45] (.node [v0,v896,v2,v3,v4,v5] (.node [v0,v185,v3,v4,v5,v199] (.node [v0,v185,v2,v3,v8,v5] (.node [v0,v185,v2,v3,v4,v15] .nil .nil) .nil) (.node [v0,v897,v2,v3,v4,v5] (.node [v0,v898,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v41,v2,v3,v5,v296] (.node [v0,v41,v2,v3,v434,v5] (.node [v0,v41,v1,v2,v8,v15] .nil .nil) .nil) (.node [v0,v253,v1,v2,v3,v43] .nil .nil))) (.node [v0,v253,v2,v3,v4,v836] (.node [v0,v253,v204,v3,v4,v247] (.node [v0,v253,v511,v2,v3,v4] (.node [v0,v253,v1,v2,v8,v15] .nil .nil) .nil) (.node [v0,v253,v2,v3,v43,v247] .nil .nil)) (.node [v0,v253,v2,v3,v8,v247] (.node [v0,v253,v2,v3,v4,v247] (.node [v0,v253,v2,v3,v4,v842] .nil .nil) .nil) (.node [v0,v803,v2,v3,v4,v247] .nil .nil)))) (.node [v0,v209,v2,v194,v4,v5] (.node [v0,v48,v1,v2,v3,v243] (.node [v0,v39,v2,v3,v4,v247] (.node [v0,v39,v1,v2,v8,v15] (.node [v0,v899,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v39,v2,v3,v4,v42] .nil .nil)) (.node [v0,v900,v2,v3,v4,v5] (.node [v0,v901,v2,v3,v4,v5] (.node [v0,v55,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v209,v258,v3,v4,v5] .nil .nil))) (.node [v0,v209,v2,v3,v8,v5] (.node [v0,v209,v2,v3,v4,v5] (.node [v0,v209,v2,v3,v4,v386] (.node [v0,v209,v2,v3,v195,v5] .nil .nil) .nil) (.node [v0,v209,v2,v3,v4,v15] .nil .nil)) (.node [v0,v902,v2,v3,v4,v5] (.node [v0,v209,v3,v4,v436,v5] (.node [v0,v209,v3,v555,v4,v5] .nil .nil) .nil) (.node [v0,v903,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrr : everyKey (rowOK 4 tree_4) tree_5rlrlrr = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := .node [v0,v185,v2,v3,v4,v5] tree_5rlrlrl tree_5rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by
  change (_ && everyKey _ tree_5rlrlrl && everyKey _ tree_5rlrlrr) = true
  rw [ok_tree_5rlrlrl, ok_tree_5rlrlrr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v904,v1,v2,v3,v4] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrll : BinaryTree (List W) := (.node [v0,v1,v905,v2,v3,v5] (.node [v0,v58,v2,v3,v8,v5] (.node [v0,v317,v2,v3,v4,v5] (.node [v0,v31,v2,v3,v4,v5] (.node [v0,v37,v2,v3,v4,v15] (.node [v0,v37,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v906,v2,v3,v4,v5] (.node [v0,v31,v2,v3,v8,v5] .nil .nil) .nil)) (.node [v0,v58,v2,v3,v4,v5] (.node [v0,v907,v2,v3,v4,v5] (.node [v0,v317,v2,v3,v8,v5] .nil .nil) .nil) (.node [v0,v58,v2,v3,v4,v15] .nil .nil))) (.node [v0,v1,v218,v220,v2,v3] (.node [v0,v1,v908,v2,v3,v5] (.node [v0,v1,v909,v2,v3,v5] (.node [v0,v910,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v146,v2,v3,v5] .nil .nil)) (.node [v0,v1,v218,v2,v3,v15] (.node [v0,v1,v218,v2,v3,v223] (.node [v0,v1,v218,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v218,v225,v3,v5] .nil .nil)))) (.node [v0,v1,v911,v2,v3,v4] (.node [v0,v1,v220,v2,v3,v4] (.node [v0,v1,v912,v2,v3,v5] (.node [v0,v1,v913,v2,v3,v4] (.node [v0,v1,v914,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v548,v2,v3,v4] (.node [v0,v1,v915,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v220,v225,v3,v4] (.node [v0,v1,v220,v2,v3,v8] (.node [v0,v1,v220,v2,v3,v221] .nil .nil) .nil) (.node [v0,v1,v916,v2,v3,v4] .nil .nil))) (.node [v0,v1,v917,v2,v3,v4] (.node [v0,v1,v918,v2,v3,v5] (.node [v0,v1,v72,v3,v4,v5] (.node [v0,v1,v919,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v920,v2,v3,v5] .nil .nil)) (.node [v0,v1,v554,v213,v3,v4] (.node [v0,v1,v554,v2,v8,v15] (.node [v0,v1,v921,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v554,v522,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrll : everyKey (rowOK 4 tree_4) tree_5rlrrll = true := by decide +kernel
def tree_5rlrrlr : BinaryTree (List W) := (.node [v0,v1,v293,v2,v8,v15] (.node [v0,v1,v922,v3,v4,v5] (.node [v0,v1,v554,v555,v8,v5] (.node [v0,v1,v554,v555,v4,v190] (.node [v0,v1,v554,v555,v4,v5] (.node [v0,v1,v554,v371,v4,v5] .nil .nil) .nil) (.node [v0,v1,v554,v555,v193,v5] (.node [v0,v1,v554,v555,v4,v15] .nil .nil) .nil)) (.node [v0,v1,v923,v2,v4,v5] (.node [v0,v1,v553,v2,v4,v15] (.node [v0,v1,v592,v2,v8,v5] .nil .nil) .nil) (.node [v0,v1,v924,v3,v4,v5] .nil .nil))) (.node [v0,v1,v214,v3,v4,v15] (.node [v0,v1,v925,v3,v4,v5] (.node [v0,v1,v556,v3,v4,v5] (.node [v0,v1,v926,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v214,v3,v4,v5] .nil .nil)) (.node [v0,v1,v593,v3,v4,v5] (.node [v0,v1,v558,v3,v4,v5] (.node [v0,v1,v214,v3,v8,v5] .nil .nil) .nil) (.node [v0,v1,v927,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v211,v3,v4,v252] (.node [v0,v1,v293,v3,v436,v5] (.node [v0,v1,v293,v3,v184,v436] (.node [v0,v1,v293,v3,v783,v5] (.node [v0,v1,v293,v527,v3,v5] .nil .nil) .nil) (.node [v0,v1,v293,v3,v368,v5] .nil .nil)) (.node [v0,v1,v928,v3,v4,v5] (.node [v0,v1,v929,v3,v4,v5] (.node [v0,v1,v293,v3,v436,v15] .nil .nil) .nil) (.node [v0,v1,v930,v3,v4,v5] .nil .nil))) (.node [v0,v1,v931,v3,v4,v5] (.node [v0,v1,v211,v3,v8,v5] (.node [v0,v1,v211,v3,v4,v15] (.node [v0,v1,v211,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v932,v3,v4,v5] .nil .nil)) (.node [v0,v1,v33,v3,v436,v5] (.node [v0,v1,v33,v2,v8,v15] (.node [v0,v1,v933,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v33,v3,v5,v302] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrlr : everyKey (rowOK 4 tree_4) tree_5rlrrlr = true := by decide +kernel
def tree_5rlrrl : BinaryTree (List W) := .node [v0,v1,v554,v625,v4,v5] tree_5rlrrll tree_5rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by
  change (_ && everyKey _ tree_5rlrrll && everyKey _ tree_5rlrrlr) = true
  rw [ok_tree_5rlrrll, ok_tree_5rlrrlr]
  decide +kernel
def tree_5rlrrrl : BinaryTree (List W) := (.node [v0,v1,v299,v3,v4,v15] (.node [v0,v1,v258,v3,v4,v408] (.node [v0,v1,v258,v194,v4,v5] (.node [v0,v1,v258,v356,v3,v4] (.node [v0,v1,v258,v2,v8,v15] (.node [v0,v1,v258,v2,v4,v45] .nil .nil) .nil) (.node [v0,v1,v258,v207,v3,v4] (.node [v0,v1,v258,v531,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v258,v3,v4,v191] (.node [v0,v1,v258,v3,v4,v138] (.node [v0,v1,v258,v3,v4,v934] .nil .nil) .nil) (.node [v0,v1,v258,v3,v4,v935] .nil .nil))) (.node [v0,v1,v936,v3,v4,v5] (.node [v0,v1,v258,v3,v4,v557] (.node [v0,v1,v258,v3,v4,v937] (.node [v0,v1,v258,v3,v4,v190] .nil .nil) .nil) (.node [v0,v1,v258,v3,v8,v557] .nil .nil)) (.node [v0,v1,v299,v3,v243,v4] (.node [v0,v1,v938,v3,v4,v5] (.node [v0,v1,v936,v3,v4,v281] .nil .nil) .nil) (.node [v0,v1,v299,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v939,v3,v4,v5] (.node [v0,v1,v940,v3,v4,v5] (.node [v0,v1,v941,v3,v4,v222] (.node [v0,v1,v941,v3,v4,v5] (.node [v0,v1,v299,v3,v8,v5] .nil .nil) .nil) (.node [v0,v1,v942,v3,v4,v5] (.node [v0,v1,v943,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v204,v3,v4,v15] (.node [v0,v1,v204,v3,v4,v5] (.node [v0,v1,v204,v3,v43,v5] .nil .nil) .nil) (.node [v0,v1,v204,v3,v8,v5] .nil .nil))) (.node [v0,v1,v38,v277,v4,v15] (.node [v0,v1,v944,v3,v4,v5] (.node [v0,v1,v945,v3,v4,v5] (.node [v0,v1,v946,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v38,v2,v8,v15] .nil .nil)) (.node [v0,v1,v38,v3,v4,v5] (.node [v0,v1,v38,v3,v245,v4] (.node [v0,v1,v38,v3,v243,v4] .nil .nil) .nil) (.node [v0,v1,v38,v3,v4,v247] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrl : everyKey (rowOK 4 tree_4) tree_5rlrrrl = true := by decide +kernel
def tree_5rlrrrr : BinaryTree (List W) := (.node [v0,v1,v309,v3,v165,v5] (.node [v0,v1,v305,v3,v4,v15] (.node [v0,v1,v38,v3,v8,v15] (.node [v0,v1,v38,v3,v4,v306] (.node [v0,v1,v38,v3,v4,v15] (.node [v0,v1,v38,v3,v4,v557] .nil .nil) .nil) (.node [v0,v1,v38,v3,v8,v5] (.node [v0,v1,v38,v3,v4,v42] .nil .nil) .nil)) (.node [v0,v1,v38,v8,v15] (.node [v0,v1,v38,v8,v5,v15] (.node [v0,v1,v38,v4,v8,v15] .nil .nil) .nil) (.node [v0,v1,v305,v3,v4,v5] .nil .nil))) (.node [v0,v1,v947,v3,v4,v5] (.node [v0,v1,v304,v3,v4,v5] (.node [v0,v1,v307,v3,v4,v15] (.node [v0,v1,v307,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v304,v3,v4,v15] .nil .nil)) (.node [v0,v1,v948,v3,v4,v5] (.node [v0,v1,v949,v3,v4,v5] (.node [v0,v1,v950,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v309,v163,v4,v5] .nil .nil)))) (.node [v0,v1,v30,v3,v4,v5] (.node [v0,v1,v951,v3,v4,v5] (.node [v0,v1,v309,v3,v4,v15] (.node [v0,v1,v309,v3,v4,v5] (.node [v0,v1,v309,v3,v4,v164] .nil .nil) .nil) (.node [v0,v1,v309,v3,v8,v5] .nil .nil)) (.node [v0,v1,v308,v3,v4,v5] (.node [v0,v1,v952,v3,v4,v5] (.node [v0,v1,v953,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v308,v3,v4,v15] .nil .nil))) (.node [v0,v1,v312,v3,v4,v5] (.node [v0,v1,v303,v3,v4,v5] (.node [v0,v1,v954,v3,v4,v5] (.node [v0,v1,v30,v3,v8,v5] .nil .nil) .nil) (.node [v0,v1,v303,v3,v4,v15] .nil .nil)) (.node [v0,v1,v311,v3,v4,v5] (.node [v0,v1,v955,v3,v4,v5] (.node [v0,v1,v312,v3,v8,v5] .nil .nil) .nil) (.node [v0,v1,v311,v3,v4,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrr : everyKey (rowOK 4 tree_4) tree_5rlrrrr = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := .node [v0,v1,v38,v3,v4,v190] tree_5rlrrrl tree_5rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by
  change (_ && everyKey _ tree_5rlrrrl && everyKey _ tree_5rlrrrr) = true
  rw [ok_tree_5rlrrrl, ok_tree_5rlrrrr]
  decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v258,v2,v3,v43] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v956,v2,v3,v4,v5] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v95,v1,v3,v4,v5] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrllll : BinaryTree (List W) := (.node [v0,v1,v2,v957,v8,v5] (.node [v0,v1,v2,v958,v3,v4] (.node [v0,v1,v2,v188,v3,v5] (.node [v0,v1,v2,v959,v3,v5] (.node [v0,v1,v2,v689,v3,v4] (.node [v0,v1,v960,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v188,v212,v3] (.node [v0,v1,v2,v961,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v962,v3,v5] (.node [v0,v1,v2,v188,v3,v15] (.node [v0,v1,v2,v188,v3,v191] .nil .nil) .nil) (.node [v0,v1,v2,v963,v3,v5] .nil .nil))) (.node [v0,v1,v2,v212,v3,v189] (.node [v0,v1,v2,v559,v3,v4] (.node [v0,v1,v2,v964,v3,v4] (.node [v0,v1,v2,v965,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v212,v3,v4] .nil .nil)) (.node [v0,v1,v2,v966,v3,v4] (.node [v0,v1,v2,v967,v3,v4] (.node [v0,v1,v2,v212,v3,v8] .nil .nil) .nil) (.node [v0,v1,v2,v968,v3,v4] .nil .nil)))) (.node [v0,v1,v2,v969,v3,v4] (.node [v0,v1,v2,v213,v3,v4] (.node [v0,v1,v2,v970,v4,v5] (.node [v0,v1,v2,v638,v4,v5] (.node [v0,v1,v2,v360,v8,v5] .nil .nil) .nil) (.node [v0,v1,v2,v971,v3,v4] (.node [v0,v1,v2,v972,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v61,v3,v4] (.node [v0,v1,v2,v298,v3,v4] (.node [v0,v1,v2,v213,v3,v8] .nil .nil) .nil) (.node [v0,v1,v2,v643,v3,v4] .nil .nil))) (.node [v0,v1,v2,v257,v8,v15] (.node [v0,v1,v2,v644,v3,v4] (.node [v0,v1,v2,v973,v3,v5] (.node [v0,v1,v2,v645,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v974,v3,v4] .nil .nil)) (.node [v0,v1,v2,v594,v8,v5] (.node [v0,v1,v2,v975,v3,v4] (.node [v0,v1,v2,v976,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v594,v8,v158] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllll : everyKey (rowOK 4 tree_4) tree_5rrllll = true := by decide +kernel
def tree_5rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v977,v4,v15] (.node [v0,v1,v2,v277,v4,v15] (.node [v0,v1,v2,v978,v8,v5] (.node [v0,v1,v2,v979,v8,v5] (.node [v0,v1,v2,v980,v8,v5] (.node [v0,v1,v2,v595,v8,v5] .nil .nil) .nil) (.node [v0,v1,v2,v981,v3,v4] (.node [v0,v1,v2,v982,v8,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v983,v8,v5] (.node [v0,v1,v2,v984,v3,v4] (.node [v0,v1,v2,v985,v8,v5] .nil .nil) .nil) (.node [v0,v1,v2,v986,v3,v4] .nil .nil))) (.node [v0,v1,v2,v987,v4,v15] (.node [v0,v1,v2,v560,v4,v15] (.node [v0,v1,v2,v277,v8,v15] (.node [v0,v1,v2,v277,v53,v15] .nil .nil) .nil) (.node [v0,v1,v2,v988,v4,v15] .nil .nil)) (.node [v0,v1,v2,v989,v4,v15] (.node [v0,v1,v2,v990,v4,v15] (.node [v0,v1,v2,v991,v4,v15] .nil .nil) .nil) (.node [v0,v1,v2,v992,v4,v15] .nil .nil)))) (.node [v0,v1,v2,v993,v4,v5] (.node [v0,v1,v2,v194,v4,v5] (.node [v0,v1,v2,v194,v195,v5] (.node [v0,v1,v2,v805,v4,v5] (.node [v0,v1,v2,v977,v8,v5] .nil .nil) .nil) (.node [v0,v1,v2,v194,v4,v386] .nil .nil)) (.node [v0,v1,v2,v194,v340,v5] (.node [v0,v1,v2,v194,v4,v15] (.node [v0,v1,v2,v194,v4,v341] .nil .nil) .nil) (.node [v0,v1,v2,v194,v8,v5] .nil .nil))) (.node [v0,v1,v2,v163,v4,v5] (.node [v0,v1,v2,v163,v165,v5] (.node [v0,v1,v2,v364,v4,v5] (.node [v0,v1,v2,v994,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v163,v4,v164] .nil .nil)) (.node [v0,v1,v2,v163,v342,v5] (.node [v0,v1,v2,v163,v4,v15] (.node [v0,v1,v2,v163,v4,v343] .nil .nil) .nil) (.node [v0,v1,v2,v163,v8,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllr : everyKey (rowOK 4 tree_4) tree_5rrlllr = true := by decide +kernel
def tree_5rrlll : BinaryTree (List W) := .node [v0,v1,v2,v594,v8,v15] tree_5rrllll tree_5rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by
  change (_ && everyKey _ tree_5rrllll && everyKey _ tree_5rrlllr) = true
  rw [ok_tree_5rrllll, ok_tree_5rrlllr]
  decide +kernel
def tree_5rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v995,v5] (.node [v0,v1,v2,v3,v996,v4] (.node [v0,v1,v2,v997,v4,v5] (.node [v0,v1,v2,v998,v4,v5] (.node [v0,v1,v2,v999,v4,v5] (.node [v0,v1,v2,v1000,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1001,v4,v5] (.node [v0,v1,v2,v1002,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1003,v4] (.node [v0,v1,v2,v3,v1004,v4] (.node [v0,v1,v2,v1005,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1006,v4] .nil .nil))) (.node [v0,v1,v2,v3,v1007,v5] (.node [v0,v1,v2,v3,v1008,v4] (.node [v0,v1,v2,v3,v1009,v4] (.node [v0,v1,v2,v3,v1010,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1011,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1012,v5] (.node [v0,v1,v2,v3,v1013,v5] (.node [v0,v1,v2,v3,v1014,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1015,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v243,v333] (.node [v0,v1,v2,v3,v243,v328] (.node [v0,v1,v2,v3,v243,v319] (.node [v0,v1,v2,v3,v161,v4] (.node [v0,v1,v2,v3,v283,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v243,v325] (.node [v0,v1,v2,v3,v243,v324] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v243,v73] (.node [v0,v1,v2,v3,v243,v329] (.node [v0,v1,v2,v3,v243,v330] .nil .nil) .nil) (.node [v0,v1,v2,v3,v243,v160] .nil .nil))) (.node [v0,v1,v2,v3,v256,v5] (.node [v0,v1,v2,v3,v166,v5] (.node [v0,v1,v2,v3,v259,v5] (.node [v0,v1,v2,v3,v1016,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v166,v15] .nil .nil)) (.node [v0,v1,v2,v3,v1017,v5] (.node [v0,v1,v2,v3,v1018,v5] (.node [v0,v1,v2,v3,v1019,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1020,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrl : everyKey (rowOK 4 tree_4) tree_5rrllrl = true := by decide +kernel
def tree_5rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1021,v5] (.node [v0,v1,v2,v3,v1022,v5] (.node [v0,v1,v2,v3,v260,v5] (.node [v0,v1,v2,v3,v1023,v5] (.node [v0,v1,v2,v3,v1024,v5] (.node [v0,v1,v2,v3,v241,v15] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1025,v5] (.node [v0,v1,v2,v3,v1026,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v261,v5] (.node [v0,v1,v2,v3,v43,v15] (.node [v0,v1,v2,v3,v43,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1027,v5] .nil .nil))) (.node [v0,v1,v2,v3,v806,v5] (.node [v0,v1,v2,v3,v245,v160] (.node [v0,v1,v2,v3,v255,v5] (.node [v0,v1,v2,v3,v1028,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v245,v333] .nil .nil)) (.node [v0,v1,v2,v3,v195,v15] (.node [v0,v1,v2,v3,v195,v5] (.node [v0,v1,v2,v3,v195,v386] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1029,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v240,v15] (.node [v0,v1,v2,v3,v1030,v5] (.node [v0,v1,v2,v3,v165,v5] (.node [v0,v1,v2,v3,v165,v164] (.node [v0,v1,v2,v3,v669,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v165,v15] .nil .nil)) (.node [v0,v1,v2,v3,v1031,v5] (.node [v0,v1,v2,v3,v1032,v5] (.node [v0,v1,v2,v3,v1033,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v240,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1034,v5] (.node [v0,v1,v2,v3,v46,v5] (.node [v0,v1,v2,v3,v1035,v5] (.node [v0,v1,v2,v3,v1036,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v46,v15] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1037] (.node [v0,v1,v2,v3,v4,v1038] (.node [v0,v1,v2,v3,v1039,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1040] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrr : everyKey (rowOK 4 tree_4) tree_5rrllrr = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := .node [v0,v1,v2,v3,v241,v5] tree_5rrllrl tree_5rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by
  change (_ && everyKey _ tree_5rrllrl && everyKey _ tree_5rrllrr) = true
  rw [ok_tree_5rrllrl, ok_tree_5rrllrr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v1041,v4,v5] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v294] (.node [v0,v1,v2,v3,v4,v1042] (.node [v0,v1,v2,v3,v4,v1043] (.node [v0,v1,v2,v3,v4,v1044] (.node [v0,v1,v2,v3,v4,v1045] (.node [v0,v1,v2,v3,v4,v323] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1046] (.node [v0,v1,v2,v3,v4,v1047] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1048] (.node [v0,v1,v2,v3,v4,v233] (.node [v0,v1,v2,v3,v4,v1049] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1050] .nil .nil))) (.node [v0,v1,v2,v3,v4,v252] (.node [v0,v1,v2,v3,v4,v1051] (.node [v0,v1,v2,v3,v4,v251] (.node [v0,v1,v2,v3,v4,v229] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1052] .nil .nil)) (.node [v0,v1,v2,v3,v4,v291] (.node [v0,v1,v2,v3,v4,v1053] (.node [v0,v1,v2,v3,v4,v1054] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1055] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v648] (.node [v0,v1,v2,v3,v4,v1056] (.node [v0,v1,v2,v3,v4,v1057] (.node [v0,v1,v2,v3,v4,v1058] (.node [v0,v1,v2,v3,v4,v184] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v647] (.node [v0,v1,v2,v3,v4,v318] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1059] (.node [v0,v1,v2,v3,v4,v386] (.node [v0,v1,v2,v3,v4,v808] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1060] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1061] (.node [v0,v1,v2,v3,v4,v1062] (.node [v0,v1,v2,v3,v4,v1063] (.node [v0,v1,v2,v3,v4,v164] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1064] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1065] (.node [v0,v1,v2,v3,v4,v1066] (.node [v0,v1,v2,v3,v4,v232] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v297] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrll : everyKey (rowOK 4 tree_4) tree_5rrlrll = true := by decide +kernel
def tree_5rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1067] (.node [v0,v1,v2,v3,v4,v1068] (.node [v0,v1,v2,v3,v4,v1069] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v1070] (.node [v0,v1,v2,v3,v4,v1071] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1072] (.node [v0,v1,v2,v3,v4,v1073] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1074] (.node [v0,v1,v2,v3,v4,v1075] (.node [v0,v1,v2,v3,v4,v646] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v649] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1076] (.node [v0,v1,v2,v3,v4,v1077] (.node [v0,v1,v2,v3,v4,v1078] (.node [v0,v1,v2,v3,v4,v1079] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1080] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1081] (.node [v0,v1,v2,v3,v4,v1082] (.node [v0,v1,v2,v3,v4,v1083] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1084] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1085] (.node [v0,v1,v2,v3,v4,v1086] (.node [v0,v1,v2,v3,v4,v1087] (.node [v0,v1,v2,v3,v4,v263] (.node [v0,v1,v2,v3,v4,v153] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v650] .nil .nil)) (.node [v0,v1,v2,v3,v4,v138] (.node [v0,v1,v2,v3,v4,v262] (.node [v0,v1,v2,v3,v4,v264] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v265] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1088] (.node [v0,v1,v2,v3,v4,v1089] (.node [v0,v1,v2,v3,v4,v191] (.node [v0,v1,v2,v3,v4,v1090] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v266] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1091] (.node [v0,v1,v2,v3,v4,v1092] (.node [v0,v1,v2,v3,v4,v1093] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v223] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlr : everyKey (rowOK 4 tree_4) tree_5rrlrlr = true := by decide +kernel
def tree_5rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1094] tree_5rrlrll tree_5rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by
  change (_ && everyKey _ tree_5rrlrll && everyKey _ tree_5rrlrlr) = true
  rw [ok_tree_5rrlrll, ok_tree_5rrlrlr]
  decide +kernel
def tree_5rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v190] (.node [v0,v1,v2,v3,v4,v809] (.node [v0,v1,v2,v3,v4,v1095] (.node [v0,v1,v2,v3,v4,v380] (.node [v0,v1,v2,v3,v4,v807] (.node [v0,v1,v2,v3,v4,v1096] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1097] (.node [v0,v1,v2,v3,v4,v1098] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1099] (.node [v0,v1,v2,v3,v4,v1100] (.node [v0,v1,v2,v3,v4,v1101] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v281] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1102] (.node [v0,v1,v2,v3,v4,v222] (.node [v0,v1,v2,v3,v4,v1103] (.node [v0,v1,v2,v3,v4,v1104] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1105] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1106] (.node [v0,v1,v2,v3,v4,v1107] (.node [v0,v1,v2,v3,v4,v268] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1108] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v348] (.node [v0,v1,v2,v3,v4,v158] (.node [v0,v1,v2,v3,v4,v346] (.node [v0,v1,v2,v3,v4,v1109] (.node [v0,v1,v2,v3,v4,v1110] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1111] (.node [v0,v1,v2,v3,v4,v162] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v350] (.node [v0,v1,v2,v3,v4,v345] (.node [v0,v1,v2,v3,v4,v347] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v349] .nil .nil))) (.node [v0,v1,v2,v3,v4,v352] (.node [v0,v1,v2,v3,v4,v25] (.node [v0,v1,v2,v3,v4,v344] (.node [v0,v1,v2,v3,v4,v351] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v12] .nil .nil)) (.node [v0,v1,v2,v3,v4,v354] (.node [v0,v1,v2,v3,v4,v56] (.node [v0,v1,v2,v3,v4,v353] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v341] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrl : everyKey (rowOK 4 tree_4) tree_5rrlrrl = true := by decide +kernel
def tree_5rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v156,v8] (.node [v0,v1,v2,v3,v1112,v5] (.node [v0,v1,v2,v3,v651,v5] (.node [v0,v1,v2,v3,v1113,v5] (.node [v0,v1,v2,v3,v4,v52] (.node [v0,v1,v2,v3,v4,v15] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1114,v5] (.node [v0,v1,v2,v3,v1115,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1116,v5] (.node [v0,v1,v2,v3,v1117,v5] (.node [v0,v1,v2,v3,v1118,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1119,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1120,v5] (.node [v0,v1,v2,v3,v1121,v5] (.node [v0,v1,v2,v3,v1122,v5] (.node [v0,v1,v2,v3,v1123,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1124,v5] .nil .nil)) (.node [v0,v1,v2,v3,v155,v5] (.node [v0,v1,v2,v3,v1125,v5] (.node [v0,v1,v2,v3,v1126,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v155,v15] .nil .nil)))) (.node [v0,v1,v2,v3,v1127,v5] (.node [v0,v1,v2,v3,v1128,v5] (.node [v0,v1,v2,v3,v1129,v5] (.node [v0,v1,v2,v3,v652,v5] (.node [v0,v1,v2,v3,v1130,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1131,v5] .nil .nil)) (.node [v0,v1,v2,v3,v189,v15] (.node [v0,v1,v2,v3,v189,v191] (.node [v0,v1,v2,v3,v189,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1132,v5] .nil .nil))) (.node [v0,v1,v2,v3,v221,v223] (.node [v0,v1,v2,v3,v1133,v5] (.node [v0,v1,v2,v3,v1134,v5] (.node [v0,v1,v2,v3,v1135,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v221,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1136,v5] (.node [v0,v1,v2,v3,v1137,v5] (.node [v0,v1,v2,v3,v221,v15] .nil .nil) .nil) (.node [v0,v1,v2,v3,v810,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrr : everyKey (rowOK 4 tree_4) tree_5rrlrrr = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v343] tree_5rrlrrl tree_5rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by
  change (_ && everyKey _ tree_5rrlrrl && everyKey _ tree_5rrlrrr) = true
  rw [ok_tree_5rrlrrl, ok_tree_5rrlrrr]
  decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1138] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v156] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v252,v8] (.node [v0,v1,v2,v3,v382,v281] (.node [v0,v1,v2,v3,v233,v8] (.node [v0,v1,v2,v3,v1139,v5] (.node [v0,v1,v2,v3,v381,v15] (.node [v0,v1,v2,v3,v381,v380] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1140,v5] (.node [v0,v1,v2,v3,v1141,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1142,v5] (.node [v0,v1,v2,v3,v1143,v5] (.node [v0,v1,v2,v3,v1144,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v382,v5] .nil .nil))) (.node [v0,v1,v2,v3,v224,v5] (.node [v0,v1,v2,v3,v1145,v5] (.node [v0,v1,v2,v3,v811,v5] (.node [v0,v1,v2,v3,v382,v15] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1146,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1147,v5] (.node [v0,v1,v2,v3,v224,v15] (.node [v0,v1,v2,v3,v224,v222] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1148,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v653,v5] (.node [v0,v1,v2,v3,v193,v15] (.node [v0,v1,v2,v3,v1149,v5] (.node [v0,v1,v2,v3,v1150,v5] (.node [v0,v1,v2,v3,v1151,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v193,v190] (.node [v0,v1,v2,v3,v193,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v184,v8] (.node [v0,v1,v2,v3,v1152,v5] (.node [v0,v1,v2,v3,v1153,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1154,v5] .nil .nil))) (.node [v0,v1,v2,v3,v237,v5] (.node [v0,v1,v2,v3,v244,v333] (.node [v0,v1,v2,v3,v244,v160] (.node [v0,v1,v2,v3,v1155,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v327,v5] .nil .nil)) (.node [v0,v1,v2,v3,v53,v5] (.node [v0,v1,v2,v3,v45,v160] (.node [v0,v1,v2,v3,v47,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v53,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlll : everyKey (rowOK 4 tree_4) tree_5rrrlll = true := by decide +kernel
def tree_5rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v8,v138] (.node [v0,v1,v2,v3,v10,v5] (.node [v0,v1,v2,v3,v14,v5] (.node [v0,v1,v2,v3,v337,v5] (.node [v0,v1,v2,v3,v331,v5] (.node [v0,v1,v2,v3,v334,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v335,v5] (.node [v0,v1,v2,v3,v336,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v338,v5] (.node [v0,v1,v2,v3,v36,v5] (.node [v0,v1,v2,v3,v17,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v339,v5] .nil .nil))) (.node [v0,v1,v2,v3,v8,v232] (.node [v0,v1,v2,v3,v8,v386] (.node [v0,v1,v2,v3,v342,v5] (.node [v0,v1,v2,v3,v340,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v8,v164] .nil .nil)) (.node [v0,v1,v2,v3,v8,v5] (.node [v0,v1,v2,v3,v8,v1094] (.node [v0,v1,v2,v3,v8,v297] .nil .nil) .nil) (.node [v0,v1,v2,v3,v8,v153] .nil .nil)))) (.node [v0,v1,v2,v1156,v4,v5] (.node [v0,v1,v2,v3,v8,v222] (.node [v0,v1,v2,v3,v8,v380] (.node [v0,v1,v2,v3,v8,v223] (.node [v0,v1,v2,v3,v8,v191] .nil .nil) .nil) (.node [v0,v1,v2,v3,v8,v281] .nil .nil)) (.node [v0,v1,v2,v3,v8,v15] (.node [v0,v1,v2,v3,v8,v158] (.node [v0,v1,v2,v3,v8,v190] .nil .nil) .nil) (.node [v0,v1,v2,v1157,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1158,v4,v15] (.node [v0,v1,v2,v1159,v4,v5] (.node [v0,v1,v2,v1160,v4,v5] (.node [v0,v1,v2,v656,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1161,v4,v15] .nil .nil)) (.node [v0,v1,v2,v1162,v8,v5] (.node [v0,v1,v2,v321,v4,v15] (.node [v0,v1,v2,v271,v4,v15] .nil .nil) .nil) (.node [v0,v1,v2,v1163,v8,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllr : everyKey (rowOK 4 tree_4) tree_5rrrllr = true := by decide +kernel
def tree_5rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v332,v5] tree_5rrrlll tree_5rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by
  change (_ && everyKey _ tree_5rrrlll && everyKey _ tree_5rrrllr) = true
  rw [ok_tree_5rrrlll, ok_tree_5rrrllr]
  decide +kernel
def tree_5rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v600,v8,v5] (.node [v0,v1,v2,v137,v4,v15] (.node [v0,v1,v2,v1164,v4,v5] (.node [v0,v1,v2,v269,v8,v5] (.node [v0,v1,v2,v270,v4,v5] (.node [v0,v1,v2,v322,v8,v5] .nil .nil) .nil) (.node [v0,v1,v2,v267,v8,v5] (.node [v0,v1,v2,v272,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1165,v4,v5] (.node [v0,v1,v2,v561,v4,v15] (.node [v0,v1,v2,v596,v8,v5] .nil .nil) .nil) (.node [v0,v1,v2,v599,v8,v5] .nil .nil))) (.node [v0,v1,v2,v1166,v4,v5] (.node [v0,v1,v2,v598,v8,v5] (.node [v0,v1,v2,v564,v4,v15] (.node [v0,v1,v2,v1167,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v545,v8,v15] .nil .nil)) (.node [v0,v1,v2,v1168,v4,v5] (.node [v0,v1,v2,v563,v4,v15] (.node [v0,v1,v2,v597,v8,v5] .nil .nil) .nil) (.node [v0,v1,v2,v139,v4,v15] .nil .nil)))) (.node [v0,v1,v2,v4,v156,v15] (.node [v0,v1,v2,v243,v45,v160] (.node [v0,v1,v2,v565,v4,v15] (.node [v0,v1,v2,v1169,v4,v5] (.node [v0,v1,v2,v273,v8,v15] .nil .nil) .nil) (.node [v0,v1,v2,v555,v8,v15] (.node [v0,v1,v2,v625,v8,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v245,v8,v5] (.node [v0,v1,v2,v166,v8,v5] (.node [v0,v1,v2,v243,v8,v15] .nil .nil) .nil) (.node [v0,v1,v2,v245,v8,v15] .nil .nil))) (.node [v0,v1,v2,v4,v45,v15] (.node [v0,v1,v2,v4,v244,v15] (.node [v0,v1,v2,v4,v319,v15] (.node [v0,v1,v2,v4,v323,v15] .nil .nil) .nil) (.node [v0,v1,v2,v4,v45,v5] .nil .nil)) (.node [v0,v1,v2,v4,v8,v158] (.node [v0,v1,v2,v4,v53,v15] (.node [v0,v1,v2,v4,v45,v160] .nil .nil) .nil) (.node [v0,v1,v2,v4,v8,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrl : everyKey (rowOK 4 tree_4) tree_5rrrlrl = true := by decide +kernel
def tree_5rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v8,v15,v306] (.node [v0,v1,v2,v8,v8,v15] (.node [v0,v1,v2,v45,v8,v15] (.node [v0,v1,v2,v244,v8,v15] (.node [v0,v1,v2,v436,v8,v15] (.node [v0,v1,v2,v434,v8,v15] .nil .nil) .nil) (.node [v0,v1,v2,v45,v8,v5] (.node [v0,v1,v2,v327,v8,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v53,v5,v15] (.node [v0,v1,v2,v45,v160] (.node [v0,v1,v2,v45,v5,v160] .nil .nil) .nil) (.node [v0,v1,v2,v53,v15] .nil .nil))) (.node [v0,v1,v2,v8,v247,v15] (.node [v0,v1,v2,v8,v5,v15] (.node [v0,v1,v2,v8,v5,v158] (.node [v0,v1,v2,v8,v5,v330] .nil .nil) .nil) (.node [v0,v1,v2,v8,v479,v15] .nil .nil)) (.node [v0,v1,v2,v8,v15] (.node [v0,v1,v2,v8,v158] (.node [v0,v1,v2,v8,v557,v15] .nil .nil) .nil) (.node [v0,v1,v2,v8,v15,v15] .nil .nil)))) (.node [v0,v1,v1170,v3,v4,v5] (.node [v0,v1,v2,v8,v15,v234] (.node [v0,v1,v2,v8,v15,v171] (.node [v0,v1,v2,v8,v15,v199] (.node [v0,v1,v2,v8,v15,v160] .nil .nil) .nil) (.node [v0,v1,v2,v8,v15,v242] .nil .nil)) (.node [v0,v1,v2,v8,v15,v302] (.node [v0,v1,v2,v8,v15,v296] (.node [v0,v1,v2,v8,v15,v42] .nil .nil) .nil) (.node [v0,v1,v2,v8,v15,v333] .nil .nil))) (.node [v0,v1,v358,v3,v4,v15] (.node [v0,v1,v1171,v3,v4,v5] (.node [v0,v1,v1172,v3,v4,v5] (.node [v0,v1,v1173,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v358,v3,v4,v5] .nil .nil)) (.node [v0,v1,v359,v3,v4,v5] (.node [v0,v1,v357,v3,v4,v15] (.node [v0,v1,v357,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v359,v3,v4,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrr : everyKey (rowOK 4 tree_4) tree_5rrrlrr = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v230,v8,v15] tree_5rrrlrl tree_5rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by
  change (_ && everyKey _ tree_5rrrlrl && everyKey _ tree_5rrrlrr) = true
  rw [ok_tree_5rrrlrl, ok_tree_5rrrlrr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v1174,v8,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrll : BinaryTree (List W) := (.node [v0,v1,v1175,v3,v4,v5] (.node [v0,v1,v1176,v3,v4,v5] (.node [v0,v1,v356,v3,v4,v5] (.node [v0,v1,v1177,v3,v4,v5] (.node [v0,v1,v1178,v3,v4,v5] (.node [v0,v1,v1179,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1180,v3,v4,v5] (.node [v0,v1,v1181,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1182,v3,v4,v5] (.node [v0,v1,v356,v3,v8,v5] (.node [v0,v1,v356,v3,v4,v15] .nil .nil) .nil) (.node [v0,v1,v1183,v3,v4,v5] .nil .nil))) (.node [v0,v1,v562,v3,v4,v5] (.node [v0,v1,v566,v3,v4,v5] (.node [v0,v1,v602,v3,v4,v5] (.node [v0,v1,v1184,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1185,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1186,v3,v4,v5] (.node [v0,v1,v360,v555,v4,v5] (.node [v0,v1,v360,v213,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1187,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v1188,v3,v4,v5] (.node [v0,v1,v225,v3,v8,v5] (.node [v0,v1,v225,v3,v4,v223] (.node [v0,v1,v225,v3,v4,v5] (.node [v0,v1,v1189,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v225,v3,v221,v5] (.node [v0,v1,v225,v3,v4,v15] .nil .nil) .nil)) (.node [v0,v1,v972,v216,v3,v4] (.node [v0,v1,v290,v3,v4,v5] (.node [v0,v1,v295,v3,v436,v5] .nil .nil) .nil) (.node [v0,v1,v1190,v3,v4,v5] .nil .nil))) (.node [v0,v1,v213,v207,v3,v4] (.node [v0,v1,v216,v3,v8,v5] (.node [v0,v1,v216,v3,v4,v15] (.node [v0,v1,v216,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v971,v366,v3,v4] .nil .nil)) (.node [v0,v1,v213,v3,v4,v199] (.node [v0,v1,v213,v3,v4,v557] (.node [v0,v1,v213,v3,v4,v138] .nil .nil) .nil) (.node [v0,v1,v1191,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrll : everyKey (rowOK 4 tree_4) tree_5rrrrll = true := by decide +kernel
def tree_5rrrrlr : BinaryTree (List W) := (.node [v0,v1,v1192,v3,v4,v5] (.node [v0,v1,v366,v3,v8,v5] (.node [v0,v1,v61,v3,v4,v15] (.node [v0,v1,v207,v3,v8,v5] (.node [v0,v1,v207,v3,v4,v15] (.node [v0,v1,v207,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v61,v3,v4,v5] (.node [v0,v1,v61,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v366,v3,v4,v5] (.node [v0,v1,v170,v3,v4,v5] (.node [v0,v1,v1193,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v366,v3,v4,v15] .nil .nil))) (.node [v0,v1,v1194,v3,v4,v5] (.node [v0,v1,v369,v3,v4,v5] (.node [v0,v1,v370,v3,v4,v15] (.node [v0,v1,v370,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v369,v3,v8,v5] .nil .nil)) (.node [v0,v1,v1195,v3,v4,v5] (.node [v0,v1,v1196,v3,v4,v5] (.node [v0,v1,v1197,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1198,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v3,v371,v8,v5] (.node [v0,v1,v3,v1199,v4,v5] (.node [v0,v1,v3,v131,v4,v5] (.node [v0,v1,v194,v555,v4,v5] (.node [v0,v1,v194,v371,v4,v5] .nil .nil) .nil) (.node [v0,v1,v3,v1200,v4,v5] .nil .nil)) (.node [v0,v1,v3,v371,v4,v15] (.node [v0,v1,v3,v371,v4,v380] (.node [v0,v1,v3,v371,v4,v5] .nil .nil) .nil) (.node [v0,v1,v3,v371,v381,v5] .nil .nil))) (.node [v0,v1,v3,v195,v436,v5] (.node [v0,v1,v3,v1201,v4,v5] (.node [v0,v1,v3,v601,v4,v5] (.node [v0,v1,v3,v1202,v4,v5] .nil .nil) .nil) (.node [v0,v1,v3,v195,v368,v5] .nil .nil)) (.node [v0,v1,v3,v4,v184,v199] (.node [v0,v1,v3,v4,v294,v368] (.node [v0,v1,v3,v4,v292,v5] .nil .nil) .nil) (.node [v0,v1,v3,v4,v1203,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrlr : everyKey (rowOK 4 tree_4) tree_5rrrrlr = true := by decide +kernel
def tree_5rrrrl : BinaryTree (List W) := .node [v0,v1,v1204,v3,v4,v5] tree_5rrrrll tree_5rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by
  change (_ && everyKey _ tree_5rrrrll && everyKey _ tree_5rrrrlr) = true
  rw [ok_tree_5rrrrll, ok_tree_5rrrrlr]
  decide +kernel
def tree_5rrrrrl : BinaryTree (List W) := (.node [v0,v1205,v2,v3,v4,v5] (.node [v0,v1206,v2,v3,v4,v5] (.node [v0,v1,v3,v368,v8,v5] (.node [v0,v1,v3,v4,v1207,v5] (.node [v0,v1,v3,v4,v1208,v5] (.node [v0,v1,v3,v4,v368,v15] .nil .nil) .nil) (.node [v0,v1,v3,v4,v5,v372] (.node [v0,v1,v3,v4,v1209,v5] .nil .nil) .nil)) (.node [v0,v1210,v2,v3,v4,v5] (.node [v0,v1211,v2,v3,v4,v5] (.node [v0,v1,v3,v8,v5,v372] .nil .nil) .nil) (.node [v0,v1212,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1213,v2,v3,v4,v5] (.node [v0,v1214,v2,v3,v4,v5] (.node [v0,v1215,v2,v3,v4,v5] (.node [v0,v1216,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1217,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1218,v2,v273,v4,v5] (.node [v0,v603,v2,v3,v4,v5] (.node [v0,v1219,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1220,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1221,v2,v3,v4,v5] (.node [v0,v192,v2,v3,v4,v15] (.node [v0,v192,v2,v212,v3,v4] (.node [v0,v192,v2,v188,v3,v5] (.node [v0,v1222,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v192,v2,v3,v4,v191] (.node [v0,v192,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1223,v2,v3,v4,v5] (.node [v0,v192,v2,v3,v8,v5] (.node [v0,v192,v2,v3,v189,v5] .nil .nil) .nil) (.node [v0,v1224,v2,v3,v4,v247] .nil .nil))) (.node [v0,v60,v2,v3,v4,v5] (.node [v0,v182,v2,v3,v4,v15] (.node [v0,v182,v2,v3,v4,v5] (.node [v0,v182,v258,v2,v3,v4] .nil .nil) .nil) (.node [v0,v182,v2,v3,v8,v5] .nil .nil)) (.node [v0,v309,v3,v273,v4,v5] (.node [v0,v925,v3,v374,v4,v5] (.node [v0,v60,v2,v3,v4,v15] .nil .nil) .nil) (.node [v0,v2,v71,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrrl = true := by decide +kernel
def tree_5rrrrrr : BinaryTree (List W) := (.node [v89,v68,v1,v2,v3,v4] (.node [v0,v2,v3,v4,v1225,v5] (.node [v0,v2,v3,v374,v4,v380] (.node [v0,v2,v3,v1226,v4,v5] (.node [v0,v2,v163,v273,v4,v5] (.node [v0,v2,v163,v374,v4,v5] .nil .nil) .nil) (.node [v0,v2,v3,v374,v4,v5] (.node [v0,v2,v3,v1227,v4,v5] .nil .nil) .nil)) (.node [v0,v2,v3,v374,v8,v5] (.node [v0,v2,v3,v374,v381,v5] (.node [v0,v2,v3,v374,v4,v15] .nil .nil) .nil) (.node [v0,v2,v3,v1228,v4,v5] .nil .nil))) (.node [v143,v1,v2,v4,v5] (.node [v143,v1,v2,v3,v4,v5] (.node [v495,v143,v1,v2,v4,v5] (.node [v0,v3,v374,v371,v4,v5] .nil .nil) .nil) (.node [v143,v1,v2,v545,v4,v5] .nil .nil)) (.node [v69,v1,v2,v3,v230,v5] (.node [v69,v1,v2,v3,v4,v5] (.node [v449,v69,v1,v2,v3,v5] .nil .nil) .nil) (.node [v69,v1,v2,v3,v5] .nil .nil)))) (.node [v384,v1,v2,v3,v4,v15] (.node [v197,v2,v71,v3,v4,v5] (.node [v68,v1,v2,v3,v4,v479] (.node [v68,v1,v2,v3,v4,v5] (.node [v68,v1,v2,v3,v4] .nil .nil) .nil) (.node [v175,v1,v72,v3,v4,v5] .nil .nil)) (.node [v383,v1,v2,v3,v8,v5] (.node [v383,v1,v2,v3,v4,v15] (.node [v383,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v384,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1,v72,v3,v4,v5,v199] (.node [v1,v72,v2,v3,v4,v5] (.node [v34,v1,v3,v1229,v4,v5] (.node [v384,v1,v2,v3,v8,v5] .nil .nil) .nil) (.node [v1,v72,v3,v4,v5] .nil .nil)) (.node [v2,v71,v3,v4,v5] (.node [v1,v2,v3,v1229,v4,v5] (.node [v1,v2,v71,v3,v4,v5] .nil .nil) .nil) (.node [v2,v71,v3,v4,v5,v171] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrrr = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := .node [v0,v2,v1230,v3,v4,v5] tree_5rrrrrl tree_5rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by
  change (_ && everyKey _ tree_5rrrrrl && everyKey _ tree_5rrrrrr) = true
  rw [ok_tree_5rrrrrl, ok_tree_5rrrrrr]
  decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v0,v1,v3,v4,v368,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v1231,v3,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v381,v5] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v311,v3,v8,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v132,v0,v3,v273,v4,v5] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6llllll : BinaryTree (List W) := (.node [v389,v0,v1,v2,v3,v4,v5] (.node [v390,v0,v1,v2,v3,v8,v5] (.node [v390,v0,v34,v1,v3,v4,v5] (.node [v390,v141,v0,v1,v2,v3,v4] (.node [v390,v127,v0,v1,v2,v3,v5] .nil .nil) (.node [v390,v129,v0,v1,v3,v4,v5] .nil .nil)) (.node [v390,v0,v1,v2,v3,v4,v15] (.node [v390,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1232,v0,v1,v2,v3,v4,v5] (.node [v1233,v0,v1,v2,v3,v4,v5] (.node [v1234,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v389,v129,v0,v1,v3,v4,v5] (.node [v1235,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1236,v0,v1,v2,v3,v4,v5] (.node [v81,v0,v1,v2,v3,v4,v5] (.node [v1237,v0,v1,v2,v3,v4,v5] (.node [v1238,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1239,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1240,v0,v1,v2,v3,v4,v5] (.node [v80,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v76,v0,v1,v2,v3,v4,v5] (.node [v78,v0,v1,v2,v3,v4,v15] (.node [v78,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v4,v5] (.node [v76,v0,v1,v2,v3,v4,v15] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllll : everyKey (rowOK 5 tree_5) tree_6llllll = true := by decide +kernel
def tree_6lllllr : BinaryTree (List W) := (.node [v1241,v0,v1,v2,v3,v4,v5] (.node [v1242,v0,v1,v2,v3,v4,v5] (.node [v395,v129,v0,v1,v3,v4,v5] (.node [v82,v0,v1,v2,v3,v4,v5] (.node [v82,v127,v0,v1,v2,v3,v5] .nil .nil) (.node [v82,v0,v1,v2,v3,v4,v15] .nil .nil)) (.node [v394,v0,v1,v2,v3,v4,v5] (.node [v395,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1243,v0,v1,v2,v3,v4,v5] (.node [v1244,v0,v1,v2,v3,v4,v5] (.node [v1245,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v397,v0,v1,v2,v3,v4,v5] (.node [v1246,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v88,v406,v0,v1,v2,v3,v4] (.node [v1247,v0,v1,v2,v3,v4,v5] (.node [v1248,v0,v1,v2,v3,v4,v5] (.node [v396,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v88,v94,v0,v1,v2,v3,v4] (.node [v88,v92,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v88,v129,v0,v1,v3,v4,v5] (.node [v88,v141,v0,v1,v2,v3,v4] (.node [v88,v127,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v88,v0,v89,v1,v2,v3,v4] (.node [v88,v236,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllllr : everyKey (rowOK 5 tree_5) tree_6lllllr = true := by decide +kernel
def tree_6lllll : BinaryTree (List W) := .node [v20,v0,v1,v2,v3,v4,v15] tree_6llllll tree_6lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by
  change (_ && everyKey _ tree_6llllll && everyKey _ tree_6lllllr) = true
  rw [ok_tree_6llllll, ok_tree_6lllllr]
  decide +kernel
def tree_6llllrl : BinaryTree (List W) := (.node [v1249,v0,v1,v2,v3,v4,v5] (.node [v88,v0,v1,v2,v3,v4,v15] (.node [v88,v0,v1,v2,v3,v243,v4] (.node [v88,v0,v1,v258,v2,v3,v4] (.node [v88,v0,v253,v1,v2,v3,v4] .nil .nil) (.node [v88,v0,v1,v299,v3,v4,v5] .nil .nil)) (.node [v88,v0,v1,v2,v3,v4,v479] (.node [v88,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v88,v89,v1,v2,v3,v4] (.node [v88,v0,v1,v356,v3,v4,v5] (.node [v88,v0,v1,v2,v3,v8,v5] .nil .nil) .nil) (.node [v1250,v0,v1,v2,v3,v4,v5] (.node [v88,v89,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v92,v406,v0,v1,v2,v3,v4] (.node [v74,v0,v1,v2,v3,v4,v5] (.node [v1251,v0,v1,v2,v3,v4,v5] (.node [v1252,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v74,v0,v34,v1,v3,v4,v5] .nil .nil)) (.node [v407,v0,v1,v2,v3,v4,v5] (.node [v1253,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v92,v129,v0,v1,v3,v4,v5] (.node [v92,v141,v0,v1,v2,v3,v4] (.node [v92,v127,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v92,v405,v0,v1,v2,v3,v4] (.node [v92,v159,v0,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllrl : everyKey (rowOK 5 tree_5) tree_6llllrl = true := by decide +kernel
def tree_6llllrr : BinaryTree (List W) := (.node [v1254,v0,v1,v2,v3,v4,v5] (.node [v92,v0,v1,v2,v3,v243,v4] (.node [v92,v0,v34,v2,v3,v4,v5] (.node [v92,v236,v0,v1,v2,v3,v4] (.node [v92,v405,v0,v2,v3,v4,v5] .nil .nil) (.node [v92,v0,v34,v1,v3,v4,v5] .nil .nil)) (.node [v92,v0,v253,v2,v3,v4,v5] (.node [v92,v0,v34,v3,v4,v5] .nil .nil) .nil)) (.node [v92,v0,v1,v2,v3,v4,v15] (.node [v92,v0,v1,v2,v3,v4,v247] (.node [v92,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1255,v0,v1,v2,v3,v4,v5] (.node [v92,v0,v1,v2,v3,v8,v5] .nil .nil) .nil))) (.node [v94,v409,v0,v1,v3,v4] (.node [v94,v141,v0,v1,v2,v3,v4] (.node [v94,v127,v0,v1,v2,v3,v5] (.node [v94,v406,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v94,v409,v0,v1,v2,v3,v4] (.node [v94,v129,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v94,v236,v0,v1,v2,v3,v4] (.node [v94,v405,v0,v1,v2,v3,v4] (.node [v94,v409,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v94,v0,v1,v258,v3,v4,v5] (.node [v94,v0,v34,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllrr : everyKey (rowOK 5 tree_5) tree_6llllrr = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := .node [v92,v405,v0,v2,v3,v4] tree_6llllrl tree_6llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by
  change (_ && everyKey _ tree_6llllrl && everyKey _ tree_6llllrr) = true
  rw [ok_tree_6llllrl, ok_tree_6llllrr]
  decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v88,v0,v34,v1,v3,v4,v5] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrll : BinaryTree (List W) := (.node [v418,v129,v0,v1,v3,v4,v5] (.node [v419,v0,v1,v2,v3,v4,v5] (.node [v94,v0,v1,v2,v3,v4,v15] (.node [v94,v0,v1,v2,v3,v4,v247] (.node [v94,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v94,v0,v1,v2,v3,v4,v557] .nil .nil)) (.node [v415,v0,v1,v2,v3,v4,v5] (.node [v94,v0,v1,v2,v3,v8,v5] .nil .nil) .nil)) (.node [v418,v141,v0,v1,v2,v3,v4] (.node [v418,v127,v0,v1,v2,v3,v5] (.node [v418,v122,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v418,v141,v0,v1,v2,v4,v5] (.node [v418,v141,v0,v1,v2,v4] .nil .nil) .nil))) (.node [v418,v0,v1,v2,v3,v8,v5] (.node [v418,v0,v1,v2,v3,v4,v5] (.node [v418,v0,v1,v2,v277,v4,v5] (.node [v418,v0,v34,v1,v3,v4,v5] .nil .nil) (.node [v418,v0,v1,v2,v3,v166,v5] .nil .nil)) (.node [v418,v0,v1,v2,v3,v155,v5] (.node [v418,v0,v1,v2,v3,v4,v15] .nil .nil) .nil)) (.node [v1256,v0,v1,v2,v3,v4,v5] (.node [v418,v0,v1,v2,v8,v5] (.node [v418,v0,v1,v2,v4,v8,v5] .nil .nil) .nil) (.node [v406,v392,v0,v1,v2,v3,v4] (.node [v406,v392,v0,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrll : everyKey (rowOK 5 tree_5) tree_6lllrll = true := by decide +kernel
def tree_6lllrlr : BinaryTree (List W) := (.node [v101,v0,v1,v2,v3,v4] (.node [v406,v0,v1,v258,v2,v3,v4] (.node [v406,v236,v0,v1,v2,v3,v4] (.node [v406,v141,v0,v1,v2,v3,v4] (.node [v406,v127,v0,v1,v2,v3,v5] .nil .nil) (.node [v406,v129,v0,v1,v3,v4,v5] .nil .nil)) (.node [v406,v0,v253,v1,v2,v3,v4] (.node [v406,v0,v34,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v406,v0,v1,v2,v3,v4,v15] (.node [v406,v0,v1,v2,v3,v4,v5] (.node [v406,v0,v1,v2,v3,v243,v5] .nil .nil) .nil) (.node [v406,v0,v1,v2,v3,v8,v5] (.node [v406,v0,v1,v2,v3,v4,v160] .nil .nil) .nil))) (.node [v97,v0,v1,v2,v3,v4] (.node [v99,v0,v1,v2,v3,v4] (.node [v101,v0,v1,v2,v3,v4,v5] (.node [v101,v0,v1,v2,v3,v4,v230] .nil .nil) .nil) (.node [v99,v0,v1,v2,v3,v4,v5] (.node [v99,v0,v1,v2,v3,v4,v434] .nil .nil) .nil)) (.node [v1257,v0,v1,v2,v3,v4,v5] (.node [v97,v0,v1,v2,v3,v4,v5] (.node [v97,v0,v1,v2,v3,v4,v436] .nil .nil) .nil) (.node [v438,v0,v1,v2,v3,v4,v5] (.node [v435,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrlr : everyKey (rowOK 5 tree_5) tree_6lllrlr = true := by decide +kernel
def tree_6lllrl : BinaryTree (List W) := .node [v406,v392,v0,v1,v2,v3,v5] tree_6lllrll tree_6lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by
  change (_ && everyKey _ tree_6lllrll && everyKey _ tree_6lllrlr) = true
  rw [ok_tree_6lllrll, ok_tree_6lllrlr]
  decide +kernel
def tree_6lllrrl : BinaryTree (List W) := (.node [v420,v141,v0,v1,v2,v3,v4] (.node [v113,v0,v1,v2,v3,v4,v5] (.node [v140,v0,v1,v2,v3,v4] (.node [v104,v0,v1,v2,v3,v4,v5] (.node [v104,v0,v1,v2,v3,v4] .nil .nil) (.node [v104,v0,v1,v2,v3,v4,v199] .nil .nil)) (.node [v140,v0,v1,v2,v3,v4,v171] (.node [v140,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v111,v0,v1,v2,v3,v8,v5] (.node [v111,v0,v1,v2,v3,v4,v5] (.node [v113,v0,v1,v2,v3,v8,v5] .nil .nil) .nil) (.node [v109,v0,v1,v2,v3,v8,v5] (.node [v109,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v450,v0,v1,v2,v3,v4,v5] (.node [v451,v0,v34,v1,v3,v4,v5] (.node [v420,v0,v1,v2,v3,v8,v5] (.node [v420,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v450,v129,v0,v1,v3,v4,v5] (.node [v451,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1258,v0,v1,v2,v3,v4,v5] (.node [v1259,v0,v1,v2,v3,v4,v5] (.node [v1260,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1261,v0,v1,v2,v3,v4,v5] (.node [v1262,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrrl : everyKey (rowOK 5 tree_5) tree_6lllrrl = true := by decide +kernel
def tree_6lllrrr : BinaryTree (List W) := (.node [v448,v0,v449,v1,v2,v3,v5] (.node [v448,v462,v0,v1,v2,v3,v5] (.node [v1263,v0,v1,v2,v3,v4,v5] (.node [v1264,v0,v1,v2,v3,v4,v5] (.node [v1265,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1266,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v448,v454,v0,v1,v2,v3,v5] (.node [v1267,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v448,v141,v0,v1,v2,v3,v4] (.node [v448,v127,v0,v1,v2,v3,v5] (.node [v448,v392,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v448,v228,v1,v2,v3,v4,v5] (.node [v448,v129,v0,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v448,v0,v1,v2,v3,v4,v15] (.node [v448,v0,v1,v293,v2,v3,v5] (.node [v448,v0,v246,v1,v2,v3,v5] (.node [v448,v0,v34,v1,v3,v4,v5] .nil .nil) .nil) (.node [v448,v0,v1,v2,v3,v4,v5] (.node [v448,v0,v1,v2,v3,v243,v5] .nil .nil) .nil)) (.node [v448,v449,v1,v2,v3,v4,v5] (.node [v448,v0,v1,v2,v3,v8,v5] (.node [v448,v0,v1,v2,v3,v230,v5] .nil .nil) .nil) (.node [v1268,v0,v1,v2,v3,v4,v5] (.node [v448,v449,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrrr : everyKey (rowOK 5 tree_5) tree_6lllrrr = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := .node [v1269,v0,v1,v2,v3,v4,v5] tree_6lllrrl tree_6lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by
  change (_ && everyKey _ tree_6lllrrl && everyKey _ tree_6lllrrr) = true
  rw [ok_tree_6lllrrl, ok_tree_6lllrrr]
  decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v438,v0,v1,v2,v3,v8,v5] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v94,v0,v1,v2,v3,v243,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrlll : BinaryTree (List W) := (.node [v454,v198,v0,v2,v3,v4,v5] (.node [v1270,v0,v1,v2,v3,v4,v5] (.node [v460,v0,v34,v1,v3,v4,v5] (.node [v1271,v0,v1,v2,v3,v4,v5] (.node [v1272,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1273,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1274,v0,v1,v2,v3,v4,v5] (.node [v460,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v454,v141,v0,v1,v2,v3,v4] (.node [v454,v127,v0,v1,v2,v3,v5] (.node [v454,v392,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v454,v198,v0,v1,v2,v3,v5] (.node [v454,v129,v0,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v454,v0,v1,v2,v3,v4,v15] (.node [v454,v0,v246,v2,v3,v4,v5] (.node [v454,v228,v0,v1,v2,v3,v5] (.node [v454,v198,v0,v2,v3,v5] .nil .nil) (.node [v454,v0,v34,v1,v3,v4,v5] .nil .nil)) (.node [v454,v0,v1,v2,v3,v4,v5] (.node [v454,v0,v1,v2,v3,v243,v5] .nil .nil) .nil)) (.node [v467,v0,v1,v2,v3,v4,v5] (.node [v454,v0,v1,v2,v3,v8,v5] (.node [v454,v0,v1,v2,v3,v434,v5] .nil .nil) .nil) (.node [v1275,v0,v1,v2,v3,v4,v5] (.node [v1276,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlll : everyKey (rowOK 5 tree_5) tree_6llrlll = true := by decide +kernel
def tree_6llrllr : BinaryTree (List W) := (.node [v462,v0,v1,v2,v3,v8,v5] (.node [v462,v0,v175,v1,v3,v4,v5] (.node [v462,v463,v0,v1,v3,v4,v5] (.node [v462,v129,v0,v1,v3,v4,v5] (.node [v462,v141,v0,v1,v2,v3,v4] .nil .nil) (.node [v462,v463,v0,v1,v2,v3,v5] .nil .nil)) (.node [v462,v228,v0,v1,v2,v3,v5] (.node [v462,v463,v0,v1,v3,v5] .nil .nil) .nil)) (.node [v462,v0,v1,v2,v3,v4,v5] (.node [v462,v0,v1,v293,v3,v4,v5] (.node [v462,v0,v34,v1,v3,v4,v5] .nil .nil) .nil) (.node [v462,v0,v1,v2,v3,v436,v5] (.node [v462,v0,v1,v2,v3,v4,v15] .nil .nil) .nil))) (.node [v122,v127,v0,v1,v2,v4,v5] (.node [v1277,v0,v1,v2,v3,v4,v5] (.node [v1278,v0,v1,v2,v3,v4,v5] (.node [v462,v0,v1,v3,v4,v5,v199] .nil .nil) .nil) (.node [v122,v127,v0,v1,v2,v3,v5] (.node [v471,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v122,v129,v0,v1,v3,v4,v5] (.node [v122,v141,v0,v1,v2,v3,v4] (.node [v122,v127,v0,v1,v2,v5] .nil .nil) .nil) (.node [v122,v0,v1,v2,v594,v4,v5] (.node [v122,v0,v34,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrllr : everyKey (rowOK 5 tree_5) tree_6llrllr = true := by decide +kernel
def tree_6llrll : BinaryTree (List W) := .node [v462,v127,v0,v1,v2,v3,v5] tree_6llrlll tree_6llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by
  change (_ && everyKey _ tree_6llrlll && everyKey _ tree_6llrllr) = true
  rw [ok_tree_6llrlll, ok_tree_6llrllr]
  decide +kernel
def tree_6llrlrl : BinaryTree (List W) := (.node [v392,v228,v0,v1,v2,v3,v5] (.node [v120,v0,v1,v2,v3,v4,v5] (.node [v122,v0,v1,v2,v3,v8,v5] (.node [v122,v0,v1,v2,v3,v4,v153] (.node [v122,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v122,v0,v1,v2,v3,v4,v15] .nil .nil)) (.node [v122,v0,v1,v2,v4,v15] (.node [v122,v0,v1,v2,v4,v5,v15] .nil .nil) .nil)) (.node [v392,v127,v0,v1,v2,v3,v5] (.node [v120,v0,v1,v2,v4,v5] (.node [v120,v0,v1,v2,v243,v4,v5] .nil .nil) .nil) (.node [v392,v129,v0,v1,v3,v4,v5] (.node [v392,v141,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v392,v0,v1,v2,v3,v5,v160] (.node [v392,v0,v1,v2,v3,v4,v5] (.node [v392,v0,v246,v1,v2,v3,v5] (.node [v392,v0,v34,v1,v3,v4,v5] .nil .nil) (.node [v392,v0,v1,v2,v3,v243,v4] .nil .nil)) (.node [v392,v0,v1,v2,v3,v8,v5] (.node [v392,v0,v1,v2,v3,v4,v15] .nil .nil) .nil)) (.node [v123,v0,v1,v2,v3,v5,v479] (.node [v123,v0,v1,v2,v3,v5] (.node [v123,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v118,v0,v1,v2,v3,v5] (.node [v118,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlrl : everyKey (rowOK 5 tree_5) tree_6llrlrl = true := by decide +kernel
def tree_6llrlrr : BinaryTree (List W) := (.node [v491,v129,v0,v1,v3,v4,v5] (.node [v125,v0,v1,v2,v3,v5,v199] (.node [v1279,v0,v1,v2,v3,v4,v5] (.node [v1280,v0,v1,v2,v3,v4,v5] (.node [v1281,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1282,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v125,v0,v1,v2,v3,v5] (.node [v125,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v124,v0,v1,v2,v3,v5,v171] (.node [v124,v0,v1,v2,v3,v5] (.node [v124,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v391,v0,v1,v2,v3,v4,v15] (.node [v391,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v500,v127,v0,v1,v2,v3,v5] (.node [v483,v141,v0,v1,v2,v3,v4] (.node [v493,v0,v1,v2,v3,v4,v5] (.node [v491,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1283,v0,v1,v2,v3,v4,v5] (.node [v483,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1284,v0,v1,v2,v3,v4,v5] (.node [v1285,v0,v1,v2,v3,v4,v5] (.node [v500,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v497,v141,v0,v1,v2,v3,v4] (.node [v499,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlrr : everyKey (rowOK 5 tree_5) tree_6llrlrr = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := .node [v118,v0,v1,v2,v3,v5,v247] tree_6llrlrl tree_6llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by
  change (_ && everyKey _ tree_6llrlrl && everyKey _ tree_6llrlrr) = true
  rw [ok_tree_6llrlrl, ok_tree_6llrlrr]
  decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v122,v0,v1,v2,v3,v4,v156] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrll : BinaryTree (List W) := (.node [v494,v0,v495,v1,v2,v4,v5] (.node [v494,v130,v0,v1,v2,v4,v5] (.node [v504,v0,v1,v2,v3,v4,v5] (.node [v496,v0,v1,v2,v3,v4,v5] (.node [v496,v127,v0,v1,v2,v3,v5] .nil .nil) (.node [v504,v127,v0,v1,v2,v3,v5] .nil .nil)) (.node [v502,v0,v1,v2,v3,v4,v5] (.node [v502,v141,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v494,v141,v0,v1,v2,v3,v4] (.node [v494,v127,v0,v1,v2,v3,v5] (.node [v494,v524,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v494,v520,v1,v2,v3,v4,v5] (.node [v494,v129,v0,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v494,v0,v1,v2,v545,v4,v5] (.node [v494,v0,v1,v2,v3,v4,v5] (.node [v494,v0,v550,v1,v2,v4,v5] (.node [v494,v0,v34,v1,v3,v4,v5] .nil .nil) (.node [v494,v0,v1,v554,v2,v4,v5] .nil .nil)) (.node [v494,v0,v1,v2,v3,v8,v5] (.node [v494,v0,v1,v2,v3,v4,v15] .nil .nil) .nil)) (.node [v1286,v0,v1,v2,v3,v4,v5] (.node [v494,v495,v1,v2,v4,v5] (.node [v494,v495,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v514,v141,v0,v1,v2,v3,v4] (.node [v1287,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrll : everyKey (rowOK 5 tree_5) tree_6llrrll = true := by decide +kernel
def tree_6llrrlr : BinaryTree (List W) := (.node [v130,v129,v0,v1,v3,v4,v5] (.node [v516,v127,v0,v1,v2,v3,v5] (.node [v1288,v0,v1,v2,v3,v4,v5] (.node [v512,v0,v1,v2,v3,v4,v5] (.node [v512,v127,v0,v1,v2,v3,v5] .nil .nil) (.node [v1289,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v517,v0,v1,v2,v3,v4,v5] (.node [v517,v0,v34,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v510,v0,v1,v2,v3,v4,v5] (.node [v510,v141,v0,v1,v2,v3,v4] (.node [v516,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v130,v141,v0,v1,v2,v3,v4] (.node [v130,v127,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v130,v0,v197,v2,v3,v4,v5] (.node [v130,v509,v0,v2,v3,v4,v5] (.node [v130,v509,v0,v1,v2,v4,v5] (.node [v130,v159,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v130,v520,v0,v1,v2,v4,v5] (.node [v130,v509,v0,v2,v4,v5] .nil .nil) .nil)) (.node [v130,v0,v34,v3,v4,v5] (.node [v130,v0,v34,v2,v3,v4,v5] (.node [v130,v0,v34,v1,v3,v4,v5] .nil .nil) .nil) (.node [v130,v0,v1,v2,v3,v4,v5] (.node [v130,v0,v550,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrlr : everyKey (rowOK 5 tree_5) tree_6llrrlr = true := by decide +kernel
def tree_6llrrl : BinaryTree (List W) := .node [v514,v0,v1,v2,v3,v4,v5] tree_6llrrll tree_6llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by
  change (_ && everyKey _ tree_6llrrll && everyKey _ tree_6llrrlr) = true
  rw [ok_tree_6llrrll, ok_tree_6llrrlr]
  decide +kernel
def tree_6llrrrl : BinaryTree (List W) := (.node [v524,v525,v0,v1,v2,v4,v5] (.node [v526,v0,v1,v2,v3,v4,v5] (.node [v529,v0,v1,v2,v3,v4,v5] (.node [v130,v0,v1,v2,v273,v4,v5] (.node [v130,v0,v1,v2,v3,v8,v5] .nil .nil) (.node [v130,v0,v2,v3,v4,v5,v171] .nil .nil)) (.node [v526,v127,v0,v1,v2,v3,v5] (.node [v528,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v524,v127,v0,v1,v2,v3,v5] (.node [v530,v0,v1,v2,v3,v4,v5] (.node [v530,v141,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v524,v129,v0,v1,v3,v4,v5] (.node [v524,v141,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v524,v0,v1,v554,v3,v4,v5] (.node [v524,v520,v0,v1,v2,v4,v5] (.node [v524,v525,v0,v1,v4,v5] (.node [v524,v525,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v524,v0,v34,v1,v3,v4,v5] (.node [v524,v0,v175,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v524,v0,v1,v2,v3,v8,v5] (.node [v524,v0,v1,v2,v3,v4,v15] (.node [v524,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v524,v0,v1,v3,v4,v5,v199] (.node [v524,v0,v1,v2,v555,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrrl : everyKey (rowOK 5 tree_5) tree_6llrrrl = true := by decide +kernel
def tree_6llrrrr : BinaryTree (List W) := (.node [v127,v16,v0,v1,v2,v3,v5] (.node [v127,v141,v0,v1,v2,v3] (.node [v536,v141,v0,v1,v2,v3,v4] (.node [v537,v0,v1,v2,v3,v4,v5] (.node [v1290,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v536,v127,v0,v1,v2,v3,v5] .nil .nil)) (.node [v127,v127,v0,v1,v2,v3,v5] (.node [v536,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v127,v129,v0,v1,v2,v3,v5] (.node [v127,v141,v0,v1,v2,v3,v5] (.node [v127,v141,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v127,v129,v0,v1,v3,v5] (.node [v127,v129,v0,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v127,v13,v0,v1,v2,v3,v5] (.node [v127,v409,v0,v1,v2,v3,v5] (.node [v127,v463,v0,v1,v2,v3,v5] (.node [v127,v525,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v127,v159,v0,v1,v2,v3,v5] (.node [v127,v174,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v127,v405,v0,v1,v2,v3,v5] (.node [v127,v198,v0,v1,v2,v3,v5] (.node [v127,v509,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v127,v520,v0,v1,v2,v3,v5] (.node [v127,v196,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrrr : everyKey (rowOK 5 tree_5) tree_6llrrrr = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := .node [v1291,v0,v1,v2,v3,v4,v5] tree_6llrrrl tree_6llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by
  change (_ && everyKey _ tree_6llrrrl && everyKey _ tree_6llrrrr) = true
  rw [ok_tree_6llrrrl, ok_tree_6llrrrr]
  decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v130,v0,v1,v2,v3,v4,v15] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v497,v0,v1,v2,v3,v4,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v1292,v0,v1,v2,v3,v4,v5] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrllll : BinaryTree (List W) := (.node [v127,v0,v506,v1,v2,v3,v5] (.node [v127,v0,v175,v1,v2,v3,v5] (.node [v127,v0,v495,v1,v2,v3,v5] (.node [v127,v236,v0,v1,v2,v3,v5] (.node [v127,v228,v0,v1,v2,v3,v5] .nil .nil) (.node [v127,v0,v505,v1,v2,v3,v5] .nil .nil)) (.node [v127,v0,v89,v1,v2,v3,v5] (.node [v127,v0,v449,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v127,v0,v34,v1,v3,v4,v5] (.node [v127,v0,v34,v1,v2,v3,v5] (.node [v127,v0,v197,v1,v2,v3,v5] .nil .nil) .nil) (.node [v127,v0,v550,v1,v2,v3,v5] (.node [v127,v0,v34,v1,v3,v5] .nil .nil) .nil))) (.node [v127,v0,v1,v258,v2,v3,v5] (.node [v127,v0,v1,v554,v2,v3,v5] (.node [v127,v0,v253,v1,v2,v3,v5] (.node [v127,v0,v246,v1,v2,v3,v5] .nil .nil) (.node [v127,v0,v1,v519,v2,v3,v5] .nil .nil)) (.node [v127,v0,v1,v293,v2,v3,v5] (.node [v127,v0,v1,v501,v2,v3,v5] .nil .nil) .nil)) (.node [v127,v0,v1,v2,v594,v3,v5] (.node [v127,v0,v1,v2,v257,v3,v5] (.node [v127,v0,v1,v2,v527,v3,v5] .nil .nil) .nil) (.node [v127,v0,v1,v2,v3,v3,v5] (.node [v127,v0,v1,v2,v277,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllll : everyKey (rowOK 5 tree_5) tree_6lrllll = true := by decide +kernel
def tree_6lrlllr : BinaryTree (List W) := (.node [v127,v0,v1,v2,v3,v5,v479] (.node [v127,v0,v1,v2,v3,v230,v5] (.node [v127,v0,v1,v2,v3,v243,v5] (.node [v127,v0,v1,v2,v3,v273,v5] (.node [v127,v0,v1,v2,v3,v545,v5] .nil .nil) (.node [v127,v0,v1,v2,v3,v555,v5] .nil .nil)) (.node [v127,v0,v1,v2,v3,v4,v15] (.node [v127,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v127,v0,v1,v2,v3,v8,v5] (.node [v127,v0,v1,v2,v3,v436,v5] (.node [v127,v0,v1,v2,v3,v434,v5] .nil .nil) .nil) (.node [v127,v0,v1,v2,v3,v5,v330] (.node [v127,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v127,v0,v1,v2,v3,v5,v171] (.node [v127,v0,v1,v2,v3,v5,v15] (.node [v127,v0,v1,v2,v3,v5,v557] (.node [v127,v0,v1,v2,v3,v5,v247] .nil .nil) .nil) (.node [v127,v0,v1,v2,v3,v5,v199] (.node [v127,v0,v1,v2,v3,v5,v160] .nil .nil) .nil)) (.node [v127,v0,v1,v2,v8,v5] (.node [v127,v0,v1,v2,v4,v8,v5] (.node [v127,v0,v1,v2,v3,v15] .nil .nil) .nil) (.node [v145,v0,v1,v2,v3,v4,v5] (.node [v145,v0,v1,v2,v277,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlllr : everyKey (rowOK 5 tree_5) tree_6lrlllr = true := by decide +kernel
def tree_6lrlll : BinaryTree (List W) := .node [v127,v0,v1,v2,v3,v393,v5] tree_6lrllll tree_6lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by
  change (_ && everyKey _ tree_6lrllll && everyKey _ tree_6lrlllr) = true
  rw [ok_tree_6lrllll, ok_tree_6lrlllr]
  decide +kernel
def tree_6lrllrl : BinaryTree (List W) := (.node [v141,v198,v0,v1,v2,v3,v4] (.node [v141,v463,v0,v1,v2,v3,v4] (.node [v141,v129,v0,v1,v3,v4,v5] (.node [v141,v129,v0,v1,v2,v3,v4] (.node [v141,v141,v0,v1,v2,v3,v4] .nil .nil) (.node [v141,v129,v0,v1,v3,v4] .nil .nil)) (.node [v141,v525,v0,v1,v2,v3,v4] (.node [v141,v16,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v141,v159,v0,v1,v2,v3,v4] (.node [v141,v174,v0,v1,v2,v3,v4] (.node [v141,v409,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v141,v509,v0,v1,v2,v3,v4] (.node [v141,v13,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v141,v0,v503,v1,v2,v3,v4] (.node [v141,v515,v0,v1,v2,v3,v4] (.node [v141,v196,v0,v1,v2,v3,v4] (.node [v141,v405,v0,v1,v2,v3,v4] .nil .nil) (.node [v141,v520,v0,v1,v2,v3,v4] .nil .nil)) (.node [v141,v236,v0,v1,v2,v3,v4] (.node [v141,v228,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v141,v0,v89,v1,v2,v3,v4] (.node [v141,v0,v449,v1,v2,v3,v4] (.node [v141,v0,v495,v1,v2,v3,v4] .nil .nil) .nil) (.node [v141,v0,v197,v1,v2,v3,v4] (.node [v141,v0,v175,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllrl : everyKey (rowOK 5 tree_5) tree_6lrllrl = true := by decide +kernel
def tree_6lrllrr : BinaryTree (List W) := (.node [v141,v0,v1,v2,v257,v3,v4] (.node [v141,v0,v1,v511,v2,v3,v4] (.node [v141,v0,v498,v1,v2,v3,v4] (.node [v141,v0,v34,v1,v3,v4,v5] (.node [v141,v0,v34,v1,v3,v4] .nil .nil) (.node [v141,v0,v550,v1,v2,v3,v4] .nil .nil)) (.node [v141,v0,v253,v1,v2,v3,v4] (.node [v141,v0,v246,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v141,v0,v1,v293,v2,v3,v4] (.node [v141,v0,v1,v484,v2,v3,v4] (.node [v141,v0,v1,v554,v2,v3,v4] .nil .nil) .nil) (.node [v141,v0,v1,v2,v531,v3,v4] (.node [v141,v0,v1,v258,v2,v3,v4] .nil .nil) .nil))) (.node [v141,v0,v1,v2,v3,v273,v4] (.node [v141,v0,v1,v2,v277,v3,v4] (.node [v141,v0,v1,v2,v447,v3,v4] (.node [v141,v0,v1,v2,v594,v3,v4] .nil .nil) .nil) (.node [v141,v0,v1,v2,v3,v545,v4] (.node [v141,v0,v1,v2,v3,v3,v4] .nil .nil) .nil)) (.node [v141,v0,v1,v2,v3,v4] (.node [v141,v0,v1,v2,v3,v243,v4] (.node [v141,v0,v1,v2,v3,v555,v4] .nil .nil) .nil) (.node [v141,v0,v1,v2,v3,v4,v230] (.node [v141,v0,v1,v2,v3,v4,v319] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllrr : everyKey (rowOK 5 tree_5) tree_6lrllrr = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := .node [v141,v0,v34,v1,v2,v3,v4] tree_6lrllrl tree_6lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by
  change (_ && everyKey _ tree_6lrllrl && everyKey _ tree_6lrllrr) = true
  rw [ok_tree_6lrllrl, ok_tree_6lrllrr]
  decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v145,v0,v1,v2,v3,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrll : BinaryTree (List W) := (.node [v141,v0,v1,v2,v4,v5,v15] (.node [v141,v0,v1,v2,v3,v4,v15] (.node [v141,v0,v1,v2,v3,v4,v479] (.node [v141,v0,v1,v2,v3,v4,v8] (.node [v141,v0,v1,v2,v3,v4,v436] .nil .nil) (.node [v141,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v141,v0,v1,v2,v3,v4,v557] (.node [v141,v0,v1,v2,v3,v4,v247] .nil .nil) .nil)) (.node [v141,v0,v1,v2,v3,v4,v171] (.node [v141,v0,v1,v2,v3,v4,v199] (.node [v141,v0,v1,v2,v3,v4,v160] .nil .nil) .nil) (.node [v141,v0,v1,v2,v3,v8,v5] (.node [v141,v0,v1,v2,v3,v8] .nil .nil) .nil))) (.node [v151,v0,v1,v2,v4,v5,v199] (.node [v609,v0,v1,v2,v3,v4,v5] (.node [v608,v0,v1,v2,v3,v4,v5] (.node [v141,v0,v1,v2,v4,v15] .nil .nil) (.node [v607,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v151,v0,v1,v2,v4,v5] (.node [v151,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v150,v0,v1,v2,v4,v5,v171] (.node [v150,v0,v1,v2,v4,v5] (.node [v150,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v612,v0,v1,v2,v3,v4,v5] (.node [v149,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrll : everyKey (rowOK 5 tree_5) tree_6lrlrll = true := by decide +kernel
def tree_6lrlrlr : BinaryTree (List W) := (.node [v628,v0,v1,v2,v3,v4,v5] (.node [v1293,v0,v1,v2,v3,v4,v5] (.node [v154,v0,v1,v2,v3,v4,v5] (.node [v154,v0,v1,v2,v594,v3,v4] (.node [v152,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v154,v0,v1,v2,v3,v4] .nil .nil)) (.node [v622,v0,v1,v2,v3,v4,v5] (.node [v1294,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v629,v0,v1,v2,v3,v4,v5] (.node [v629,v129,v0,v1,v3,v4,v5] (.node [v621,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v628,v129,v0,v1,v3,v4,v5] (.node [v1295,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v129,v129,v0,v1,v3,v4,v5] (.node [v632,v0,v1,v2,v3,v4,v5] (.node [v632,v129,v0,v1,v3,v4,v5] (.node [v627,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v626,v0,v1,v2,v3,v4,v5] (.node [v626,v129,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v129,v463,v0,v1,v3,v4,v5] (.node [v129,v525,v0,v1,v3,v4,v5] (.node [v129,v16,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v129,v174,v0,v1,v3,v4,v5] (.node [v129,v409,v0,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrlr : everyKey (rowOK 5 tree_5) tree_6lrlrlr = true := by decide +kernel
def tree_6lrlrl : BinaryTree (List W) := .node [v611,v0,v1,v2,v3,v4,v5] tree_6lrlrll tree_6lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by
  change (_ && everyKey _ tree_6lrlrll && everyKey _ tree_6lrlrlr) = true
  rw [ok_tree_6lrlrll, ok_tree_6lrlrlr]
  decide +kernel
def tree_6lrlrrl : BinaryTree (List W) := (.node [v129,v0,v495,v1,v3,v4,v5] (.node [v129,v196,v0,v1,v3,v4,v5] (.node [v129,v509,v0,v1,v3,v4,v5] (.node [v129,v159,v0,v3,v4,v5] (.node [v129,v159,v0,v2,v3,v4,v5] .nil .nil) (.node [v129,v13,v0,v1,v3,v4,v5] .nil .nil)) (.node [v129,v405,v0,v1,v3,v4,v5] (.node [v129,v198,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v129,v228,v0,v1,v3,v4,v5] (.node [v129,v520,v0,v1,v3,v4,v5] (.node [v129,v208,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v129,v0,v634,v1,v3,v4,v5] (.node [v129,v236,v0,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v129,v0,v34,v2,v3,v4,v5] (.node [v129,v0,v175,v1,v3,v4,v5] (.node [v129,v0,v89,v1,v3,v4,v5] (.node [v129,v0,v449,v1,v3,v4,v5] .nil .nil) .nil) (.node [v129,v0,v34,v1,v3,v4,v5] (.node [v129,v0,v197,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v129,v0,v246,v1,v3,v4,v5] (.node [v129,v0,v550,v1,v3,v4,v5] (.node [v129,v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v129,v0,v1,v1,v3,v4,v5] (.node [v129,v0,v253,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrrl : everyKey (rowOK 5 tree_5) tree_6lrlrrl = true := by decide +kernel
def tree_6lrlrrr : BinaryTree (List W) := (.node [v129,v0,v1,v594,v3,v4,v5] (.node [v129,v0,v1,v2,v3,v8,v5] (.node [v129,v0,v1,v2,v3,v4,v5] (.node [v129,v0,v1,v258,v3,v4,v5] (.node [v129,v0,v1,v293,v3,v4,v5] .nil .nil) (.node [v129,v0,v1,v2,v213,v3,v4] .nil .nil)) (.node [v129,v0,v1,v2,v3,v4,v15] (.node [v129,v0,v1,v2,v3,v4,v138] .nil .nil) .nil)) (.node [v129,v0,v1,v213,v3,v4] (.node [v129,v0,v1,v295,v3,v4,v5] (.node [v129,v0,v1,v360,v3,v4,v5] .nil .nil) .nil) (.node [v129,v0,v1,v257,v3,v4,v5] (.node [v129,v0,v1,v213,v3,v4,v5] .nil .nil) .nil))) (.node [v129,v0,v1,v3,v243,v4,v5] (.node [v129,v0,v1,v3,v545,v4,v5] (.node [v129,v0,v1,v3,v269,v4,v5] (.node [v129,v0,v1,v277,v3,v4,v5] .nil .nil) .nil) (.node [v129,v0,v1,v3,v555,v4,v5] (.node [v129,v0,v1,v3,v273,v4,v5] .nil .nil) .nil)) (.node [v129,v0,v1,v3,v4,v434,v5] (.node [v129,v0,v1,v3,v4,v230,v5] (.node [v129,v0,v1,v3,v4,v630,v5] .nil .nil) .nil) (.node [v129,v0,v1,v3,v4,v8,v5] (.node [v129,v0,v1,v3,v4,v436,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrrr : everyKey (rowOK 5 tree_5) tree_6lrlrrr = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := .node [v129,v0,v1,v554,v3,v4,v5] tree_6lrlrrl tree_6lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by
  change (_ && everyKey _ tree_6lrlrrl && everyKey _ tree_6lrlrrr) = true
  rw [ok_tree_6lrlrrl, ok_tree_6lrlrrr]
  decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v129,v159,v0,v1,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v141,v0,v1,v2,v3,v4,v434] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrlll : BinaryTree (List W) := (.node [v1296,v0,v1,v2,v3,v4,v5] (.node [v129,v0,v1,v3,v4,v5,v199] (.node [v129,v0,v1,v3,v4,v5,v557] (.node [v129,v0,v1,v3,v4,v5,v479] (.node [v129,v0,v1,v3,v4,v5,v138] .nil .nil) (.node [v129,v0,v1,v3,v4,v5,v247] .nil .nil)) (.node [v129,v0,v1,v3,v4,v5,v160] (.node [v129,v0,v1,v3,v4,v5,v15] .nil .nil) .nil)) (.node [v129,v0,v1,v3,v4,v15] (.node [v129,v0,v1,v3,v4,v138] (.node [v129,v0,v1,v3,v4,v5,v171] .nil .nil) .nil) (.node [v664,v0,v1,v2,v3,v4,v5] (.node [v129,v0,v1,v3,v8,v5] .nil .nil) .nil))) (.node [v16,v0,v1,v2,v3,v4,v5] (.node [v16,v0,v34,v1,v3,v4,v5] (.node [v16,v196,v1,v2,v3,v4,v5] (.node [v16,v159,v0,v2,v3,v4,v5] .nil .nil) (.node [v16,v0,v197,v2,v3,v4,v5] .nil .nil)) (.node [v16,v0,v34,v3,v4,v5] (.node [v16,v0,v34,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v16,v0,v2,v3,v4,v5,v171] (.node [v16,v0,v1,v2,v3,v8,v5] (.node [v16,v0,v1,v2,v3,v4,v15] .nil .nil) .nil) (.node [v16,v2,v3,v4,v5,v171] (.node [v16,v1,v2,v3,v4,v5,v171] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlll : everyKey (rowOK 5 tree_5) tree_6lrrlll = true := by decide +kernel
def tree_6lrrllr : BinaryTree (List W) := (.node [v525,v0,v34,v1,v3,v4,v5] (.node [v678,v0,v1,v2,v3,v4,v5] (.node [v671,v0,v1,v2,v3,v4,v5] (.node [v672,v0,v1,v2,v3,v4,v5] (.node [v1297,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v677,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1298,v0,v1,v2,v3,v4,v5] (.node [v679,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1299,v0,v1,v2,v3,v4,v5] (.node [v1300,v0,v1,v2,v3,v4,v5] (.node [v682,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v525,v409,v0,v1,v3,v4,v5] (.node [v1301,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v525,v0,v1,v2,v3,v4,v5] (.node [v525,v0,v1,v258,v3,v4,v5] (.node [v525,v0,v1,v554,v2,v4,v5] (.node [v525,v0,v186,v2,v3,v4,v5] .nil .nil) .nil) (.node [v525,v0,v1,v2,v212,v3,v4] (.node [v525,v0,v1,v2,v188,v3,v5] .nil .nil) .nil)) (.node [v525,v0,v1,v2,v3,v189,v5] (.node [v525,v0,v1,v2,v3,v4,v15] (.node [v525,v0,v1,v2,v3,v4,v191] .nil .nil) .nil) (.node [v525,v0,v1,v3,v555,v4,v5] (.node [v525,v0,v1,v2,v3,v8,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrllr : everyKey (rowOK 5 tree_5) tree_6lrrllr = true := by decide +kernel
def tree_6lrrll : BinaryTree (List W) := .node [v673,v0,v1,v2,v3,v4,v5] tree_6lrrlll tree_6lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by
  change (_ && everyKey _ tree_6lrrlll && everyKey _ tree_6lrrllr) = true
  rw [ok_tree_6lrrlll, ok_tree_6lrrllr]
  decide +kernel
def tree_6lrrlrl : BinaryTree (List W) := (.node [v463,v0,v1,v3,v4,v436,v5] (.node [v1302,v0,v1,v2,v3,v4,v5] (.node [v168,v0,v1,v3,v273,v4,v5] (.node [v541,v0,v1,v2,v3,v4,v5] (.node [v582,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v168,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1303,v0,v1,v2,v3,v4,v5] (.node [v168,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v463,v0,v1,v2,v3,v4,v5] (.node [v463,v0,v1,v293,v2,v3,v5] (.node [v463,v0,v34,v1,v3,v4,v5] .nil .nil) .nil) (.node [v463,v0,v1,v2,v3,v8,v5] (.node [v463,v0,v1,v2,v3,v4,v15] .nil .nil) .nil))) (.node [v409,v0,v175,v1,v3,v4,v5] (.node [v173,v0,v1,v3,v4,v434,v5] (.node [v173,v0,v1,v2,v3,v4,v5] (.node [v1304,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1305,v0,v1,v2,v3,v4,v5] (.node [v173,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v409,v0,v1,v554,v3,v4,v5] (.node [v409,v0,v105,v2,v3,v4,v5] (.node [v409,v0,v34,v1,v3,v4,v5] .nil .nil) .nil) (.node [v409,v0,v1,v2,v3,v4,v5] (.node [v409,v0,v1,v258,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlrl : everyKey (rowOK 5 tree_5) tree_6lrrlrl = true := by decide +kernel
def tree_6lrrlrr : BinaryTree (List W) := (.node [v1306,v0,v1,v2,v3,v4,v5] (.node [v172,v0,v1,v3,v4,v5,v247] (.node [v409,v0,v182,v2,v3,v4,v5] (.node [v409,v0,v1,v3,v4,v5,v557] (.node [v409,v0,v1,v2,v3,v8,v5] .nil .nil) (.node [v409,v0,v1,v3,v4,v5,v199] .nil .nil)) (.node [v172,v0,v1,v3,v4,v5] (.node [v172,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v79,v0,v1,v3,v4,v5] (.node [v79,v0,v1,v2,v3,v4,v15] (.node [v79,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v79,v0,v1,v3,v4,v15] (.node [v79,v0,v1,v3,v4,v5,v15] .nil .nil) .nil))) (.node [v174,v0,v1,v2,v3,v8,v5] (.node [v174,v0,v34,v1,v3,v4,v5] (.node [v174,v0,v175,v1,v3,v4,v5] (.node [v174,v13,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v174,v0,v1,v2,v3,v4,v15] (.node [v174,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v174,v175,v1,v3,v4,v5] (.node [v174,v175,v1,v2,v3,v4,v5] (.node [v174,v0,v1,v3,v4,v5,v199] .nil .nil) .nil) (.node [v176,v0,v1,v3,v4,v5] (.node [v176,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlrr : everyKey (rowOK 5 tree_5) tree_6lrrlrr = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := .node [v409,v0,v1,v2,v3,v4,v15] tree_6lrrlrl tree_6lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by
  change (_ && everyKey _ tree_6lrrlrl && everyKey _ tree_6lrrlrr) = true
  rw [ok_tree_6lrrlrl, ok_tree_6lrrlrr]
  decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v525,v0,v192,v2,v3,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrll : BinaryTree (List W) := (.node [v183,v0,v1,v2,v3,v5] (.node [v1307,v0,v1,v2,v3,v4,v5] (.node [v1308,v0,v1,v2,v3,v4,v5] (.node [v110,v0,v1,v2,v3,v4,v5] (.node [v1309,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v110,v0,v1,v2,v3,v8,v5] .nil .nil)) (.node [v701,v0,v1,v2,v3,v4,v5] (.node [v1310,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1311,v0,v1,v2,v3,v4,v5] (.node [v1312,v0,v1,v2,v3,v4,v5] (.node [v1313,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v183,v0,v1,v2,v3,v4,v5] (.node [v183,v0,v1,v554,v2,v3,v5] .nil .nil) .nil))) (.node [v1314,v0,v1,v2,v3,v4,v5] (.node [v1315,v0,v1,v2,v3,v4,v5] (.node [v187,v0,v1,v2,v3,v4] (.node [v187,v0,v1,v554,v2,v3,v4] .nil .nil) (.node [v187,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1316,v0,v1,v2,v3,v4,v5] (.node [v1317,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v159,v198,v0,v2,v3,v4,v5] (.node [v1318,v0,v1,v2,v3,v4,v5] (.node [v1319,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v159,v0,v34,v1,v3,v4,v5] (.node [v159,v196,v0,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrll : everyKey (rowOK 5 tree_5) tree_6lrrrll = true := by decide +kernel
def tree_6lrrrlr : BinaryTree (List W) := (.node [v13,v0,v1,v2,v3,v8,v5] (.node [v711,v0,v1,v2,v3,v4,v5] (.node [v159,v0,v2,v257,v3,v4,v5] (.node [v159,v0,v1,v2,v3,v4,v15] (.node [v159,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v159,v0,v1,v2,v3,v8,v5] .nil .nil)) (.node [v159,v0,v2,v3,v4,v5,v247] (.node [v159,v0,v2,v3,v273,v4,v5] .nil .nil) .nil)) (.node [v13,v0,v34,v1,v3,v4,v5] (.node [v13,v0,v175,v1,v3,v4,v5] (.node [v1320,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v4,v15] (.node [v13,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1321,v0,v1,v2,v3,v4,v5] (.node [v13,v1,v3,v4,v5,v199] (.node [v13,v1,v2,v3,v4,v5,v199] (.node [v13,v0,v1,v3,v4,v5,v199] .nil .nil) .nil) (.node [v712,v0,v1,v2,v3,v4,v5] (.node [v1322,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1323,v0,v1,v2,v3,v4,v5] (.node [v1324,v0,v1,v2,v3,v4,v5] (.node [v1325,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1326,v0,v1,v2,v3,v4,v5] (.node [v1327,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrlr : everyKey (rowOK 5 tree_5) tree_6lrrrlr = true := by decide +kernel
def tree_6lrrrl : BinaryTree (List W) := .node [v159,v0,v246,v2,v3,v4,v5] tree_6lrrrll tree_6lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by
  change (_ && everyKey _ tree_6lrrrll && everyKey _ tree_6lrrrlr) = true
  rw [ok_tree_6lrrrll, ok_tree_6lrrrlr]
  decide +kernel
def tree_6lrrrrl : BinaryTree (List W) := (.node [v509,v0,v1,v2,v3,v8,v5] (.node [v509,v0,v1,v218,v2,v3,v5] (.node [v509,v0,v34,v1,v3,v4,v5] (.node [v1328,v0,v1,v2,v3,v4,v5] (.node [v1329,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1330,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v509,v0,v550,v1,v2,v4,v5] (.node [v509,v0,v219,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v509,v0,v1,v2,v3,v4,v223] (.node [v509,v0,v1,v2,v3,v4,v5] (.node [v509,v0,v1,v220,v2,v3,v4] .nil .nil) .nil) (.node [v509,v0,v1,v2,v3,v221,v5] (.node [v509,v0,v1,v2,v3,v4,v15] .nil .nil) .nil))) (.node [v1331,v0,v1,v2,v3,v4,v5] (.node [v584,v0,v1,v2,v3,v4,v5] (.node [v509,v0,v2,v3,v273,v4,v5] (.node [v509,v0,v1,v225,v3,v4,v5] .nil .nil) .nil) (.node [v637,v0,v1,v2,v3,v4,v5] (.node [v542,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v198,v0,v34,v2,v3,v4,v5] (.node [v198,v0,v34,v1,v3,v4,v5] (.node [v713,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v198,v0,v210,v1,v3,v4,v5] (.node [v198,v0,v34,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrrl = true := by decide +kernel
def tree_6lrrrrr : BinaryTree (List W) := (.node [v405,v0,v253,v1,v2,v3,v4] (.node [v178,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v216,v3,v4,v5] (.node [v198,v0,v1,v2,v3,v4,v15] (.node [v198,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v198,v0,v1,v2,v3,v8,v5] .nil .nil)) (.node [v1332,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v2,v3,v4,v434,v5] .nil .nil) .nil)) (.node [v1333,v0,v1,v2,v3,v4,v5] (.node [v178,v0,v2,v3,v4,v5] (.node [v178,v0,v2,v3,v4,v436,v5] .nil .nil) .nil) (.node [v405,v0,v205,v1,v3,v4,v5] (.node [v405,v0,v34,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v405,v0,v2,v3,v4,v5,v247] (.node [v405,v0,v1,v2,v3,v4,v15] (.node [v405,v0,v1,v2,v3,v4,v5] (.node [v405,v0,v1,v258,v2,v3,v4] .nil .nil) .nil) (.node [v405,v0,v1,v207,v3,v4,v5] (.node [v405,v0,v1,v2,v3,v8,v5] .nil .nil) .nil)) (.node [v196,v0,v197,v2,v3,v4,v5] (.node [v722,v0,v1,v2,v3,v4,v5] (.node [v636,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v196,v0,v34,v2,v3,v4,v5] (.node [v196,v0,v34,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrrr = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := .node [v198,v0,v246,v1,v2,v3,v5] tree_6lrrrrl tree_6lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by
  change (_ && everyKey _ tree_6lrrrrl && everyKey _ tree_6lrrrrr) = true
  rw [ok_tree_6lrrrrl, ok_tree_6lrrrrr]
  decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v1334,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v176,v0,v1,v3,v4,v5,v171] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v129,v0,v1,v3,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v127,v513,v0,v1,v2,v3,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rlllll : BinaryTree (List W) := (.node [v23,v0,v1,v2,v3,v4,v5] (.node [v196,v197,v1,v2,v3,v4,v5] (.node [v196,v0,v1,v2,v3,v8,v5] (.node [v196,v0,v1,v2,v3,v4,v5] (.node [v196,v0,v276,v1,v3,v4,v5] .nil .nil) (.node [v196,v0,v1,v2,v3,v4,v15] .nil .nil)) (.node [v196,v0,v2,v3,v4,v5,v171] (.node [v196,v0,v1,v366,v3,v4,v5] .nil .nil) .nil)) (.node [v200,v0,v2,v3,v4,v5] (.node [v200,v0,v1,v2,v3,v4,v5] (.node [v196,v197,v2,v3,v4,v5] .nil .nil) .nil) (.node [v725,v0,v1,v2,v3,v4,v5] (.node [v200,v0,v2,v3,v4,v5,v199] .nil .nil) .nil))) (.node [v208,v0,v1,v2,v3,v4,v5] (.node [v726,v0,v1,v2,v3,v4,v5] (.node [v112,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4,v15] .nil .nil) (.node [v112,v0,v1,v2,v3,v8,v5] .nil .nil)) (.node [v1335,v0,v1,v2,v3,v4,v5] (.node [v729,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1336,v0,v1,v2,v3,v4,v5] (.node [v1337,v0,v1,v2,v3,v4,v5] (.node [v731,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v217,v0,v1,v2,v3,v4,v5] (.node [v217,v0,v550,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllll : everyKey (rowOK 5 tree_5) tree_6rlllll = true := by decide +kernel
def tree_6rllllr : BinaryTree (List W) := (.node [v520,v0,v379,v1,v2,v3,v5] (.node [v518,v0,v34,v1,v3,v4,v5] (.node [v741,v0,v1,v2,v3,v4,v5] (.node [v215,v0,v1,v2,v3,v4] (.node [v215,v0,v550,v1,v2,v3,v4] .nil .nil) (.node [v215,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1338,v0,v1,v2,v3,v4,v5] (.node [v1339,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v520,v0,v34,v1,v3,v4,v5] (.node [v520,v0,v495,v1,v2,v4,v5] (.node [v518,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v520,v0,v284,v1,v3,v4,v5] (.node [v520,v0,v282,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v520,v0,v1,v2,v3,v4,v15] (.node [v520,v0,v1,v554,v2,v4,v5] (.node [v520,v0,v550,v1,v2,v4,v5] (.node [v520,v0,v378,v1,v2,v3,v4] .nil .nil) .nil) (.node [v520,v0,v1,v2,v3,v4,v380] (.node [v520,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v520,v0,v1,v2,v545,v4,v5] (.node [v520,v0,v1,v2,v3,v8,v5] (.node [v520,v0,v1,v2,v3,v381,v5] .nil .nil) .nil) (.node [v520,v0,v2,v3,v374,v4,v5] (.node [v520,v0,v1,v3,v371,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllllr : everyKey (rowOK 5 tree_5) tree_6rllllr = true := by decide +kernel
def tree_6rllll : BinaryTree (List W) := .node [v217,v0,v1,v2,v3,v5] tree_6rlllll tree_6rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by
  change (_ && everyKey _ tree_6rlllll && everyKey _ tree_6rllllr) = true
  rw [ok_tree_6rlllll, ok_tree_6rllllr]
  decide +kernel
def tree_6rlllrl : BinaryTree (List W) := (.node [v461,v0,v34,v1,v3,v4,v5] (.node [v544,v0,v1,v2,v3,v4,v5] (.node [v515,v0,v1,v2,v3,v4,v5] (.node [v521,v0,v1,v2,v3,v4,v5] (.node [v520,v1,v2,v545,v4,v5] .nil .nil) (.node [v532,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v513,v0,v1,v2,v3,v4,v5] (.node [v587,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v749,v0,v1,v2,v3,v4,v5] (.node [v750,v0,v1,v2,v3,v4,v5] (.node [v747,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1340,v0,v1,v2,v3,v4,v5] (.node [v746,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v228,v0,v1,v2,v3,v243,v5] (.node [v228,v0,v279,v1,v3,v4,v5] (.node [v228,v0,v449,v1,v2,v3,v5] (.node [v461,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v228,v0,v34,v1,v3,v4,v5] .nil .nil)) (.node [v228,v0,v1,v293,v2,v3,v5] (.node [v228,v0,v246,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v228,v0,v1,v2,v3,v230,v5] (.node [v228,v0,v1,v2,v3,v4,v15] (.node [v228,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v228,v0,v1,v3,v4,v368,v5] (.node [v228,v0,v1,v2,v3,v8,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllrl : everyKey (rowOK 5 tree_5) tree_6rlllrl = true := by decide +kernel
def tree_6rlllrr : BinaryTree (List W) := (.node [v668,v0,v34,v1,v3,v4,v5] (.node [v1341,v0,v1,v2,v3,v4,v5] (.node [v1342,v0,v1,v2,v3,v4,v5] (.node [v1343,v0,v1,v2,v3,v4,v5] (.node [v228,v1,v2,v3,v230,v5] .nil .nil) (.node [v469,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1344,v0,v1,v2,v3,v4,v5] (.node [v1345,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1346,v0,v1,v2,v3,v4,v5] (.node [v756,v0,v1,v2,v3,v4,v5] (.node [v753,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v404,v0,v1,v2,v3,v4,v5] (.node [v404,v0,v34,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v236,v0,v253,v1,v2,v3,v4] (.node [v11,v0,v1,v2,v3,v8,v5] (.node [v11,v0,v1,v2,v3,v4,v5] (.node [v668,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v236,v0,v34,v1,v3,v4,v5] (.node [v236,v0,v89,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v236,v0,v1,v2,v3,v4,v5] (.node [v236,v0,v1,v2,v3,v243,v4] (.node [v236,v0,v1,v258,v2,v3,v4] .nil .nil) .nil) (.node [v236,v0,v1,v2,v3,v4,v15] (.node [v236,v0,v1,v2,v3,v4,v479] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllrr : everyKey (rowOK 5 tree_5) tree_6rlllrr = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := .node [v228,v1,v2,v3,v4,v230,v5] tree_6rlllrl tree_6rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by
  change (_ && everyKey _ tree_6rlllrl && everyKey _ tree_6rlllrr) = true
  rw [ok_tree_6rlllrl, ok_tree_6rlllrr]
  decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v520,v1,v2,v3,v545,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrll : BinaryTree (List W) := (.node [v239,v0,v1,v2,v3,v4,v5] (.node [v759,v0,v1,v2,v3,v4,v5] (.node [v1347,v0,v1,v2,v3,v4,v5] (.node [v236,v1,v2,v3,v4,v479] (.node [v236,v1,v2,v3,v4,v5,v479] .nil .nil) (.node [v1348,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1349,v0,v1,v2,v3,v4,v5] (.node [v1350,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v762,v0,v1,v2,v3,v4,v5] (.node [v1351,v0,v1,v2,v3,v4,v5] (.node [v1352,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v35,v0,v1,v2,v3,v4,v15] (.node [v35,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1353,v1,v2,v3,v4,v5] (.node [v0,v1354,v1,v2,v3,v4,v5] (.node [v0,v724,v1,v2,v3,v4,v5] (.node [v0,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1355,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v634,v1,v2,v3,v4,v5] (.node [v0,v1356,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v401,v1,v2,v3,v4,v5] (.node [v0,v1357,v1,v2,v3,v4,v5] (.node [v0,v1358,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v400,v1,v2,v3,v4,v5] (.node [v0,v1359,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrll : everyKey (rowOK 5 tree_5) tree_6rllrll = true := by decide +kernel
def tree_6rllrlr : BinaryTree (List W) := (.node [v0,v505,v1,v2,v3,v4,v5] (.node [v0,v377,v1,v2,v3,v4,v5] (.node [v0,v457,v1,v2,v3,v4,v5] (.node [v0,v458,v1,v2,v3,v4,v5] (.node [v0,v1360,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1361,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v377,v495,v1,v2,v3,v5] (.node [v0,v456,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v376,v1,v2,v3,v4] (.node [v0,v376,v495,v1,v2,v3,v4] (.node [v0,v377,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v503,v1,v2,v3,v4,v5] (.node [v0,v376,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1362,v1,v2,v3,v4,v5] (.node [v0,v1363,v1,v2,v3,v4,v5] (.node [v0,v507,v1,v2,v3,v4,v5] (.node [v0,v508,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1364,v1,v2,v3,v4,v5] (.node [v0,v1365,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v495,v1,v2,v3,v4,v281] (.node [v0,v495,v1,v2,v3,v4,v5] (.node [v0,v495,v34,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v495,v1,v2,v3,v382,v5] (.node [v0,v495,v1,v2,v3,v4,v15] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrlr : everyKey (rowOK 5 tree_5) tree_6rllrlr = true := by decide +kernel
def tree_6rllrl : BinaryTree (List W) := .node [v0,v399,v1,v2,v3,v4,v5] tree_6rllrll tree_6rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by
  change (_ && everyKey _ tree_6rllrll && everyKey _ tree_6rllrlr) = true
  rw [ok_tree_6rllrll, ok_tree_6rllrlr]
  decide +kernel
def tree_6rllrrl : BinaryTree (List W) := (.node [v0,v782,v1,v2,v3,v4,v5] (.node [v0,v1366,v1,v2,v3,v4,v5] (.node [v0,v547,v1,v2,v3,v4,v5] (.node [v0,v781,v1,v2,v3,v4,v5] (.node [v0,v781,v34,v1,v3,v4,v5] .nil .nil) (.node [v0,v585,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1367,v1,v2,v3,v4,v5] (.node [v0,v1368,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v449,v1,v2,v3,v4,v15] (.node [v0,v449,v1,v2,v3,v4,v5] (.node [v0,v449,v34,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v782,v34,v1,v3,v4,v5] (.node [v0,v449,v1,v2,v3,v8,v5] .nil .nil) .nil))) (.node [v0,v89,v1,v2,v3,v4,v15] (.node [v0,v1369,v1,v2,v3,v4,v5] (.node [v0,v1370,v1,v2,v3,v4,v5] (.node [v0,v1371,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v89,v1,v2,v3,v4,v5] (.node [v0,v89,v34,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v757,v34,v1,v3,v4,v5] (.node [v0,v1372,v1,v2,v3,v4,v5] (.node [v0,v89,v1,v2,v3,v8,v5] .nil .nil) .nil) (.node [v0,v175,v34,v1,v3,v4,v5] (.node [v0,v757,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrrl : everyKey (rowOK 5 tree_5) tree_6rllrrl = true := by decide +kernel
def tree_6rllrrr : BinaryTree (List W) := (.node [v0,v77,v1,v2,v3,v4,v15] (.node [v0,v197,v1,v2,v3,v4,v5] (.node [v0,v175,v1,v3,v555,v4,v5] (.node [v0,v175,v1,v2,v3,v4,v15] (.node [v0,v175,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v175,v1,v2,v3,v8,v5] .nil .nil)) (.node [v0,v197,v34,v1,v3,v4,v5] (.node [v0,v175,v1,v3,v4,v436,v5] .nil .nil) .nil)) (.node [v0,v197,v2,v3,v273,v4,v5] (.node [v0,v197,v1,v2,v3,v8,v5] (.node [v0,v197,v1,v2,v3,v4,v15] .nil .nil) .nil) (.node [v0,v77,v1,v2,v3,v4,v5] (.node [v0,v1373,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1374,v1,v2,v3,v4,v5] (.node [v0,v1375,v1,v2,v3,v4,v5] (.node [v0,v114,v1,v2,v3,v8,v5] (.node [v0,v114,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1376,v1,v2,v3,v4,v5] (.node [v0,v1377,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v784,v1,v2,v3,v4,v5] (.node [v0,v1378,v1,v2,v3,v4,v5] (.node [v0,v1379,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v249,v34,v1,v3,v4,v5] (.node [v0,v1380,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrrr : everyKey (rowOK 5 tree_5) tree_6rllrrr = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := .node [v0,v175,v1,v258,v3,v4,v5] tree_6rllrrl tree_6rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by
  change (_ && everyKey _ tree_6rllrrl && everyKey _ tree_6rllrrr) = true
  rw [ok_tree_6rllrrl, ok_tree_6rllrrr]
  decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v495,v1,v2,v3,v8,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v236,v0,v1,v2,v3,v8,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrlll : BinaryTree (List W) := (.node [v0,v34,v1,v2,v3,v8,v5] (.node [v0,v34,v1,v1,v3,v4,v5] (.node [v0,v34,v246,v2,v3,v4,v5] (.node [v0,v34,v550,v1,v3,v4,v5] (.node [v0,v34,v34,v1,v3,v4,v5] .nil .nil) (.node [v0,v34,v246,v1,v3,v4,v5] .nil .nil)) (.node [v0,v34,v253,v1,v3,v4,v5] (.node [v0,v34,v246,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v34,v1,v258,v3,v4,v5] (.node [v0,v34,v1,v293,v3,v4,v5] (.node [v0,v34,v1,v554,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v1,v2,v3,v4,v15] (.node [v0,v34,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v34,v1,v3,v555,v4,v5] (.node [v0,v34,v1,v3,v545,v4,v5] (.node [v0,v34,v1,v594,v3,v4,v5] (.node [v0,v34,v1,v257,v3,v4,v5] .nil .nil) (.node [v0,v34,v1,v277,v3,v4,v5] .nil .nil)) (.node [v0,v34,v1,v3,v273,v4,v5] (.node [v0,v34,v1,v3,v522,v4,v5] .nil .nil) .nil)) (.node [v0,v34,v1,v3,v4,v783,v5] (.node [v0,v34,v1,v3,v4,v230,v5] (.node [v0,v34,v1,v3,v243,v4,v5] .nil .nil) .nil) (.node [v0,v34,v1,v3,v4,v436,v5] (.node [v0,v34,v1,v3,v4,v434,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlll : everyKey (rowOK 5 tree_5) tree_6rlrlll = true := by decide +kernel
def tree_6rlrllr : BinaryTree (List W) := (.node [v0,v34,v2,v257,v3,v4,v5] (.node [v0,v34,v1,v3,v4,v5,v160] (.node [v0,v34,v1,v3,v4,v5,v247] (.node [v0,v34,v1,v3,v4,v5,v479] (.node [v0,v34,v1,v3,v4,v5] .nil .nil) (.node [v0,v34,v1,v3,v4,v5,v408] .nil .nil)) (.node [v0,v34,v1,v3,v4,v5,v15] (.node [v0,v34,v1,v3,v4,v5,v557] .nil .nil) .nil)) (.node [v0,v34,v1,v3,v4,v5,v171] (.node [v0,v34,v1,v3,v4,v5,v199] (.node [v0,v34,v1,v3,v4,v5,v452] .nil .nil) .nil) (.node [v0,v34,v1,v3,v8,v5] (.node [v0,v34,v1,v3,v4,v15] .nil .nil) .nil))) (.node [v0,v276,v1,v2,v3,v4,v5] (.node [v0,v34,v257,v3,v4,v5] (.node [v0,v34,v2,v3,v4,v5,v247] (.node [v0,v34,v2,v3,v273,v4,v5] .nil .nil) .nil) (.node [v0,v34,v3,v4,v5,v247] (.node [v0,v34,v3,v273,v4,v5] .nil .nil) .nil)) (.node [v0,v105,v1,v2,v3,v4,v5] (.node [v0,v640,v1,v2,v3,v4,v5] (.node [v0,v276,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v205,v1,v2,v3,v4,v5] (.node [v0,v105,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrllr : everyKey (rowOK 5 tree_5) tree_6rlrllr = true := by decide +kernel
def tree_6rlrll : BinaryTree (List W) := .node [v0,v34,v1,v3,v4,v8,v5] tree_6rlrlll tree_6rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by
  change (_ && everyKey _ tree_6rlrlll && everyKey _ tree_6rlrllr) = true
  rw [ok_tree_6rlrlll, ok_tree_6rlrllr]
  decide +kernel
def tree_6rlrlrl : BinaryTree (List W) := (.node [v0,v284,v1,v3,v4,v5] (.node [v0,v1381,v1,v2,v3,v4,v5] (.node [v0,v279,v1,v3,v4,v5] (.node [v0,v639,v1,v2,v3,v4,v5] (.node [v0,v1382,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v279,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v210,v1,v3,v4,v5] (.node [v0,v210,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v186,v1,v2,v3,v4,v5] (.node [v0,v282,v2,v3,v4,v5] (.node [v0,v282,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v284,v1,v2,v3,v4,v5] (.node [v0,v186,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1383,v1,v2,v3,v4,v5] (.node [v0,v379,v1,v2,v3,v5] (.node [v0,v219,v1,v3,v4,v5] (.node [v0,v219,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v379,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v378,v1,v2,v3,v4,v5] (.node [v0,v378,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v550,v1,v2,v3,v4,v222] (.node [v0,v550,v1,v2,v3,v4,v5] (.node [v0,v1384,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v550,v1,v2,v3,v224,v5] (.node [v0,v550,v1,v2,v3,v4,v15] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlrl : everyKey (rowOK 5 tree_5) tree_6rlrlrl = true := by decide +kernel
def tree_6rlrlrr : BinaryTree (List W) := (.node [v0,v1385,v1,v2,v3,v4,v5] (.node [v0,v506,v1,v2,v3,v4,v5] (.node [v0,v1386,v1,v2,v3,v4,v5] (.node [v0,v550,v2,v3,v273,v4,v5] (.node [v0,v550,v1,v2,v273,v4,v5] .nil .nil) (.node [v0,v550,v2,v273,v4,v5] .nil .nil)) (.node [v0,v591,v1,v2,v3,v4,v5] (.node [v0,v498,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v793,v1,v2,v3,v4,v5] (.node [v0,v794,v1,v2,v3,v4,v5] (.node [v0,v552,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v641,v1,v2,v3,v4,v5] (.node [v0,v1387,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v246,v2,v3,v4,v434,v5] (.node [v0,v246,v1,v2,v3,v4,v15] (.node [v0,v246,v1,v2,v3,v4,v5] (.node [v0,v246,v1,v2,v3,v243,v5] .nil .nil) .nil) (.node [v0,v246,v1,v2,v3,v8,v5] (.node [v0,v246,v1,v2,v3,v434,v5] .nil .nil) .nil)) (.node [v0,v799,v1,v2,v3,v4,v5] (.node [v0,v796,v1,v2,v3,v4,v5] (.node [v0,v246,v2,v3,v434,v5] .nil .nil) .nil) (.node [v0,v798,v1,v2,v3,v4,v5] (.node [v0,v1388,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlrr : everyKey (rowOK 5 tree_5) tree_6rlrlrr = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := .node [v0,v550,v1,v2,v3,v8,v5] tree_6rlrlrl tree_6rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by
  change (_ && everyKey _ tree_6rlrlrl && everyKey _ tree_6rlrlrr) = true
  rw [ok_tree_6rlrlrl, ok_tree_6rlrlrr]
  decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v205,v1,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrll : BinaryTree (List W) := (.node [v0,v253,v1,v2,v3,v8,v5] (.node [v0,v41,v1,v2,v3,v4,v5] (.node [v0,v185,v2,v3,v4,v436,v5] (.node [v0,v795,v1,v2,v3,v4,v5] (.node [v0,v800,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v185,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v801,v1,v2,v3,v4,v5] (.node [v0,v185,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v253,v1,v2,v3,v4,v5] (.node [v0,v253,v1,v2,v3,v243,v4] (.node [v0,v41,v1,v2,v3,v8,v5] .nil .nil) .nil) (.node [v0,v253,v1,v2,v3,v4,v15] (.node [v0,v253,v1,v2,v3,v4,v247] .nil .nil) .nil))) (.node [v0,v802,v1,v2,v3,v4,v5] (.node [v0,v1389,v1,v2,v3,v4,v5] (.node [v0,v253,v2,v3,v4,v247] (.node [v0,v253,v2,v3,v4,v5,v247] .nil .nil) (.node [v0,v1390,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v803,v1,v2,v3,v4,v5] (.node [v0,v804,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v39,v1,v2,v3,v4,v5] (.node [v0,v642,v1,v2,v3,v4,v5] (.node [v0,v1391,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v48,v1,v2,v3,v4,v5] (.node [v0,v39,v1,v2,v3,v4,v15] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrll : everyKey (rowOK 5 tree_5) tree_6rlrrll = true := by decide +kernel
def tree_6rlrrlr : BinaryTree (List W) := (.node [v0,v1,v1392,v2,v3,v4,v5] (.node [v0,v1,v817,v2,v3,v4,v5] (.node [v0,v1,v813,v2,v3,v4,v5] (.node [v0,v209,v2,v3,v4,v5,v199] (.node [v0,v209,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v812,v2,v3,v4,v5] (.node [v0,v1,v814,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v815,v2,v3,v4,v5] (.node [v0,v1,v412,v2,v3,v4,v5] (.node [v0,v1,v816,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v818,v2,v3,v4,v5] (.node [v0,v1,v411,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v218,v2,v3,v5] (.node [v0,v1,v465,v2,v3,v4,v5] (.node [v0,v1,v821,v2,v3,v4,v5] (.node [v0,v1,v466,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v218,v2,v3,v4,v5] (.node [v0,v1,v820,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v523,v2,v3,v4,v5] (.node [v0,v1,v220,v2,v3,v4,v5] (.node [v0,v1,v220,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v519,v2,v3,v4,v5] (.node [v0,v1,v511,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrlr : everyKey (rowOK 5 tree_5) tree_6rlrrlr = true := by decide +kernel
def tree_6rlrrl : BinaryTree (List W) := .node [v0,v209,v1,v2,v3,v4,v5] tree_6rlrrll tree_6rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by
  change (_ && everyKey _ tree_6rlrrll && everyKey _ tree_6rlrrlr) = true
  rw [ok_tree_6rlrrll, ok_tree_6rlrrlr]
  decide +kernel
def tree_6rlrrrl : BinaryTree (List W) := (.node [v0,v1,v554,v2,v3,v4,v5] (.node [v0,v1,v1224,v2,v3,v4,v5] (.node [v0,v1,v1393,v2,v3,v4,v5] (.node [v0,v1,v192,v2,v3,v4,v5] (.node [v0,v1,v1218,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1394,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1395,v2,v3,v4,v5] (.node [v0,v1,v657,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1396,v2,v3,v4,v5] (.node [v0,v1,v655,v2,v3,v4,v5] (.node [v0,v1,v182,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v554,v258,v3,v4,v5] (.node [v0,v1,v1397,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v554,v3,v555,v4,v5] (.node [v0,v1,v554,v2,v3,v193,v5] (.node [v0,v1,v554,v2,v3,v4,v15] (.node [v0,v1,v554,v2,v3,v4,v190] .nil .nil) .nil) (.node [v0,v1,v554,v2,v555,v4,v5] (.node [v0,v1,v554,v2,v3,v8,v5] .nil .nil) .nil)) (.node [v0,v1,v484,v2,v3,v4,v5] (.node [v0,v1,v1398,v2,v3,v4,v5] (.node [v0,v1,v554,v555,v4,v5] .nil .nil) .nil) (.node [v0,v1,v501,v2,v3,v4,v5] (.node [v0,v1,v592,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrrl : everyKey (rowOK 5 tree_5) tree_6rlrrrl = true := by decide +kernel
def tree_6rlrrrr : BinaryTree (List W) := (.node [v0,v1,v293,v3,v436,v5] (.node [v0,v1,v1399,v2,v3,v4,v5] (.node [v0,v1,v214,v2,v3,v4,v5] (.node [v0,v1,v1400,v2,v3,v4,v5] (.node [v0,v1,v1401,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1402,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v214,v3,v4,v5] (.node [v0,v1,v214,v3,v273,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v293,v2,v3,v436,v5] (.node [v0,v1,v293,v2,v3,v4,v15] (.node [v0,v1,v293,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v293,v3,v4,v436,v5] (.node [v0,v1,v293,v2,v3,v8,v5] .nil .nil) .nil))) (.node [v0,v1,v1403,v2,v3,v4,v5] (.node [v0,v1,v1404,v2,v3,v4,v5] (.node [v0,v1,v1405,v2,v3,v4,v5] (.node [v0,v1,v1406,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1407,v2,v3,v4,v5] (.node [v0,v1,v1408,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v211,v3,v4,v434,v5] (.node [v0,v1,v211,v2,v3,v4,v5] (.node [v0,v1,v1409,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1410,v2,v3,v4,v5] (.node [v0,v1,v211,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrrr : everyKey (rowOK 5 tree_5) tree_6rlrrrr = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := .node [v0,v1,v553,v2,v3,v4,v5] tree_6rlrrrl tree_6rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by
  change (_ && everyKey _ tree_6rlrrrl && everyKey _ tree_6rlrrrr) = true
  rw [ok_tree_6rlrrrl, ok_tree_6rlrrrr]
  decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v1411,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v797,v1,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v249,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrllll : BinaryTree (List W) := (.node [v0,v1,v1412,v2,v3,v4,v5] (.node [v0,v1,v258,v2,v3,v8,v5] (.node [v0,v1,v258,v2,v3,v4,v247] (.node [v0,v1,v258,v2,v3,v243,v4] (.node [v0,v1,v33,v2,v3,v8,v5] .nil .nil) (.node [v0,v1,v258,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v258,v2,v3,v4,v15] (.node [v0,v1,v258,v2,v3,v4,v557] .nil .nil) .nil)) (.node [v0,v1,v258,v3,v4,v557] (.node [v0,v1,v258,v3,v4,v5,v199] (.node [v0,v1,v258,v3,v4,v5,v557] .nil .nil) .nil) (.node [v0,v1,v1413,v2,v3,v4,v5] (.node [v0,v1,v1414,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v204,v3,v4,v5,v247] (.node [v0,v1,v299,v3,v4,v5] (.node [v0,v1,v1415,v2,v3,v4,v5] (.node [v0,v1,v1416,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v299,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v204,v3,v4,v5] (.node [v0,v1,v204,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v38,v3,v4,v5] (.node [v0,v1,v38,v2,v3,v4,v15] (.node [v0,v1,v38,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v38,v3,v4,v15] (.node [v0,v1,v38,v3,v4,v5,v15] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllll : everyKey (rowOK 5 tree_5) tree_6rrllll = true := by decide +kernel
def tree_6rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v1417,v3,v4,v5] (.node [v0,v1,v2,v1418,v3,v4,v5] (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v309,v3,v4,v5] (.node [v0,v1,v309,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v309,v3,v4,v5,v171] .nil .nil)) (.node [v0,v1,v2,v1419,v3,v4,v5] (.node [v0,v1,v2,v1420,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1421,v3,v4,v5] (.node [v0,v1,v2,v819,v3,v4,v5] (.node [v0,v1,v2,v1422,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v356,v3,v4,v5] (.node [v0,v1,v2,v414,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v188,v3,v4,v5] (.node [v0,v1,v2,v1423,v3,v4,v5] (.node [v0,v1,v2,v1424,v3,v4,v5] (.node [v0,v1,v2,v1425,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v823,v3,v4,v5] (.node [v0,v1,v2,v470,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v212,v3,v4,v5] (.node [v0,v1,v2,v212,v3,v4] (.node [v0,v1,v2,v188,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v535,v3,v4,v5] (.node [v0,v1,v2,v531,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlllr : everyKey (rowOK 5 tree_5) tree_6rrlllr = true := by decide +kernel
def tree_6rrlll : BinaryTree (List W) := .node [v0,v1,v1426,v2,v3,v4,v5] tree_6rrllll tree_6rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by
  change (_ && everyKey _ tree_6rrllll && everyKey _ tree_6rrlllr) = true
  rw [ok_tree_6rrllll, ok_tree_6rrlllr]
  decide +kernel
def tree_6rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v824,v3,v4,v5] (.node [v0,v1,v2,v1427,v3,v4,v5] (.node [v0,v1,v2,v822,v3,v4,v5] (.node [v0,v1,v2,v360,v3,v4,v5] (.node [v0,v1,v2,v957,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v225,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v216,v3,v4,v5] (.node [v0,v1,v2,v295,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v207,v3,v4,v5] (.node [v0,v1,v2,v213,v3,v4,v5] (.node [v0,v1,v2,v213,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1428,v3,v4,v5] (.node [v0,v1,v2,v366,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v1429,v3,v4,v5] (.node [v0,v1,v2,v829,v3,v4,v5] (.node [v0,v1,v2,v825,v3,v4,v5] (.node [v0,v1,v2,v1430,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v857,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v828,v3,v4,v5] (.node [v0,v1,v2,v1431,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v257,v3,v4,v5] (.node [v0,v1,v2,v830,v3,v4,v5] (.node [v0,v1,v2,v827,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v257,v3,v8,v5] (.node [v0,v1,v2,v257,v3,v4,v15] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllrl : everyKey (rowOK 5 tree_5) tree_6rrllrl = true := by decide +kernel
def tree_6rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v985,v3,v4,v5] (.node [v0,v1,v2,v595,v3,v4,v5] (.node [v0,v1,v2,v594,v3,v8,v5] (.node [v0,v1,v2,v594,v3,v4,v158] (.node [v0,v1,v2,v594,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v594,v3,v4,v15] .nil .nil)) (.node [v0,v1,v2,v594,v8,v5] (.node [v0,v1,v2,v594,v4,v8,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v979,v3,v4,v5] (.node [v0,v1,v2,v980,v3,v4,v5] (.node [v0,v1,v2,v447,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v978,v3,v4,v5] (.node [v0,v1,v2,v982,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v277,v4,v5,v15] (.node [v0,v1,v2,v277,v3,v4,v15] (.node [v0,v1,v2,v277,v3,v4,v5] (.node [v0,v1,v2,v983,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v277,v3,v8,v5] (.node [v0,v1,v2,v277,v3,v53,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v988,v3,v4,v5] (.node [v0,v1,v2,v560,v3,v4,v5] (.node [v0,v1,v2,v277,v4,v15] .nil .nil) .nil) (.node [v0,v1,v2,v991,v3,v4,v5] (.node [v0,v1,v2,v987,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllrr : everyKey (rowOK 5 tree_5) tree_6rrllrr = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := .node [v0,v1,v2,v1432,v3,v4,v5] tree_6rrllrl tree_6rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by
  change (_ && everyKey _ tree_6rrllrl && everyKey _ tree_6rrllrr) = true
  rw [ok_tree_6rrllrl, ok_tree_6rrllrr]
  decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v527,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1161,v4,v5] (.node [v0,v1,v2,v163,v3,v4,v5] (.node [v0,v1,v2,v194,v3,v4,v5] (.node [v0,v1,v2,v992,v3,v4,v5] (.node [v0,v1,v2,v989,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v977,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v194,v4,v5,v199] (.node [v0,v1,v2,v194,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v163,v4,v5,v171] (.node [v0,v1,v2,v163,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v3,v8,v5] (.node [v0,v1,v2,v3,v3,v4,v15] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1174,v4,v5] (.node [v0,v1,v2,v3,v393,v4,v5] (.node [v0,v1,v2,v3,v271,v4,v5] (.node [v0,v1,v2,v3,v1158,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v321,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1163,v4,v5] (.node [v0,v1,v2,v3,v1162,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v267,v4,v5] (.node [v0,v1,v2,v3,v269,v4,v5] (.node [v0,v1,v2,v3,v322,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1433,v4,v5] (.node [v0,v1,v2,v3,v1434,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrll : everyKey (rowOK 5 tree_5) tree_6rrlrll = true := by decide +kernel
def tree_6rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1435,v4,v5] (.node [v0,v1,v2,v3,v832,v4,v5] (.node [v0,v1,v2,v3,v1436,v4,v5] (.node [v0,v1,v2,v3,v561,v4,v5] (.node [v0,v1,v2,v3,v1437,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1438,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1439,v4,v5] (.node [v0,v1,v2,v3,v826,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1440,v4,v5] (.node [v0,v1,v2,v3,v137,v4,v5] (.node [v0,v1,v2,v3,v599,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v564,v4,v5] (.node [v0,v1,v2,v3,v1441,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v545,v4,v15] (.node [v0,v1,v2,v3,v743,v4,v5] (.node [v0,v1,v2,v3,v598,v4,v5] (.node [v0,v1,v2,v3,v1442,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v545,v4,v5] (.node [v0,v1,v2,v3,v742,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1443,v4,v5] (.node [v0,v1,v2,v3,v1444,v4,v5] (.node [v0,v1,v2,v3,v545,v8,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v563,v4,v5] (.node [v0,v1,v2,v3,v597,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrlr : everyKey (rowOK 5 tree_5) tree_6rrlrlr = true := by decide +kernel
def tree_6rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v596,v4,v5] tree_6rrlrll tree_6rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by
  change (_ && everyKey _ tree_6rrlrll && everyKey _ tree_6rrlrlr) = true
  rw [ok_tree_6rrlrll, ok_tree_6rrlrlr]
  decide +kernel
def tree_6rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1445,v4,v5] (.node [v0,v1,v2,v3,v834,v4,v5] (.node [v0,v1,v2,v3,v833,v4,v5] (.node [v0,v1,v2,v3,v522,v4,v5] (.node [v0,v1,v2,v3,v1446,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v831,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1447,v4,v5] (.node [v0,v1,v2,v3,v139,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v273,v4,v5] (.node [v0,v1,v2,v3,v374,v4,v5] (.node [v0,v1,v2,v3,v600,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v273,v8,v5] (.node [v0,v1,v2,v3,v273,v4,v15] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v371,v4,v5] (.node [v0,v1,v2,v3,v1448,v4,v5] (.node [v0,v1,v2,v3,v565,v4,v5] (.node [v0,v1,v2,v3,v1449,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v625,v4,v5] (.node [v0,v1,v2,v3,v1450,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v555,v8,v5] (.node [v0,v1,v2,v3,v555,v4,v15] (.node [v0,v1,v2,v3,v555,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v243,v4,v5] (.node [v0,v1,v2,v3,v838,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrrl : everyKey (rowOK 5 tree_5) tree_6rrlrrl = true := by decide +kernel
def tree_6rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v43,v4,v5] (.node [v0,v1,v2,v3,v1451,v4,v5] (.node [v0,v1,v2,v3,v243,v160] (.node [v0,v1,v2,v3,v243,v8,v5] (.node [v0,v1,v2,v3,v243,v4,v160] .nil .nil) (.node [v0,v1,v2,v3,v243,v5,v160] .nil .nil)) (.node [v0,v1,v2,v3,v166,v5] (.node [v0,v1,v2,v3,v166,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v241,v5] (.node [v0,v1,v2,v3,v241,v4,v5] (.node [v0,v1,v2,v3,v837,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1452,v4,v5] (.node [v0,v1,v2,v3,v241,v5,v479] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v195,v4,v5] (.node [v0,v1,v2,v3,v1453,v4,v5] (.node [v0,v1,v2,v3,v43,v5,v247] (.node [v0,v1,v2,v3,v43,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v245,v4,v15] (.node [v0,v1,v2,v3,v245,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v165,v4,v5] (.node [v0,v1,v2,v3,v195,v5,v199] (.node [v0,v1,v2,v3,v195,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v165,v5,v171] (.node [v0,v1,v2,v3,v165,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrrr : everyKey (rowOK 5 tree_5) tree_6rrlrrr = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v243,v4,v15] tree_6rrlrrl tree_6rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by
  change (_ && everyKey _ tree_6rrlrrl && everyKey _ tree_6rrlrrr) = true
  rw [ok_tree_6rrlrrl, ok_tree_6rrlrrr]
  decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1454,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v990,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1455,v5] (.node [v0,v1,v2,v3,v4,v1456,v5] (.node [v0,v1,v2,v3,v4,v155,v5] (.node [v0,v1,v2,v3,v4,v422,v5] (.node [v0,v1,v2,v3,v4,v423,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v421,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v156,v5] (.node [v0,v1,v2,v3,v4,v156] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v319,v5] (.node [v0,v1,v2,v3,v4,v1457,v5] (.node [v0,v1,v2,v3,v4,v1458,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1459,v5] (.node [v0,v1,v2,v3,v4,v630,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1460,v5] (.node [v0,v1,v2,v3,v4,v720,v5] (.node [v0,v1,v2,v3,v4,v189,v5] (.node [v0,v1,v2,v3,v4,v1461,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1462,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1463,v5] (.node [v0,v1,v2,v3,v4,v1464,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v381,v5] (.node [v0,v1,v2,v3,v4,v1465,v5] (.node [v0,v1,v2,v3,v4,v221,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v233,v230] (.node [v0,v1,v2,v3,v4,v233] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlll : everyKey (rowOK 5 tree_5) tree_6rrrlll = true := by decide +kernel
def tree_6rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v224,v5] (.node [v0,v1,v2,v3,v4,v1466,v5] (.node [v0,v1,v2,v3,v4,v745,v5] (.node [v0,v1,v2,v3,v4,v324,v5] (.node [v0,v1,v2,v3,v4,v751,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v752,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v230,v15] (.node [v0,v1,v2,v3,v4,v230,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1467,v5] (.node [v0,v1,v2,v3,v4,v382,v5] (.node [v0,v1,v2,v3,v4,v1468,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v783,v5] (.node [v0,v1,v2,v3,v4,v1469,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v893,v5] (.node [v0,v1,v2,v3,v4,v252,v5] (.node [v0,v1,v2,v3,v4,v252,v434] (.node [v0,v1,v2,v3,v4,v252] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v325,v5] (.node [v0,v1,v2,v3,v4,v836,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v193,v5] (.node [v0,v1,v2,v3,v4,v434,v15] (.node [v0,v1,v2,v3,v4,v434,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v184,v436] (.node [v0,v1,v2,v3,v4,v184] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrllr : everyKey (rowOK 5 tree_5) tree_6rrrllr = true := by decide +kernel
def tree_6rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v233,v5] tree_6rrrlll tree_6rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by
  change (_ && everyKey _ tree_6rrrlll && everyKey _ tree_6rrrllr) = true
  rw [ok_tree_6rrrlll, ok_tree_6rrrllr]
  decide +kernel
def tree_6rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v386,v5] (.node [v0,v1,v2,v3,v4,v244,v5] (.node [v0,v1,v2,v3,v4,v436,v5] (.node [v0,v1,v2,v3,v4,v328,v5] (.node [v0,v1,v2,v3,v4,v934,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v368,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1470,v5] (.node [v0,v1,v2,v3,v4,v436,v15] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v8,v5] (.node [v0,v1,v2,v3,v4,v53,v5] (.node [v0,v1,v2,v3,v4,v45,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v386] (.node [v0,v1,v2,v3,v4,v8,v15] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v5] (.node [v0,v1,v2,v3,v4,v164,v5] (.node [v0,v1,v2,v3,v4,v164] (.node [v0,v1,v2,v3,v4,v386,v199] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v164,v171] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1471] (.node [v0,v1,v2,v3,v4,v5,v474] (.node [v0,v1,v2,v3,v4,v5,v473] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1472] (.node [v0,v1,v2,v3,v4,v5,v153] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlrl : everyKey (rowOK 5 tree_5) tree_6rrrlrl = true := by decide +kernel
def tree_6rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v380] (.node [v0,v1,v2,v3,v4,v5,v1473] (.node [v0,v1,v2,v3,v4,v5,v839] (.node [v0,v1,v2,v3,v4,v5,v330] (.node [v0,v1,v2,v3,v4,v5,v840] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v138] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1474] (.node [v0,v1,v2,v3,v4,v5,v191] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v841] (.node [v0,v1,v2,v3,v4,v5,v1475] (.node [v0,v1,v2,v3,v4,v5,v1476] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v835] (.node [v0,v1,v2,v3,v4,v5,v223] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v281] (.node [v0,v1,v2,v3,v4,v5,v760] (.node [v0,v1,v2,v3,v4,v5,v761] (.node [v0,v1,v2,v3,v4,v5,v329] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1477] (.node [v0,v1,v2,v3,v4,v5,v479] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v408] (.node [v0,v1,v2,v3,v4,v5,v1478] (.node [v0,v1,v2,v3,v4,v5,v935] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v73] (.node [v0,v1,v2,v3,v4,v5,v222] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlrr : everyKey (rowOK 5 tree_5) tree_6rrrlrr = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1479] tree_6rrrlrl tree_6rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by
  change (_ && everyKey _ tree_6rrrlrl && everyKey _ tree_6rrrlrr) = true
  rw [ok_tree_6rrrlrl, ok_tree_6rrrlrr]
  decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v184,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1480] (.node [v0,v1,v2,v3,v4,v5,v158] (.node [v0,v1,v2,v3,v4,v5,v937] (.node [v0,v1,v2,v3,v4,v5,v190] (.node [v0,v1,v2,v3,v4,v5,v247] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1481] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v843] (.node [v0,v1,v2,v3,v4,v5,v557] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v160] (.node [v0,v1,v2,v3,v4,v5,v306] (.node [v0,v1,v2,v3,v4,v5,v15] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1482] (.node [v0,v1,v2,v3,v4,v5,v1483] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v1484] (.node [v0,v1,v2,v3,v4,v5,v1485] (.node [v0,v1,v2,v3,v4,v5,v199] (.node [v0,v1,v2,v3,v4,v5,v452] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v171] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v234] (.node [v0,v1,v2,v3,v4,v5,v242] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v296] (.node [v0,v1,v2,v3,v4,v5,v42] (.node [v0,v1,v2,v3,v4,v5,v1486] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1487] (.node [v0,v1,v2,v3,v4,v5,v302] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrll : everyKey (rowOK 5 tree_5) tree_6rrrrll = true := by decide +kernel
def tree_6rrrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v190] (.node [v0,v1,v2,v3,v4,v223] (.node [v0,v1,v2,v3,v4,v153] (.node [v0,v1,v2,v3,v4,v5,v1488] (.node [v0,v1,v2,v3,v4,v5,v333] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1489] .nil .nil)) (.node [v0,v1,v2,v3,v4,v191] (.node [v0,v1,v2,v3,v4,v138] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v281] (.node [v0,v1,v2,v3,v4,v479,v15] (.node [v0,v1,v2,v3,v4,v380] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v247,v15] (.node [v0,v1,v2,v3,v4,v222] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v15,v160] (.node [v0,v1,v2,v3,v4,v15] (.node [v0,v1,v2,v3,v4,v158] (.node [v0,v1,v2,v3,v4,v557,v15] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v15,v306] (.node [v0,v1,v2,v3,v4,v15,v15] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v15,v242] (.node [v0,v1,v2,v3,v4,v15,v171] (.node [v0,v1,v2,v3,v4,v15,v199] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v15,v333] (.node [v0,v1,v2,v3,v4,v15,v42] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrlr : everyKey (rowOK 5 tree_5) tree_6rrrrlr = true := by decide +kernel
def tree_6rrrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1490] tree_6rrrrll tree_6rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by
  change (_ && everyKey _ tree_6rrrrll && everyKey _ tree_6rrrrlr) = true
  rw [ok_tree_6rrrrll, ok_tree_6rrrrlr]
  decide +kernel
def tree_6rrrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v8,v5] (.node [v0,v1,v2,v3,v434,v8,v5] (.node [v0,v1,v2,v3,v230,v8,v5] (.node [v0,v1,v2,v3,v221,v5] (.node [v0,v1,v2,v3,v189,v5] .nil .nil) (.node [v0,v1,v2,v3,v381,v5] .nil .nil)) (.node [v0,v1,v2,v3,v224,v5] (.node [v0,v1,v2,v3,v382,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v244,v8,v5] (.node [v0,v1,v2,v3,v436,v8,v5] (.node [v0,v1,v2,v3,v193,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v8,v8,v5] (.node [v0,v1,v2,v3,v53,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v8,v5,v199] (.node [v0,v1,v2,v3,v8,v5,v557] (.node [v0,v1,v2,v3,v8,v5,v247] (.node [v0,v1,v2,v3,v8,v5,v479] .nil .nil) .nil) (.node [v0,v1,v2,v3,v8,v5,v160] (.node [v0,v1,v2,v3,v8,v5,v15] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v8,v5,v296] (.node [v0,v1,v2,v3,v8,v5,v234] (.node [v0,v1,v2,v3,v8,v5,v171] .nil .nil) .nil) (.node [v0,v1,v2,v3,v8,v5,v333] (.node [v0,v1,v2,v3,v8,v5,v302] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrrl = true := by decide +kernel
def tree_6rrrrrr : BinaryTree (List W) := (.node [v0,v1,v3,v555,v4,v5,v199] (.node [v0,v1,v356,v3,v4,v5] (.node [v0,v1,v2,v4,v8,v15] (.node [v0,v1,v2,v4,v45,v5] (.node [v0,v1,v2,v243,v4,v45,v5] .nil .nil) (.node [v0,v1,v2,v4,v8,v5,v15] .nil .nil)) (.node [v0,v1,v2,v8,v15] (.node [v0,v1,v2,v8,v5,v15] .nil .nil) .nil)) (.node [v0,v1,v207,v3,v4,v5] (.node [v0,v1,v216,v3,v4,v5] (.node [v0,v1,v225,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v3,v371,v4,v5] (.node [v0,v1,v366,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v2,v3,v273,v4,v5,v171] (.node [v0,v192,v2,v3,v4,v5] (.node [v0,v1,v3,v4,v436,v5,v199] (.node [v0,v1,v3,v4,v368,v5] .nil .nil) .nil) (.node [v0,v2,v3,v374,v4,v5] (.node [v0,v182,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v89,v1,v2,v3,v4,v5,v479] (.node [v449,v1,v2,v3,v4,v230,v5] (.node [v495,v1,v2,v3,v545,v4,v5] .nil .nil) .nil) (.node [v197,v1,v2,v3,v4,v5,v171] (.node [v175,v1,v2,v3,v4,v5,v199] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrrr = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v8,v15] tree_6rrrrrl tree_6rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by
  change (_ && everyKey _ tree_6rrrrrl && everyKey _ tree_6rrrrrr) = true
  rw [ok_tree_6rrrrrl, ok_tree_6rrrrrr]
  decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v155,v5] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v842] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v4,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v33,v2,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v196,v0,v34,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v141,v0,v1,v2,v3,v4,v5] (.node [v122,v0,v1,v2,v3,v4,v5] (.node [v406,v0,v1,v2,v3,v4,v5] (.node [v94,v0,v1,v2,v3,v4,v5] (.node [v92,v0,v1,v2,v3,v4,v5] (.node [v88,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v418,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v454,v0,v1,v2,v3,v4,v5] (.node [v448,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v462,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v524,v0,v1,v2,v3,v4,v5] (.node [v494,v0,v1,v2,v3,v4,v5] (.node [v392,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v130,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v127,v0,v1,v2,v3,v5] (.node [v127,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v141,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v13,v0,v1,v2,v3,v4,v5] (.node [v463,v0,v1,v2,v3,v4,v5] (.node [v16,v0,v1,v2,v3,v4,v5] (.node [v129,v0,v1,v3,v4,v5] (.node [v129,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v525,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v174,v0,v1,v2,v3,v4,v5] (.node [v409,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v159,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v196,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v2,v3,v4,v5] (.node [v509,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v405,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v228,v0,v1,v2,v3,v4,v5] (.node [v520,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v236,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v273,v4,v5] (.node [v0,v253,v1,v2,v3,v4,v5] (.node [v0,v34,v1,v2,v3,v4,v5] (.node [v0,v175,v1,v2,v3,v4,v5] (.node [v0,v89,v1,v2,v3,v4,v5] (.node [v0,v449,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v197,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v550,v1,v2,v3,v4,v5] (.node [v0,v34,v1,v3,v4,v5] .nil .nil) (.node [v0,v246,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v257,v3,v4,v5] (.node [v0,v1,v293,v2,v3,v4,v5] (.node [v0,v1,v554,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v258,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v277,v3,v4,v5] (.node [v0,v1,v2,v594,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v545,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v247] (.node [v0,v1,v2,v3,v4,v434,v5] (.node [v0,v1,v2,v3,v243,v4,v5] (.node [v0,v1,v2,v3,v555,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v230,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v8,v5] (.node [v0,v1,v2,v3,v4,v436,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v479] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v199] (.node [v0,v1,v2,v3,v4,v5,v15] (.node [v0,v1,v2,v3,v4,v5,v557] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v160] .nil .nil)) (.node [v0,v1,v2,v3,v4,v15] (.node [v0,v1,v2,v3,v4,v5,v171] .nil .nil) (.node [v0,v1,v2,v3,v8,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v495,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [12, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3941264000 * 2 ^ 32 + 3934841344) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123167

open PEqualNP.Outside.L_meta_123167 in
theorem PEqualNP.Outside.L_meta_123167 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264000 * 2 ^ 32 + 3934841344) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264000 * 2 ^ 32 + 3934841344) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3941264000 * 2 ^ 32 + 3934841344) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

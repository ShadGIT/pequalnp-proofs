import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123098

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

def v0 : W := 0x3c3f8ff8ffc7fc20ec2ac256156
def v1 : W := 0xd3c3f33f27f99e4e0b8cb88dc65
def v2 : W := 0xe3fc7c3fc63e1d8dd1707718b83
def v3 : W := 0xfc007fc7f83fe3d000d50da06a8
def v4 : W := 0xffff8007ffc003fbb6001ffb000
def v5 : W := 0xfffffff8000003f77fffe000000
def v6 : W := 0xc3c3f03f07f81c0e03003009801
def v7 : W := 0xfffc7fc7f83fe3d110d50da06a8
def v8 : W := 0xc3c0703f06381c0c01003008801
def v9 : W := 0xffffffc7ffffe3d110d50da06a8
def v10 : W := 0xffffffc7f9ffe3d312d50da16a8
def v11 : W := 0xd3c3f03f27f81c0c01003008801
def v12 : W := 0xe3fc00000000018110000000000
def v13 : W := 0x2c3c733f1e399dbd3d8cb06ec65
def v14 : W := 0x1c03fc383ffe1e7ee7707afbb83
def v15 : W := 0x3ffffc7c1ffe02336d505436a8
def v16 : W := 0x3ffffc007ffe02bb6d5125b6a8
def v17 : W := 0xe3fc7c3fc03e1d8551706500b83
def v18 : W := 0x3fc00000000000110000000000
def v19 : W := 0x1c03fc3839fe1e76677068e3b83
def v20 : W := 0x1003830021c182420a8c8885464
def v21 : W := 0x1ffc03f83e01fe5dd1a57ab8d2b
def v22 : W := 0xffff8007c1c003f336000543000
def v23 : W := 0xffff800039c003f3360008e3000
def v24 : W := 0xffff800001c003f336000043000
def v25 : W := 0xffff8007f9c003f336000de3000
def v26 : W := 0xf3ff800027c0018110000000000
def v27 : W := 0x303f8f00e1c783c3dafccf957e6
def v28 : W := 0xffff800021c003f336000881000
def v29 : W := 0x2fc38cf8dfc67d9e0b59b52dacd
def v30 : W := 0xf3ff800021c003c312000881000
def v31 : W := 0xd3c3800727c0024a02001889000
def v32 : W := 0xffffffc7ffffe3db92d51fb96a8
def v33 : W := 0xfffffffff83fe3f77fffeda06a8
def v34 : W := 0xf3ff8007e7c003cb92001f99000
def v35 : W := 0xffffffc7f83fe3d312d50da06a8
def v36 : W := 0xd3c3800021c0024202000881000
def v37 : W := 0xe3fc703f06381d8d11003008801
def v38 : W := 0xfffc7ffffe3ffd8dd1707718b83
def v39 : W := 0xffffffc7f9ffe3f336d50de36a8
def v40 : W := 0xd3c3f03f27f81e4e03003889801
def v41 : W := 0xe3fc7c07c03e018110500500280
def v42 : W := 0xe3fc0007c600018990001718000
def v43 : W := 0xe3fc0007c000018110000500000
def v44 : W := 0xe003fc3fc7fe1daee770775bb83
def v45 : W := 0xeffc7cffde3e7d9dd1717738b8b
def v46 : W := 0xe3fffc3fc7fe1daff770775bb83
def v47 : W := 0xfffffc3ffffe1dadf570775ab83
def v48 : W := 0xdfc3f3c739f9e1ad3d5ab54ead5
def v49 : W := 0xffff800039c003f336000042000
def v50 : W := 0xc03ff03f07f81ff0ecffcff67fe
def v51 : W := 0xffc3fffffffffe4e0b8cb88dc65
def v52 : W := 0xdfc3f3ff3ff9fe5e0b8db8adc6d
def v53 : W := 0xc3c00ff8c607ffd3da2acab5156
def v54 : W := 0xeffc7cc7d83e626ee7a67adbd33
def v55 : W := 0xffff800027c003f336000520000
def v56 : W := 0xffff800027c003f336000000000
def v57 : W := 0x7d83e600880001adbd33
def v58 : W := 0x7c63e1c0880001718b83
def v59 : W := 0x2c3c7338d8399db5bd8ca776c65
def v60 : W := 0x7c600000880001718000
def v61 : W := 0x7ffe0088000125b6a8
def v62 : W := 0x7c000088000125b000
def v63 : W := 0x6001c0880001218903
def v64 : W := 0x3e01fc0880001ab8d2b
def v65 : W := 0x7c6381c0880001718801
def v66 : W := 0xe3fc703fc6381d8d91003718801
def v67 : W := 0xc3c00fff0007ffdb5a2addad156
def v68 : W := 0x7ffc0000880001ffb000
def v69 : W := 0x7e7ff9c0880001f9dfe7
def v70 : W := 0x7e7c0000880001f99000
def v71 : W := 0x7fe3ffc0880001fb8fab
def v72 : W := 0x7fff99c0880001fffc65
def v73 : W := 0x7ffc7fc0880001fff156
def v74 : W := 0x7c3fc63e1c0cc1707718b83
def v75 : W := 0xe3fc7fffc63ffd8dd97af71cbd7
def v76 : W := 0x733800399c04098ca004c65
def v77 : W := 0x3fc63e1c0cc1207718b83
def v78 : W := 0x1c0383c039c1e272268508e3428
def v79 : W := 0x7fffffc088000175ebd7
def v80 : W := 0x7ffffe00880001ffb6a8
def v81 : W := 0x7fffe1c0880001ffbb83
def v82 : W := 0x3807c0000cc92af25b000
def v83 : W := 0x7fffffc0880001adfd77
def v84 : W := 0xff80007fc00482ac004156
def v85 : W := 0x3fffffe00cc92afffb6a8
def v86 : W := 0x3fffc0000cc92afffb000
def v87 : W := 0xff8c607fc00c82ac214156
def v88 : W := 0xc3c00000000003d3120008a1000
def v89 : W := 0x1c038007ffc0027aa6001ffb000
def v90 : W := 0x7c38063e1c0cc1707218b83
def v91 : W := 0x1c03800039c00272260008e3000
def v92 : W := 0x7c38003e1c0441706000b83
def v93 : W := 0x1c0380003fc0027aa6001afb000
def v94 : W := 0x733f06399c0c098cb00cc65
def v95 : W := 0x2c3c0000180001b134000062000
def v96 : W := 0x1c03fc3ffffe1e7ee7707ffbb83
def v97 : W := 0xe3fc7f3fc63f9d8dd9fcf71cfe7
def v98 : W := 0x7ff800399c0449ffe004c65
def v99 : W := 0x2c3c0cc727f99db97473588dc65
def v100 : W := 0x7fc0003fe00000d500006a8
def v101 : W := 0x3ff800007c0002bb600125b000
def v102 : W := 0x7f38003f9c0449fce004fe7
def v103 : W := 0x7c3ffffe1c0cc1707ffbb83
def v104 : W := 0x7f3fc63f9c0cc9fcf71cfe7
def v105 : W := 0x7fc7ffffe00880d51ffb6a8
def v106 : W := 0x7fc7c03fe00000d505006a8
def v107 : W := 0x3ff800001c0002336000043000
def v108 : W := 0x7fc007ffe00880d5125b6a8
def v109 : W := 0x7ff80007fc0449ffe004156
def v110 : W := 0xc3c07000ffc7ffd793d52256156
def v111 : W := 0x7fffc63f9c0cc9fff71cfe7
def v112 : W := 0x7ff807c0000cc9fff25b000
def v113 : W := 0x7ff8003ffc0449aee004d77
def v114 : W := 0x7ff8003ffc04497ae004bd7
def v115 : W := 0x7ff807ffe00cc9fff25b6a8
def v116 : W := 0x7fffc63ffc0cc9aef71cff7
def v117 : W := 0x7fffc63ffc0cc9aef21cd77
def v118 : W := 0x7fffc63ffc0cc97af71cbd7
def v119 : W := 0x7fffc63ffc0cc9fff71cbd7
def v120 : W := 0x3ff80000000002336000000000
def v121 : W := 0x3c3800007c0000a02001009000
def v122 : W := 0xc3fc703f06381c0d91003218801
def v123 : W := 0x3800007c0002aa600125b000
def v124 : W := 0x3800001c0002226000043000
def v125 : W := 0xe0007c3fc63e1d8cc1707718b83
def v126 : W := 0x7fffffffe00cc9fffffb6a8
def v127 : W := 0x7ffffffe1c0cc9fffffbb83
def v128 : W := 0xe0007c3fc03e1d8441706500b83
def v129 : W := 0xffffffc7f83fe3f336d50da06a8
def v130 : W := 0x3f803807c01c20ec2ac256156
def v131 : W := 0x3f800007c00020a4000252000
def v132 : W := 0xffffffc7ffffe3fbb6d51ffb6a8
def v133 : W := 0xc0007007003803d000d50da06a8
def v134 : W := 0x3fc003806001c0dd1207218903
def v135 : W := 0x1c0003c03801e250008508a0428
def v136 : W := 0x3fc00000600000990001218000
def v137 : W := 0x3c3803807c01c0e0b08b00d845
def v138 : W := 0x2c000cc0d806619000510520288
def v139 : W := 0x3fc00380000000551206000000
def v140 : W := 0x1ffc03f83801e25551a568a0428
def v141 : W := 0x1c0003c03e01fe5880851ab8d2b
def v142 : W := 0x1c0383c7c63e1e7aae8f9718b83
def v143 : W := 0x3ff800001c0002336000001000
def v144 : W := 0xe3fc7c3fc7fe1d8dd170775bb83
def v145 : W := 0x3ff800001c0002336000042000
def v146 : W := 0x3ff803ff83fe0277f2aeda06a8
def v147 : W := 0x3ff800007c0002336000000000
def v148 : W := 0x3ff800007c0000b92001219000
def v149 : W := 0x3ffffc0003fe02336d500006a8
def v150 : W := 0xe3fc7c380000018551706000000
def v151 : W := 0xfc007fc7ffffe3d880d51ffb6a8
def v152 : W := 0xe3fc7c3f00381d8551706000801
def v153 : W := 0x3ff8038000000277f2ae000000
def v154 : W := 0xfc03ffc7ffffe3faa6d51ffb6a8
def v155 : W := 0xffffffc0003fe3f336d500006a8
def v156 : W := 0x3ff8007ffc0002bb6001ffb000
def v157 : W := 0x3ff8007c7fe1c2bb600175bb83
def v158 : W := 0x3ff800039c00023360008e3000
def v159 : W := 0x3ff800007c01c2bb600125b903
def v160 : W := 0xfc007fc7fe3fffd880d51fb8fab
def v161 : W := 0x3ff803807c01c2dfd2af25e957
def v162 : W := 0x3ff803807c0002fff2af25b000
def v163 : W := 0xffff800007c003fbb600125b000
def v164 : W := 0x3ff803807c01c2eef2af25f957
def v165 : W := 0x3ff803807c01c2ff720725b903
def v166 : W := 0xffffffc7ffc003fbb6d51ffb000
def v167 : W := 0xffff8007ffffe3fbb6001ffb6a8
def v168 : W := 0xfc007fc7fe3fe3d880d51fb86a8
def v169 : W := 0x7fffffc0000cc9fffffb000
def v170 : W := 0x1003833827c19c0008088004044
def v171 : W := 0xfffffffff83fe2666faee880420
def v172 : W := 0x203c0c00c0060181d0704710382
def v173 : W := 0xffff8000000003f336000000000
def v174 : W := 0x3fffff8000000277fffe000000
def v175 : W := 0xffffffc0000003f336d50000000
def v176 : W := 0xffff8038000003f77f2ae000000
def v177 : W := 0xfffffffff80003f77fffeda0000
def v178 : W := 0xfffffff8003fe3f77fffe0006a8
def v179 : W := 0x3ffffc7f83fe02336d50da06a8
def v180 : W := 0xe3fc7c3fc63e1c0cc1207218903
def v181 : W := 0xfc007fc7f83fe24000840880420
def v182 : W := 0xfffc7ffff83fe3d551f56da06a8
def v183 : W := 0xfffffffffffffe6eefaefadfd77
def v184 : W := 0xfffffff8000002666faee000000
def v185 : W := 0xffff8007ffc0026aa6001adb000
def v186 : W := 0x13ff800027c0002336000000000
def v187 : W := 0x13ff800021c0026336000881000
def v188 : W := 0xffffffc7ffffe26aa6841adb420
def v189 : W := 0x1c007fc7f83fe25000d50da06a8
def v190 : W := 0xffff830021c183f33e8c8885464
def v191 : W := 0x1c0383c021c182722e8f8885464
def v192 : W := 0x1c03830039c182722e8c88e7464
def v193 : W := 0x1c0383c039c1e0202c0a8046054
def v194 : W := 0xc3c070070038018d11503508a81
def v195 : W := 0x1c0383c039c1e2622e8e88c7474
def v196 : W := 0xffff800039c003f3360008c3000
def v197 : W := 0xe3fc03c000000181188f8000000
def v198 : W := 0x1c0383c03e01fe7aae8f9ab8d2b
def v199 : W := 0xffff8007fffe1ffbb6001ffbb83
def v200 : W := 0x2c3c0c00d80601b1f4704772382
def v201 : W := 0x1c0383f839c1fe7667a568e3d2b
def v202 : W := 0xfffffc38000003f777706000000
def v203 : W := 0xe3fc7ff80000018559ffe000000
def v204 : W := 0xffff83c0000003f33e8f8000000
def v205 : W := 0xfffffff839c003f77fffe8e3000
def v206 : W := 0xfffffff8003e1ff77fffe000b83
def v207 : W := 0xfffffff839fe1ff77fffe8e3b83
def v208 : W := 0xe3ff8007c7c001abb600175b000
def v209 : W := 0x1ffc03f80000025551a56000000
def v210 : W := 0x1c03fc3fffc0027ee7707ffb000
def v211 : W := 0x1c03fc3fc63e1e7ee7707718b83
def v212 : W := 0xc3c3f03f07f81c0e0b08b00d845
def v213 : W := 0x1fff83f8000002777fafe000000
def v214 : W := 0x1fff80003fc0027bb6001afb000
def v215 : W := 0xfffffff83801e3f77fffe8a0428
def v216 : W := 0xfffc7ff8000003d551f56000000
def v217 : W := 0xe3fffc38000001a77f7ae000000
def v218 : W := 0xffff83c7ffc1e3fbb6851ffb428
def v219 : W := 0xffffffffc03e03f77fffe500280
def v220 : W := 0xfffffc07fffe03fbb6501ffb280
def v221 : W := 0x203c0c38c6061c00c0204210102
def v222 : W := 0xffffffc7ffffe1a9b450175a280
def v223 : W := 0x1fff800039c0002336000042000
def v224 : W := 0x1ffc03fff83fe25551a56da06a8
def v225 : W := 0xe3fc7c38003e1d8551706000b83
def v226 : W := 0x1fff800039c00273360008e3000
def v227 : W := 0xfc007fc7f83fe18000500500280
def v228 : W := 0xffff8007ffc001a9b400175a000
def v229 : W := 0xd3c3f33f27f99c0c0908b00c845
def v230 : W := 0x1fff83c039c1e273368508e3428
def v231 : W := 0xfffffffffffffdadfd7af75ebd7
def v232 : W := 0x2c3c0cc0d80661a1f4724752392
def v233 : W := 0x2c007fc7d83fe19000d505206a8
def v234 : W := 0x2c3c0cc0d8066020e4224252112
def v235 : W := 0xc3c070070038024e03843889c21
def v236 : W := 0xe3fc7c3f06381d8d51707008801
def v237 : W := 0x2c3c0cc0dfc67db97473552dacd
def v238 : W := 0xffff800727c003fb36001889000
def v239 : W := 0x2c3c733f27f99dbd3d8cb88dc65
def v240 : W := 0xffff8cc0000003f376734000000
def v241 : W := 0x2c3c0cf8d8067db5bd59a776acd
def v242 : W := 0xfffffff800399ff77fffe004c65
def v243 : W := 0xfffff338000003f73f8ca000000
def v244 : W := 0xd3fff338000002677faee000000
def v245 : W := 0xc3fc703f06381c0dd1207218903
def v246 : W := 0x2fff8cf8000001b77f7be000000
def v247 : W := 0x2fff8000dfc001bbb600177b000
def v248 : W := 0xd3ff800727c0026bb6001adb000
def v249 : W := 0xfffffff8d80663f77fffe520288
def v250 : W := 0x3c007fc7f83fe00000d505006a8
def v251 : W := 0xf3ffff38000003c75bfce000000
def v252 : W := 0x2fff800019c001b336000063000
def v253 : W := 0xfffff307fff983fbb6841ffb420
def v254 : W := 0xffff8cc7ffc663fbb6511ffb288
def v255 : W := 0xeffc7cf8000001b575736000000
def v256 : W := 0xe3fc7c3f003e1d8551706000b83
def v257 : W := 0xfffffff821c183f77fffe885464
def v258 : W := 0x3c000fc0f807e00000000000000
def v259 : W := 0xfc3ffffffffffff0ecffcff67fe
def v260 : W := 0x303f8f0727f99fcb5afcd88dc65
def v261 : W := 0x3c000ff8f807fc00482ac004156
def v262 : W := 0x3c3f8ff8f807e0206c2ac000000
def v263 : W := 0xd3c3f33f27f99e460b8ca884464
def v264 : W := 0x3c3f8000ffc00020a4000252000
def v265 : W := 0xffff8ff80007fff37e2ac004156
def v266 : W := 0x3c3f800039c0002024000042000
def v267 : W := 0xffff8ff8ffc7fff3fe2acaf7156
def v268 : W := 0x3c3c0ff8fe07fc00c0204210102
def v269 : W := 0x3c038ff8ffc7fc0008088004044
def v270 : W := 0x3c3f8fc0ffc7e020a4000252000
def v271 : W := 0xe3fc7c3fc63e1d89d0705718382
def v272 : W := 0xd3c3f33f27f99e4a0a8c988d464
def v273 : W := 0x3c3f8fc0f9c7e3d3dafdcfb57ee
def v274 : W := 0x3c3f8ff80007fc206c2ac004156
def v275 : W := 0xffff8000ffc003f3b6000252000
def v276 : W := 0x3c3f8ff8ffc7fc20e4204252102
def v277 : W := 0x3c3f8ff8ffc7fc20ac088256044
def v278 : W := 0xd3c3f30727f9824a02841889420
def v279 : W := 0x3c3f8ff8ffc7fc206c2ac004044
def v280 : W := 0xd3c3f33f203982460b8ca880420
def v281 : W := 0x3c3f8ff8ffc7fc00c828c214146
def v282 : W := 0xe3fc7c07c63e018990501718280
def v283 : W := 0x3fff800039c00273360008e3000
def v284 : W := 0x3fff800039c0002336000043000
def v285 : W := 0x3fff800039c003f3360008e3000
def v286 : W := 0xffffffff203983f77fffe880420
def v287 : W := 0x3ffffc00000002336d50000000
def v288 : W := 0xf3ffff3fe7ff9fcfdbfcff9dfe7
def v289 : W := 0xf3ff8007e7c0024a82001a99000
def v290 : W := 0xf3ff800727c003cb12001889000
def v291 : W := 0xd3ff800727c0024b92001a99000
def v292 : W := 0xf3ff8000000003c312000000000
def v293 : W := 0xe3ff8007c7c0018b92001719000
def v294 : W := 0xf3ff8007e7c0018990001718000
def v295 : W := 0xf3ff8007e7c003db92001fb9000
def v296 : W := 0xf3ffff3821c183c75bfce885464
def v297 : W := 0xf3ffff07e7ff83cb92d41f996a0
def v298 : W := 0xf3fffc3fe7fe1fcfd3707f99b83
def v299 : W := 0xf3ffff3827c19d855978e004044
def v300 : W := 0xffff8000f9c003f336000de3000
def v301 : W := 0xffff8007ffc003db92001fb9000
def v302 : W := 0xc3c3f03f07f81e4e0b8cb88dc65
def v303 : W := 0xcfc0703f1e381c3c2500306a801
def v304 : W := 0xc3ff800001c003f3360008e3000
def v305 : W := 0xc3fc703f06381d8dd1707718b83
def v306 : W := 0xffff8000f9c003f3360008e3000
def v307 : W := 0xc3ff800707c003fbb6001ffb000
def v308 : W := 0xd03c730727f99e6974a6588dc65
def v309 : W := 0xd00073072039824000840880420
def v310 : W := 0xffc3ffffffffffde0bddbdadeed
def v311 : W := 0xcfc070ff1e387c2c2502304a811
def v312 : W := 0xd03c733f20399e65bd8caad6c65
def v313 : W := 0xfffff33800399ff73f8ca004c65
def v314 : W := 0xe3fc70380000018511002000000
def v315 : W := 0xe3fc703fc6381c0c81003218801
def v316 : W := 0xd3c38c0727c6024a42705889382
def v317 : W := 0xe3fc0007c63e1d8990001718b83
def v318 : W := 0xe3fc7c3fc03e018551706500280
def v319 : W := 0xffff8007f80003f336000da0000
def v320 : W := 0xd3c3f33800399e460b8ca004c65
def v321 : W := 0xe3fc7c3fc63e1d8d91503718a81
def v322 : W := 0xd3c3f03f27f81e4e03843889c21
def v323 : W := 0xd3c3f338000002460b8ca000000
def v324 : W := 0xd3c3f338d8399e468b8ca776c65
def v325 : W := 0xd3c3f33827c19e460b8ca004044
def v326 : W := 0xd3c3f33821c182460b8ca885464
def v327 : W := 0xd3c3f338e1c782468b8caf957e6
def v328 : W := 0xfffff33f3ff99fff3f8cb8efc65
def v329 : W := 0xe3fc0307c6018189988c971c464
def v330 : W := 0xe0007c07c03e018000500500280
def v331 : W := 0xfffc7ffffe3fffddd1f57fb8fab
def v332 : W := 0xd3ff800021c00263360008c3000
def v333 : W := 0xd3c3f33f27f99e4e03843889c21
def v334 : W := 0xdfff800039c003f3360008e3000
def v335 : W := 0xdfff800039c00273360008e3000
def v336 : W := 0xfffc7ffff83fffd551f56da0fab
def v337 : W := 0xe003fc07c63e1daaae5a9718b83
def v338 : W := 0xe0007c07c63e1d8880501718b83
def v339 : W := 0xe003fc3fc1fe1da667706543b83
def v340 : W := 0xfffffc3839fe1ff7777068e3b83
def v341 : W := 0xfffffc3ffffe1ffff7707ffbb83
def v342 : W := 0xe3fc7c3821c1818551706885464
def v343 : W := 0xe3fc7c3839fe1d85517068e3b83
def v344 : W := 0xe3fc7c3f003e1d8d51707508b83
def v345 : W := 0xe3fc7c3f003e1d8551706500b83
def v346 : W := 0xe3fc7c3f06381d8551706000000
def v347 : W := 0xffff8007ffc01ffbb6001ffb903
def v348 : W := 0xffff8000f9c003f3b6000ff3000
def v349 : W := 0xfc007fc03801e3d000d508a0428
def v350 : W := 0xe3fc7c3fc03e1d8551706500a81
def v351 : W := 0xe3fc7c3fc03e1d8551706500382
def v352 : W := 0xe3fc7c3fc63e1d8551706500280
def v353 : W := 0xffff800039c003f336000de3000
def v354 : W := 0xe3ff800001c001a336000043000
def v355 : W := 0xfc000000380003d0000008a0000
def v356 : W := 0xfc00003fffc003dcc92afffb000
def v357 : W := 0xfc000007ffc003d880001ffb000
def v358 : W := 0xfc000007f80003d000000da0000
def v359 : W := 0xfc007fc007ffe3d880d5125b6a8
def v360 : W := 0xffff800001c003f336000042000
def v361 : W := 0xfc007fffffc003dcc9fffffb000
def v362 : W := 0xfc007fc03e01ffd880d51ab8d2b
def v363 : W := 0xfc007ff807c003dcc9fff25b000
def v364 : W := 0xffff800000399ff336000004c65
def v365 : W := 0xffff80000007fff336000004156
def v366 : W := 0xfc007fffffffe3dcc9fffffb6a8
def v367 : W := 0xffff800001c003f336000001000
def v368 : W := 0xffff800021c003f336000000000
def v369 : W := 0xffff800007c003f336000000000
def v370 : W := 0xffff800001c003f3360008e3000
def v371 : W := 0xffff800019c003f336000063000
def v372 : W := 0xffff800021c003f3360008c3000
def v373 : W := 0xffff800021c003f3360008a1000
def v374 : W := 0xd3c3f33f27f81e4e0b8cb889801
def v375 : W := 0xffff800727c003f336000880000
def v376 : W := 0xffff800039c003f336000062000
def v377 : W := 0xffff800039c00272260008e3000
def v378 : W := 0xffff800039c00262260008c3000
def v379 : W := 0xffff800039c001a134000042000
def v380 : W := 0xffff800039c003f336000043000
def v381 : W := 0xffff800039c003f3360008e2000
def v382 : W := 0xffff800039c003f3360008a1000
def v383 : W := 0xffff8000f9c003f336000042000
def v384 : W := 0xffff80003fc003f336000042000
def v385 : W := 0xffff800039fe1ff3360008e3b83
def v386 : W := 0xffff800039c1e3f3360008e3428
def v387 : W := 0xffff80003fc003f3360008e3000
def v388 : W := 0xffff8000ffc003f336000000000
def v389 : W := 0xffff800721c003f336000881000
def v390 : W := 0xffff8cc0f9c663f336510de3288
def v391 : W := 0xffff8007f9fe03f336000de3280
def v392 : W := 0xffff8007f9c003f336000da1000
def v393 : W := 0xffff800739c003f336000de3000
def v394 : W := 0xffff800739c003f3360008e3000
def v395 : W := 0xffff8007f9c003f336000de2000
def v396 : W := 0xffff83c039c1e3f3368508e3428
def v397 : W := 0xffff8007ffc003f336000da0000
def v398 : W := 0xffff8007f9ffe3f336000de36a8
def v399 : W := 0xffff8cc039c063f3365108e3008
def v400 : W := 0xfffff30039c183f3368408e3420
def v401 : W := 0xfffff00039c003f336d508e3428
def v402 : W := 0xffff8fc0f9c7e3f3360008e3000
def v403 : W := 0xffff8fc039c1e3f3360008e3000
def v404 : W := 0xfffff00739f803f336d50de36a8
def v405 : W := 0xfffffc07f9fe03f336500de3280
def v406 : W := 0xfffffc0039c003f3365008e3000
def v407 : W := 0xfffff30739f983f3368408e3420
def v408 : W := 0xffffffc001c003f336d50043000
def v409 : W := 0xffc3ffc7f9ffe3d202d50da16a8
def v410 : W := 0xfc007ffff83fe3d449ffeda06a8
def v411 : W := 0xffffffc7f9ffe3f336d50da16a8
def v412 : W := 0xffffffc039c1e3f336d50042000
def v413 : W := 0xffffffc039c003f336d508e3000
def v414 : W := 0xffffffc027c183f336d50000000
def v415 : W := 0xffffffc039ffe3f336d508e36a8
def v416 : W := 0xffffffc039c1e3f336d508e3428
def v417 : W := 0xffffffc7ffffe3f336d50da06a8
def v418 : W := 0xffffffc7f9ffe3f336d50de26a8
def v419 : W := 0xfc007ffff83fffd409ddada4eed
def v420 : W := 0xfc007ffff83fffd048ffcda47fe
def v421 : W := 0xffc07fc7f83fe3d312d50da16a8
def v422 : W := 0xfc03ffc7ffffe3d000d50da06a8
def v423 : W := 0xfc03ffc7f9ffe3d202d50da16a8
def v424 : W := 0xffc38007ffc003da02001da9000
def v425 : W := 0xfffc7c3ff80003d551706da0000
def v426 : W := 0xffc3ffc7ffffe3da02d51da96a8
def v427 : W := 0xfffc0007f80003d110000da0000
def v428 : W := 0xfffffc3fffc003fff7707ffb000
def v429 : W := 0xfffffc07ffc003fbb6501ffb000
def v430 : W := 0xfffc7fc7f83fe3d312d50da06a8
def v431 : W := 0xfffc7ffff83fe3d753f56da06a8
def v432 : W := 0xfffc7ffff83fe3d559ffeda06a8
def v433 : W := 0xffffffc021c183f336d50881420
def v434 : W := 0xe3fc7c3ffffe1d8dd170775ab83
def v435 : W := 0xfffffffff83fe3d75bfdeda06a8
def v436 : W := 0xe3fc7c3ffffe1d8dd1707ffbb83
def v437 : W := 0xf3fffc3fe7fe1d8dd1707718b83
def v438 : W := 0x3fc00ff8f807fc0b5a2ad00d156
def v439 : W := 0x3c3f8fff39f9e0286c2ad54ead5
def v440 : W := 0x3c3f8fff0007fc286c2addad156
def v441 : W := 0x3fc00fc0ffc7fc0793002256156
def v442 : W := 0x3fff8ff8000000277f2ae000000
def v443 : W := 0x3fff8000ffc0002bb600125b000
def v444 : W := 0xfffffff8f807e3f77fffe000000
def v445 : W := 0xc3fff038000003f77fffe000000
def v446 : W := 0xffff8fc7ffc7e3fbb6001ffb000
def v447 : W := 0xffffffff003803f77fffeda06a8
def v448 : W := 0xfffff007fff803fbb6d51ffb6a8
def v449 : W := 0xffff8ff8000003f37e2ac000000
def v450 : W := 0xc3c00ff8ffc7ffd3da2ac256156
def v451 : W := 0xfffffff80007fff77fffe004156
def v452 : W := 0xfffff000000003f737d52000000
def v453 : W := 0xc3c0700707f81fd793d52ff67fe
def v454 : W := 0xc3c0703f00381fdb5affddad7fe
def v455 : W := 0xe3fc7c38000003d753f56000000
def v456 : W := 0xdfc3f3c0ffc7fda5bd5aa256156
def v457 : W := 0xeffc7cc0000003f777f76000000
def v458 : W := 0xfffffff8000001a57d7ae000000
def v459 : W := 0xfffffff839c1e3f77fffe046054
def v460 : W := 0xeffc7cc00000026667a66000000
def v461 : W := 0xfffffff827c19ff77fffe004044
def v462 : W := 0xffff800027c003f336000881000
def v463 : W := 0x3e1c0000000000b83
def v464 : W := 0x7fc0000000004156
def v465 : W := 0x0
def v466 : W := 0x399c0000000004c65
def v467 : W := 0x600000880001218000
def v468 : W := 0x1c0383c03801e2722e8f88a0428
def v469 : W := 0x63e1c0880001218b83
def v470 : W := 0x7ff8003fe00449ffe0006a8
def v471 : W := 0x7ff80000000449ffe000000
def v472 : W := 0xfc007ff8000003d449ffe000000
def v473 : W := 0xfc007fc0003fe3d000d500006a8
def v474 : W := 0x7c01c088000125e957
def v475 : W := 0x7c01c080000100d845
def v476 : W := 0x2c3c0cc0d80661b174734520288
def v477 : W := 0x7c01c0080000256156
def v478 : W := 0xc3c07007003803d713d52da06a8
def v479 : W := 0x7c01c088000125b903
def v480 : W := 0x7c01c088000121d947
def v481 : W := 0x7c01c088000125f845
def v482 : W := 0x7c01c088000125f156
def v483 : W := 0x7c01c088000125f957
def v484 : W := 0xffc7fc0080000256156
def v485 : W := 0x3c3f8ffffffffc28ec2adadfd77
def v486 : W := 0xdfc000088000177b000
def v487 : W := 0xc006000080000710382
def v488 : W := 0x3fc0000880001afb000
def v489 : W := 0x39c00000000008e3000
def v490 : W := 0xc6061c0880001218903
def v491 : W := 0xc6061c0080000210102
def v492 : W := 0x3c3f8ffffffffc28ec2ad75ebd7
def v493 : W := 0xd800000080000772000
def v494 : W := 0xc6061c0880001718b83
def v495 : W := 0xffc000088000125b000
def v496 : W := 0xffc0000080000252000
def v497 : W := 0x3c3f8fffffc7fc28ec2adfff156
def v498 : W := 0xc3c07000000003d713d52000000
def v499 : W := 0x706381c0800001008801
def v500 : W := 0xffc7fc088000125f156
def v501 : W := 0xffc7fc088000125e957
def v502 : W := 0x70000000800001da9000
def v503 : W := 0xffc7fc088000125f957
def v504 : W := 0x70038000800001508a81
def v505 : W := 0x3c3f8ff839c1e0206c2ac046054
def v506 : W := 0x706381c0880001718b83
def v507 : W := 0xd3c3f33fe7ff9e4e8b8cbf9dfe7
def v508 : W := 0x706381c0880001218903
def v509 : W := 0x707c0000880001ffb000
def v510 : W := 0x727c0000800001889000
def v511 : W := 0x21c1800000000885464
def v512 : W := 0x727f99c080000188dc65
def v513 : W := 0xd3c3f33ffffffe4e8b8cbadfd77
def v514 : W := 0x2c3c0cc0000001b174734000000
def v515 : W := 0x727c0000880001adb000
def v516 : W := 0xd3c3f33ffff99e4e8b8cbfffc65
def v517 : W := 0x7c03e000000000500280
def v518 : W := 0x727f99c0880001adfc65
def v519 : W := 0x727f99c0880001a9dd67
def v520 : W := 0x727f99c0880001adfd77
def v521 : W := 0x7c03e000880001718b83
def v522 : W := 0x7c63e000880001718280
def v523 : W := 0x7c606000880001718382
def v524 : W := 0x7c6001c0880001718903
def v525 : W := 0x7c600000880001fb9000
def v526 : W := 0x7c638000880001718a81
def v527 : W := 0x7c6061c0880001718102
def v528 : W := 0xc3c00007000003db12001da9000
def v529 : W := 0x7c63e1c0880001218903
def v530 : W := 0x2c3c0000d80001b1b4000772000
def v531 : W := 0x1c0383c0000002722e8f8000000
def v532 : W := 0x3ff8007c7c0002bb600175b000
def v533 : W := 0x1c0383c039c002722e8f88e3000
def v534 : W := 0x1c0383c039c1e2722e8f8046054
def v535 : W := 0xffff8fffffc7fffbfe2adfff156
def v536 : W := 0xfffff33ffff99fffbf8cbfffc65
def v537 : W := 0xe3fc7c3fc600018dd1707718000
def v538 : W := 0xe3fc7c3806001d8dd1707218903
def v539 : W := 0xe3fc7c3f0038018d51707508a81
def v540 : W := 0xe3fc7c38c6061d85d1706210102
def v541 : W := 0xe3fc7c38c0060185d1706710382
def v542 : W := 0xffff80003fc003fbb6001afb000
def v543 : W := 0xffff8007fffe03fbb6001ffb280
def v544 : W := 0xffff800739c003fb36001deb000
def v545 : W := 0xffff80073fc003fb360018eb000
def v546 : W := 0xffff8007ffc61ffbb6001ffb102
def v547 : W := 0xffff8007ffc603fbb6001ffb382
def v548 : W := 0xffff8007fff81ffbb6001ffb801
def v549 : W := 0xffff8007fff803fbb6001ffba81
def v550 : W := 0xffff8000ffc003f3b6000af3000
def v551 : W := 0x7de0000088000177a000
def v552 : W := 0x7c63e1c0880001fb9b83
def v553 : W := 0xe3fc7c3ffe3ffd8dd1707fb8fab
def v554 : W := 0xffffffc7fffffffbb6d51ffbfab
def v555 : W := 0xe3fc7c3fe7ff9d8dd1707f9dfe7
def v556 : W := 0xe3fc7c3ffffffd8dd170775ebd7
def v557 : W := 0x7c63e1c0880001fb8fab
def v558 : W := 0x7c63e1c0880001f99fa3
def v559 : W := 0x7c7c000088000175b000
def v560 : W := 0x7c63ffc0880001718fab
def v561 : W := 0x7c63f9c088000171cfe7
def v562 : W := 0x7c63e1d8990501718b83
def v563 : W := 0x7c63ffc088000171cbd7
def v564 : W := 0x7c7fe1c088000175bb83
def v565 : W := 0x7c7fe1c088000171dbc7
def v566 : W := 0x7d800000880001ffb000
def v567 : W := 0x7c7fe1c088000175ebd7
def v568 : W := 0x7de3e7c0880001738b8b
def v569 : W := 0x7de3e1c088000177ab83
def v570 : W := 0x7e63f9c0880001f98fa3
def v571 : W := 0x7de3e7c088000175ab93
def v572 : W := 0x7e7fe1c0880001f99b83
def v573 : W := 0x7e7f99c0880001f9dc65
def v574 : W := 0x7e7ff9c0880001a9dd67
def v575 : W := 0x7e7ff9c088000171cbc7
def v576 : W := 0x7f800000000000da0000
def v577 : W := 0x7f83fe00000000da06a8
def v578 : W := 0xffffffc7ffc1e3fbb6d51ffb428
def v579 : W := 0xffff8007fffffffbb6001ffbfab
def v580 : W := 0x7fe3ffc0880001718b83
def v581 : W := 0x7fe00000880001fb8000
def v582 : W := 0x7fe3fe00880001fb86a8
def v583 : W := 0x7fe3e1c0880001fb8b83
def v584 : W := 0x3800000004492ae000000
def v585 : W := 0x7ffc000088000175a000
def v586 : W := 0x7ffc0000880001adb000
def v587 : W := 0x7ff8003e1c0449ffe000b83
def v588 : W := 0xe3fc7c3f063e1d8d51707008b83
def v589 : W := 0xffff8007c60003fbb6001718000
def v590 : W := 0xffff8000d80003f3b6000772000
def v591 : W := 0xffff8007000003fb36001da9000
def v592 : W := 0xffff8007ffc7fffbb6001fff156
def v593 : W := 0xe3fc7c3fde3e1d8dd170777ab83
def v594 : W := 0x7ffc0025a82001ffb000
def v595 : W := 0x7ffc0019990001ffb000
def v596 : W := 0x7ffc01c0880001fff156
def v597 : W := 0x7ffc01c0880001ffb903
def v598 : W := 0x7ffc7fc088000175e156
def v599 : W := 0x7ffc61c0880001ffb102
def v600 : W := 0x7ffc1e00880001ffb428
def v601 : W := 0x7ffc19c0880001fff044
def v602 : W := 0x7ffc1800880001fff464
def v603 : W := 0x7ffc6000880001ffb382
def v604 : W := 0x7ffc1e00880001fff054
def v605 : W := 0x7ffc6600880001ffb288
def v606 : W := 0x7ffc6600880001ffb112
def v607 : W := 0x7ffc7e00880001ffb000
def v608 : W := 0x7fff8000880001ffb6a8
def v609 : W := 0x7ffc7fc0880001adf156
def v610 : W := 0x7fff8000880001ffbc21
def v611 : W := 0x7fff8000880001ffba81
def v612 : W := 0x7fff9800880001ffb420
def v613 : W := 0x7fff81c0880001ffb801
def v614 : W := 0x7ffc01c0880001fff845
def v615 : W := 0x7fff99c0880001adfc65
def v616 : W := 0x7fffe1c088000175ab83
def v617 : W := 0x7fffe000880001ffb280
def v618 : W := 0x7ffff9c0880001ffffe7
def v619 : W := 0x7fffffc088000125e957
def v620 : W := 0x3800001c04492ae004845
def v621 : W := 0x7fffffc0880001fffeed
def v622 : W := 0x7fffffc0880001ffefff
def v623 : W := 0x7fffffc0880001fdfff7
def v624 : W := 0x7fffffc0880001fbdfef
def v625 : W := 0x7fffffc0880001ffbfab
def v626 : W := 0x7fffffc0880001fffbd7
def v627 : W := 0x7fffffc0880001fff7fe
def v628 : W := 0x7fffffc0880001fffd77
def v629 : W := 0x3800001c040908a004845
def v630 : W := 0x2c3c0cc0d80661b1b4510772288
def v631 : W := 0x3800001c00482ac004156
def v632 : W := 0x7fffffc0880001ffffff
def v633 : W := 0xc3c07007003803db12d51da96a8
def v634 : W := 0x3800001c0441206000903
def v635 : W := 0x3800001c04492ae004156
def v636 : W := 0x3800001c044928e004947
def v637 : W := 0xc000006000040704000382
def v638 : W := 0x3800001c04492ae004957
def v639 : W := 0x3fc63e1c0880001718b83
def v640 : W := 0x3806001c0cc1207218903
def v641 : W := 0x30000018000088c8004464
def v642 : W := 0x3c00001e000080a8004054
def v643 : W := 0x33800019c0008088004044
def v644 : W := 0xc3fc63e1c08c0205718b83
def v645 : W := 0xc07c63e1c08c0705718b83
def v646 : W := 0x7007c63e1c0c81503718b83
def v647 : W := 0x3c3ffff8fffffc24edaee256d77
def v648 : W := 0x3c3ffff8fffffc24ed7ae256bd7
def v649 : W := 0x3c3ffff8ffc7fc24edffe256156
def v650 : W := 0xff80007fc04492ae004156
def v651 : W := 0xff80007fc04492ae004957
def v652 : W := 0xff8ffc7fc00c82ac256156
def v653 : W := 0xc3c00000000003d312000000000
def v654 : W := 0xfffffc7fc08c82adfff156
def v655 : W := 0xfffc63ffc08c82ad71cbd7
def v656 : W := 0x703fc63e1c0c81003718b83
def v657 : W := 0x733ffff99c0c898cbfffc65
def v658 : W := 0x733800399c0449aee004d77
def v659 : W := 0x733800399c0449ace004d67
def v660 : W := 0xd3c3ffff27f99e4e4bfff88dc65
def v661 : W := 0xd3c3ff3f27ff9e4e4bfcf88dfe7
def v662 : W := 0xd3c3ffff27fffe4e4baef88dd77
def v663 : W := 0x733800399c0449aee004c65
def v664 : W := 0x733f27f99c0c098cb88dc65
def v665 : W := 0x2c3c0000000001b134000000000
def v666 : W := 0x733fc63f9c0c898cb71cfe7
def v667 : W := 0x7c380000000441706000000
def v668 : W := 0x7c07c63e1c0880501718b83
def v669 : W := 0x1c0380000000027226000000000
def v670 : W := 0x7c38003e1c04497ae004bd7
def v671 : W := 0x7c38003e1c044978e004bc7
def v672 : W := 0x7f3800399c0449fce004c65
def v673 : W := 0x7f38003f9c0449ace004d67
def v674 : W := 0x7f38003f9c044978e004bc7
def v675 : W := 0xffff80c0000003f336030000000
def v676 : W := 0xfffffff8003f9ff77fffe004fe7
def v677 : W := 0x7f3fe7ff9c0cc9fcff9dfe7
def v678 : W := 0x7fc7f83fe00000d50da06a8
def v679 : W := 0x7fc7c63ffc0880d51718fab
def v680 : W := 0x3c3f8ff8000000206c2ac000000
def v681 : W := 0xfffffff8ffc7fff7ffffe256156
def v682 : W := 0x7ff80001e00449ffe004054
def v683 : W := 0x7ff80001800449ffe004464
def v684 : W := 0x7ff800001c0449ffe004845
def v685 : W := 0x7ff800001c0449ffe004156
def v686 : W := 0x7ff800019c0449ffe004044
def v687 : W := 0x7ff80007fc04497ae004156
def v688 : W := 0x7ff80007fc0449aee004156
def v689 : W := 0x7ff800399c0449aee004c65
def v690 : W := 0xffffffff27f99fff7ffff88dc65
def v691 : W := 0x7ff8003ffc0409dda004eed
def v692 : W := 0x7ff8003ffc0048ffc0047fe
def v693 : W := 0x7ff8003f9c0449ffe004fe7
def v694 : W := 0x7ff8003ffc04492ae004957
def v695 : W := 0xffff8000000003f336850000000
def v696 : W := 0xfffffff8003ffff77fffe004bd7
def v697 : W := 0xffffffffffc003fffffffffb000
def v698 : W := 0x7ff8003ffc0449ffe0047fe
def v699 : W := 0xffff8000000003f336510000000
def v700 : W := 0x7ff8003ffc0449fde004fef
def v701 : W := 0xfffffff8003ffff77fffe004d77
def v702 : W := 0x7ff8003ffc0449fee004ff7
def v703 : W := 0x7fffc63e1c0cc9fff718b83
def v704 : W := 0x7ff8003ffc0449ffe004eed
def v705 : W := 0x7ff8003ffc0449ffe004d77
def v706 : W := 0x7ff8003ffc0449ffe004bd7
def v707 : W := 0x7ff8003ffc0449ffe004fff
def v708 : W := 0x7ffffe3ffc0cc1f57fb8fab
def v709 : W := 0x38000000000222e0a8000000
def v710 : W := 0x7ffffffffc0cc9aefadfd77
def v711 : W := 0x7ffffffffc0cc97af75ebd7
def v712 : W := 0x38007ffc0002aa6001ffb000
def v713 : W := 0x3c000000000021b4000252000
def v714 : W := 0xd000733f20399e44098ca884c65
def v715 : W := 0x3c00000000002174224000000
def v716 : W := 0xd000730727f99e480084188dc65
def v717 : W := 0x3f8038000000206c2ac000000
def v718 : W := 0x3fff8ff8ffc7fc27ff2ae256156
def v719 : W := 0x3fff8ff8ffc7fc2bfe2ad25f156
def v720 : W := 0x3fff8ff8ffc7fc2dfd2af25e957
def v721 : W := 0xffff8007fff99ffbb6001fffc65
def v722 : W := 0xd3fff33f27f99e6fbf8cbadfc65
def v723 : W := 0x3c000000000000b12001009000
def v724 : W := 0x3c000000000000713002000000
def v725 : W := 0x3c000fc0ffc7fc0080000256156
def v726 : W := 0x3c38038000000060b08a000000
def v727 : W := 0xd3fff33f27f99e6f7faef88dc65
def v728 : W := 0x3c000fc0f807e19000510520288
def v729 : W := 0x3c000fc0f807e3d000d50da06a8
def v730 : W := 0xd3fff33f27f99e6eefaefadfd77
def v731 : W := 0x3fc00000000002777226000000
def v732 : W := 0x1c0003c7f83fe25000850da06a8
def v733 : W := 0x3fc00380000002575226000000
def v734 : W := 0x3fc003800000005592ae000000
def v735 : W := 0xe3fffc3fc63e1dafff7af718b83
def v736 : W := 0x3fc00380000000753206000000
def v737 : W := 0x3fc003800001c0551206000903
def v738 : W := 0x3c000fc0f807e250008508a0428
def v739 : W := 0xe3fffc3fc7fe1dadfd7af75ebd7
def v740 : W := 0x3fc7c380000000551706000000
def v741 : W := 0x3fc003fc63e1c0dd1207718b83
def v742 : W := 0x3fc7ff80000000559ffe000000
def v743 : W := 0x3fc7c38003e1c0551706000b83
def v744 : W := 0x3ff8000000000233e0a8000000
def v745 : W := 0xfffffff807c003fffffff25b000
def v746 : W := 0xffff803fffc003ffff2afffb000
def v747 : W := 0x3ff80000000002737002000000
def v748 : W := 0x3ff80000000002376224000000
def v749 : W := 0x3ff800007c00029b400125a000
def v750 : W := 0x3ff800007c00023b6000252000
def v751 : W := 0x3ff800007c0002b36001009000
def v752 : W := 0x3ff800007c0002aa600125b000
def v753 : W := 0x1c007fc0383fe25000d508a06a8
def v754 : W := 0x1003830021c182622e8c88c7464
def v755 : W := 0x1fff83c0000002733e8f8000000
def v756 : W := 0x203c0c00c00601a1f4704752382
def v757 : W := 0x2c007fc0d83fe19000d505206a8
def v758 : W := 0x2fff8cc0000001b376734000000
def v759 : W := 0x3fff8ff8000000237e2ac000000
def v760 : W := 0x3c007fc0f83fe00000d500006a8
def v761 : W := 0xc0007fc7003fe3d000d50da06a8
def v762 : W := 0xc3fff000000003f737d52000000
def v763 : W := 0xd0007fc7203fe24000d508806a8
def v764 : W := 0xd3fff338000002673f8ca000000
def v765 : W := 0xe0007fc7c03fe18000d505006a8
def v766 : W := 0xffffffffc63e1ffffffff718b83
def v767 : W := 0xe3fffc38000001a777706000000
def v768 : W := 0xfc007fc0000003d000d50000000
def v769 : W := 0xfffc7ff8000003d559ffe000000
def v770 : W := 0xfffffff8f807fff77fffe004156
def v771 : W := 0xfffffff801c003f77fffe043000
def v772 : W := 0xffffffff20399ff77fffe884c65
def v773 : W := 0xffffffffc03e1ff77fffe500b83
def v774 : W := 0xfc03ffc7f9ffe3f226d50de36a8
def v775 : W := 0x3ff8000ffc0002bb600125b000
def v776 : W := 0xfffc7fc7fe3fe3d990d51fb86a8
def v777 : W := 0xffc07fc7f83fe3db12d51da96a8
def v778 : W := 0xfc3fffc7ffffe3f0a4d50ff26a8
def v779 : W := 0x3ff800007c001bbb600177b000
def v780 : W := 0x3ff800007c0027bb6001afb000
def v781 : W := 0x3ff8000dfc0002bb600177b000
def v782 : W := 0x3ff80003fc0002bb6001afb000
def v783 : W := 0x3ff8038000000075b28e000000
def v784 : W := 0x3ff800727c0002bb6001adb000
def v785 : W := 0x3ff800707c0002bb6001ffb000
def v786 : W := 0x3ff8007ffffe02bb6001ffb6a8
def v787 : W := 0x3ff8038000000273f08a000000
def v788 : W := 0x3ff8038000000257d2ae000000
def v789 : W := 0x3ff8038000000237e2ac000000
def v790 : W := 0x3ff8038000000266f2ae000000
def v791 : W := 0x3ff80380000002777206000000
def v792 : W := 0xfc3c7fc7f83fe3f1b4d50ff26a8
def v793 : W := 0x2c000cc7f83fe19000510da06a8
def v794 : W := 0x3c000fc7f83fe00000000da06a8
def v795 : W := 0x3fff8000ffc00023b6000252000
def v796 : W := 0xc0007007f83fe3d000d50da06a8
def v797 : W := 0xc3fc703f06381c0d51207008801
def v798 : W := 0xd0007307f83fe24000840da06a8
def v799 : W := 0xd3ff800727c0026b36001889000
def v800 : W := 0xe0007c07f83fe18000500da06a8
def v801 : W := 0xfc000007f83fe3d000000da06a8
def v802 : W := 0xfffffc07fffe1ffbb6501ffbb83
def v803 : W := 0xfc3ffffff83fe3f06cffcda06a8
def v804 : W := 0xfc3c7fc7f83fe3f174f74da06a8
def v805 : W := 0xfc03ffc7f83fe3f22edf8da06a8
def v806 : W := 0xffc3fffff83fe3d60bddada06a8
def v807 : W := 0xffc07fc7f83fe3d713d52da06a8
def v808 : W := 0x3ff803801c000277f2ae005044
def v809 : W := 0x3ff8038000001b77f7be000000
def v810 : W := 0x3ff803800001c277f2ae000903
def v811 : W := 0x3ff8038000002777fafe000000
def v812 : W := 0x3ff803800001c277f2ae004845
def v813 : W := 0x3ff803800001c277f2ae004156
def v814 : W := 0x3ff803806001c2fff2af218903
def v815 : W := 0x3ff803801c000277f2ae046054
def v816 : W := 0x3ff803801c000277f2ae043000
def v817 : W := 0x3ff803807c01c27ff2ae256156
def v818 : W := 0x3ff803807c01c277f2ae004044
def v819 : W := 0x3ff803807c01c0fdb28f21d947
def v820 : W := 0x3ff803807c01c2ced2af25e957
def v821 : W := 0x3ff803807c01c2bfe2ad25f156
def v822 : W := 0x1003830021c182622e8e8885464
def v823 : W := 0x3ff803807c01c2fbf08b25f845
def v824 : W := 0x3ff803807c01c2f7f2af00d845
def v825 : W := 0x3ff803807c01c2fff2af25e957
def v826 : W := 0x3fffc38000000277f7ae000000
def v827 : W := 0x3ff8cf8000000277f7be000000
def v828 : W := 0x3ff83f8000000277fafe000000
def v829 : W := 0x3fff038000000277fffe000000
def v830 : W := 0x3ff8ff80007fc277f2ae004156
def v831 : W := 0x3ff8ff8000000277f2ae000000
def v832 : W := 0x3fff33800399c277faee004c65
def v833 : W := 0x3fff338000000277faee000000
def v834 : W := 0x3fffc38003e1c277f7ae000b83
def v835 : W := 0xc0000001800003024000062000
def v836 : W := 0x3fffff8003fe0277fffe0006a8
def v837 : W := 0x3ff803807c01c2fff2af25f957
def v838 : W := 0x10038007ffc0024a82001ffb000
def v839 : W := 0x1003800021c0024202000881000
def v840 : W := 0xfff80001fc0003bb600127b000
def v841 : W := 0xc0000c01800602024020042010
def v842 : W := 0xfff80f8000000377f2be000000
def v843 : W := 0x10038007ffc0000880001ffb000
def v844 : W := 0x1003800027c0000000000000000
def v845 : W := 0x2c3c0cc0d8066191d071473038a
def v846 : W := 0xdfc3f33f3ff99e7e2f8cb8efc65
def v847 : W := 0xdfc3f3ff3ff9fe6e2f8eb8cfc75
def v848 : W := 0xdfc3f3ff27f99e7e2f8fb88dc65
def v849 : W := 0x10038307e7ff9e4a8a8c9f9dfe7
def v850 : W := 0x1003830727f99e4a0a8c988dc65
def v851 : W := 0x203c0c000000018150704000000
def v852 : W := 0x1003830021c182622e8e88c7474
def v853 : W := 0x10038307ffc1824a8a8c9fff464
def v854 : W := 0xc000007ffc00038a4001ffb000
def v855 : W := 0xfffffffffffffc2ced2af25e957
def v856 : W := 0x13ff800027c0026bb6001adb000
def v857 : W := 0x1003833fe7ff9c088808971cbc7
def v858 : W := 0x1003833f27f99c080808988dc65
def v859 : W := 0x10038338ffc7fc0088088256156
def v860 : W := 0x13ff800027c0002bb600125b000
def v861 : W := 0x1003833fffc19c0888089fff044
def v862 : W := 0x13ff833821c182677faee885464
def v863 : W := 0x13ff8338000002677faee000000
def v864 : W := 0x13ff8338000000277f2ae000000
def v865 : W := 0x1c000007ffc0025880001ffb000
def v866 : W := 0x13ff833827c19c277f2ae004044
def v867 : W := 0x1c0003c7ffc1e25880851ffb428
def v868 : W := 0x1c0003c7fe3ffe5880851fb8fab
def v869 : W := 0x1c03800039c0002024000042000
def v870 : W := 0x1c038007ffc00028a4001ffb000
def v871 : W := 0xfffffc3fc63e1ffff7707718b83
def v872 : W := 0xffff8307ffc183fbbe8c9fff464
def v873 : W := 0x1c03830021c182722e8c8885464
def v874 : W := 0x1c038007fffe1e7aa6001ffbb83
def v875 : W := 0x1c03830039c182622e8c88c7464
def v876 : W := 0xe3fc7cf80000018551736000000
def v877 : W := 0xfffffff839c183f77fffe8e7464
def v878 : W := 0x1c038307fff99e7aae8c9fffc65
def v879 : W := 0x1c0383c021c182622e8e8885464
def v880 : W := 0x1c0383c039c182722e8f88e7464
def v881 : W := 0x3c3f8ff8ffc7fe62eeaecad7576
def v882 : W := 0x1c0383c039c1e2722e8f88a546c
def v883 : W := 0x1c0383c039c1e2520a8d88a546c
def v884 : W := 0xe3fc7c380000019551716000000
def v885 : W := 0x1c0383c039c1e2702c8f88e647c
def v886 : W := 0xfffffff839c1e3f77fffe8c7474
def v887 : W := 0x1c0383c039c1e2722e8d88e746c
def v888 : W := 0x1c0383c039c1e2722e8e88e7474
def v889 : W := 0x1c0383c039c1e2722e8f88e747c
def v890 : W := 0x1c0383c039c1e2722e8f88e647c
def v891 : W := 0x1c0383c039c1e2722e8f88c7474
def v892 : W := 0x1c0383c0ffc7fc20ac0a8256156
def v893 : W := 0xc3c070000000018511502000000
def v894 : W := 0x1c0383c7ffffe27aa6851ffb6a8
def v895 : W := 0x1c0383c7ffc1e028ac0a9fff054
def v896 : W := 0x1c0383c7ffc0027aae8f9ffb000
def v897 : W := 0x1c0383c7ffc7fe7aae0a9fff156
def v898 : W := 0x1c0383c7fffffe6aae8e9adfd77
def v899 : W := 0x1c0383c7fffffc28ac0a975ebd7
def v900 : W := 0x1fff803839c002777f2ae8e3000
def v901 : W := 0x1fff80000000027336000000000
def v902 : W := 0x1fff800007c0027bb600125b000
def v903 : W := 0x1fff80003fc0002bb600125b000
def v904 : W := 0x1fff8007ffc0027bb6001ffb000
def v905 : W := 0x1fff8038000002777f2ae000000
def v906 : W := 0x20000c07c63e1d8880501718b83
def v907 : W := 0x1fff83f8000000277f2ae000000
def v908 : W := 0x1fff83c03fc1e27bb6851afb428
def v909 : W := 0x1fff83f839c1e0277f2ae046054
def v910 : W := 0x1fff83f83801e2777fafe8a0428
def v911 : W := 0x20000c07c63e1c0880001718b83
def v912 : W := 0x1ffffff8000002777fffe000000
def v913 : W := 0xeffc7cffde3e7dadf572775ab93
def v914 : W := 0xeffc7c3fde3e1dbdf570777ab83
def v915 : W := 0x203c0c07c63e1d89d0705718b83
def v916 : W := 0x203c0c00c00601a1f4724752392
def v917 : W := 0x203c0c380000000040204000000
def v918 : W := 0xfffffff8ffc7fda5fd7ae256156
def v919 : W := 0x23ff8000c7c001abb600175b000
def v920 : W := 0x23fc0c380000000551206000000
def v921 : W := 0x203c0ff8c607fc00c82ac214156
def v922 : W := 0x203c0c3fc63e1c08c0205718b83
def v923 : W := 0x23ff8000c7c0002bb600125b000
def v924 : W := 0x23fc0c380000018551706000000
def v925 : W := 0x2c000007ffc0019880001ffb000
def v926 : W := 0x23ff8c38000001a77f7ae000000
def v927 : W := 0x23ff8c38000000277f2ae000000
def v928 : W := 0x2c007fc7f83fe19000d50da06a8
def v929 : W := 0x2c000cc7de3e7d9880511738b8b
def v930 : W := 0x2c000cc7ffc6619880511ffb288
def v931 : W := 0x2c3c0007ffc001b9b4001ffb000
def v932 : W := 0xffff8c07ffc603fbf6705ffb382
def v933 : W := 0x2c3c0c00d80601a1f4704752382
def v934 : W := 0x2c3c0cc0d80661b1f471477238a
def v935 : W := 0x2c3c0cc0d80601b1f4734772382
def v936 : W := 0x3c3f8ff8ffc7fda1fc7ac7563d6
def v937 : W := 0x2c3c0cc0d80661b1f473477239a
def v938 : W := 0x2c3c0cc0d80661b1f4734752392
def v939 : W := 0x2c3c0cc0d80661b1f4724772392
def v940 : W := 0x2c3c0ff8d807fc20ec2ac256156
def v941 : W := 0x2ffc0cf8000001b575736000000
def v942 : W := 0x2ffc0cc0000001b777736000000
def v943 : W := 0x3fff8ff8ffc7fc2eef2af25f957
def v944 : W := 0x2fff800007c001bbb600125b000
def v945 : W := 0x2fff8000000001b336000000000
def v946 : W := 0x2fff8000dfc0002bb600125b000
def v947 : W := 0x2fff8038000001b77f2ae000000
def v948 : W := 0x2fff8007ffc001bbb6001ffb000
def v949 : W := 0x2fff8cf8000000277f2ae000000
def v950 : W := 0x2fff8cc0dfc661bbb651177b288
def v951 : W := 0x2ffffff8000001b77fffe000000
def v952 : W := 0x2fff8cf8d80661b77f7be520288
def v953 : W := 0xfc3ffffffffffda0ec7ac7563d6
def v954 : W := 0x303f8f38e7c79c00c828c214146
def v955 : W := 0x3c000007ffc0000880001ffb000
def v956 : W := 0xfc3ffffffffffe60ecaecad6576
def v957 : W := 0x3c3f8000f9c003f3b6000ff3000
def v958 : W := 0x3c038fc0f9c7e0202c0a8046054
def v959 : W := 0x3c000fc7ffc7e00880001ffb000
def v960 : W := 0x3c007fc7f83fe00000d50da06a8
def v961 : W := 0x3c3c0fc0f807e020e4224252112
def v962 : W := 0x3c3f80000000002024000000000
def v963 : W := 0xffff8ff8ffc7fff3fe2ac256156
def v964 : W := 0x3c3f8c38ffc61c20e4204252102
def v965 : W := 0xffff8fffffc7fe6aee2adadf156
def v966 : W := 0xffff8fffffc7fda9fc2ad75e156
def v967 : W := 0x3c3f8000ffc001b1b4000772000
def v968 : W := 0x3c3f8007ffc00028a4001ffb000
def v969 : W := 0x3c3f8000ffc00272a6000af3000
def v970 : W := 0x3c3f8cc0ffc66020e4224252112
def v971 : W := 0xfffffffffffffffbfeffdfff7fe
def v972 : W := 0x3c000fc7fe3ffc0880001718b83
def v973 : W := 0x3fff8000ffc00029b400125a000
def v974 : W := 0xfffffff8ffc7fe66efaee256156
def v975 : W := 0x3c3f8ff827c19c206c2ac004044
def v976 : W := 0xfffffffffffffff7ffffeff67fe
def v977 : W := 0x3c3f8ff8ffc00020ec2ac252000
def v978 : W := 0x3c3f8fff27f99c286c2ad88dc65
def v979 : W := 0x3fff80000000002336000000000
def v980 : W := 0x3fff800007c0002bb600125b000
def v981 : W := 0x3fff8038000000277f2ae000000
def v982 : W := 0x3fff8000ffc0002aa600125b000
def v983 : W := 0x3fff8000ffc0027bb6001afb000
def v984 : W := 0x3fff8000ffc001bbb600177b000
def v985 : W := 0x3fff8007ffc0002bb6001ffb000
def v986 : W := 0x3fff8000ffc003fbb6001ffb000
def v987 : W := 0x3fff8ff8000000257d2ae000000
def v988 : W := 0x3fff8fc0ffc7e02bb600125b000
def v989 : W := 0x3fff8ff8000000266f2ae000000
def v990 : W := 0x3fff8ff8000002777fafe000000
def v991 : W := 0x3fff8ff8000001b77f7be000000
def v992 : W := 0x3fff8ff8f807e0277f2ae000000
def v993 : W := 0x3fff8ff8000003f77fffe000000
def v994 : W := 0xc0007007c63e1d8880501718b83
def v995 : W := 0xc0000007ffc003d880001ffb000
def v996 : W := 0xc0007007c63e1c0880001718b83
def v997 : W := 0xc0007007fff803d880d51ffb6a8
def v998 : W := 0xc0007007c63e1fd880d51fb8fab
def v999 : W := 0xc3c00007ffc003db92001ffb000
def v1000 : W := 0xc3c07007c63e1d8d91503718b83
def v1001 : W := 0xc3c070380000000401002000000
def v1002 : W := 0xf3ffff3f27f99fcf5bfcf88dc65
def v1003 : W := 0xd3fff33f27f99e4fdbacfa9dd67
def v1004 : W := 0xe3fffc3fc7fe1d8fdb78f71dbc7
def v1005 : W := 0xf3fff33fe7f99fcf9b8cbf9dc65
def v1006 : W := 0x3ffffff8000000277fffe000000
def v1007 : W := 0xc3c3f03f07f81c0c0908b00c845
def v1008 : W := 0xc3c0703f06381d8d11503508a81
def v1009 : W := 0xf3ffff3fe7ff9e4ecbacfa9dd67
def v1010 : W := 0xffffffffffffffdfdbfdffbdfef
def v1011 : W := 0xc3c0733f06399c0c098cb00cc65
def v1012 : W := 0xc3c0733f00399e4e0b8cb88dc65
def v1013 : W := 0xc3c0703fc63e1c0c81003718b83
def v1014 : W := 0xc3c07c3f063e1c0c41707008b83
def v1015 : W := 0xc3c07c3f003e1d8d51707508b83
def v1016 : W := 0xc3c3f33f07f99c0e0b8cb00dc65
def v1017 : W := 0xc3c3f03f27f99e4e0b8cb88dc65
def v1018 : W := 0xc3c3f03f27f99c0e0b08b88dc65
def v1019 : W := 0xc3fc70380000018551706000000
def v1020 : W := 0xc3fc70380000000551206000000
def v1021 : W := 0xc3fc7000000003f777f76000000
def v1022 : W := 0xc3c3f33f07f99e4e0b8cb88dc65
def v1023 : W := 0xc3fc703f06381c0cc1207218903
def v1024 : W := 0xc3fc7038000003d753f56000000
def v1025 : W := 0xc3ff800007c003fbb600125b000
def v1026 : W := 0xc3fc703fc63e1c0dd1207718b83
def v1027 : W := 0xc3fc7c3f063e1d8dd1707718b83
def v1028 : W := 0xc3fc7c3f063e1c0dd1707218b83
def v1029 : W := 0xc3fc703fc63e1d8dd1707718b83
def v1030 : W := 0xc3ff8000000003f336000000000
def v1031 : W := 0xc3ff8007ffc003fbb6001ffb000
def v1032 : W := 0xc3ff800707c0026bb6001adb000
def v1033 : W := 0xc3ff800707c001abb600175b000
def v1034 : W := 0xc3ff800707c0002bb600125b000
def v1035 : W := 0xc3fff038000002677faee000000
def v1036 : W := 0xc3fff00707f803fbb6d51ffb6a8
def v1037 : W := 0xc3ff8038000003f77f2ae000000
def v1038 : W := 0xc3fff038000001a77f7ae000000
def v1039 : W := 0xc3fff038000000277f2ae000000
def v1040 : W := 0xd0007307fff9824880841ffb420
def v1041 : W := 0xd0000007ffc0024880001ffb000
def v1042 : W := 0xc3fffff8000003f77fffe000000
def v1043 : W := 0xd0007307e63f9e4880841f98fa3
def v1044 : W := 0xd3c380000000024202000000000
def v1045 : W := 0xfffff33f27f99fff3f8cb88dc65
def v1046 : W := 0xfffff03ffff81fffb7003ffb801
def v1047 : W := 0xd3c38007ffc0024a82001ffb000
def v1048 : W := 0xfffff33ffff99e6eaf8cbadfc65
def v1049 : W := 0xd3c3800727c003db12001da9000
def v1050 : W := 0xd3c3f00727f8024e03843889c21
def v1051 : W := 0xd3c3f03f27f81e4e0b08b88d845
def v1052 : W := 0xffffffffffffffffbfddbfffeed
def v1053 : W := 0xd3c3f03f27f99e4e0300388dc65
def v1054 : W := 0xd3c3f03f27f81e4e0b8cb88dc65
def v1055 : W := 0xd3c3f338ffc7fe468b8ca256156
def v1056 : W := 0xffffffff27f99e6e6faef88dc65
def v1057 : W := 0xd3c3f33f27c0024e0b8cb889000
def v1058 : W := 0xd3c3f33f07f81e4e0b8cb88dc65
def v1059 : W := 0xd3c3f33f07f81e4e0b8cb00d845
def v1060 : W := 0xd3c3f33f06381e4e0b8cb008801
def v1061 : W := 0xffffffffffffffff7ffffdadeed
def v1062 : W := 0xc3fff03f003803f77fffeda06a8
def v1063 : W := 0xf3ffff3fe7ff9d8dd978f71cbc7
def v1064 : W := 0xd3c3f33f27f99c0e0b08b00d845
def v1065 : W := 0xd3c3f33f27f99c0c098cb00cc65
def v1066 : W := 0xd3c3f33f27f99c0c0908b88dc65
def v1067 : W := 0xd3c3f33f27f99e4c098cb88cc65
def v1068 : W := 0xd3ff80000000026336000000000
def v1069 : W := 0xd3c3f33f27f99e4e0b8cb00c845
def v1070 : W := 0xd3c3f33f27f99e4e0b08b88d845
def v1071 : W := 0xd3ff800727c0026aa6001adb000
def v1072 : W := 0xd3ff800007c0026bb600125b000
def v1073 : W := 0xd3ff8007ffc0026bb6001ffb000
def v1074 : W := 0xd3ff800727c003fbb6001ffb000
def v1075 : W := 0xd3fff338000002475bace000000
def v1076 : W := 0xd3fff30727f9826bb6841adb420
def v1077 : W := 0xd3ff8038000002677f2ae000000
def v1078 : W := 0xd3fff338000002666faee000000
def v1079 : W := 0xd3fffff8000002677fffe000000
def v1080 : W := 0xd3fff33f203982677faee880420
def v1081 : W := 0xd3fff338000003f77fffe000000
def v1082 : W := 0xdfc380073fc0027a260018eb000
def v1083 : W := 0xdfc3800739c003fb36001deb000
def v1084 : W := 0xdfff80073fc003fbb6001ffb000
def v1085 : W := 0xdfff80073fc0027bb6001afb000
def v1086 : W := 0xe0007c07fffe018880501ffb280
def v1087 : W := 0xe0000007ffc0018880001ffb000
def v1088 : W := 0xe0000007c600018880001718000
def v1089 : W := 0xdffff3f8000003f77fffe000000
def v1090 : W := 0xe0000007c63e1d8880001718b83
def v1091 : W := 0xe0007c000000018000500000000
def v1092 : W := 0xe0007c07c63e018880501718280
def v1093 : W := 0xe03c7c3fc63e1d80c0704710382
def v1094 : W := 0xe3c07c3fc63e1d8c01503508a81
def v1095 : W := 0xe3fc0000000003d312000000000
def v1096 : W := 0xdffff3f8000002777fafe000000
def v1097 : W := 0xe3fc703fc63e1d8d91003718b83
def v1098 : W := 0xe3fc0c000000018150704000000
def v1099 : W := 0xe3fc00380000018551206000000
def v1100 : W := 0xe3fc0007ffc0018990001ffb000
def v1101 : W := 0xe3fc7000000003d713d52000000
def v1102 : W := 0xe3fc70000000018511502000000
def v1103 : W := 0xe3fc0c380000018150204000000
def v1104 : W := 0xe3fc703fc6381d8d91503718a81
def v1105 : W := 0xe3fc703fc6381d8dd1707718b83
def v1106 : W := 0xe3fc703fc6381d8dd1207718903
def v1107 : W := 0xe3ff800007c001abb600125b000
def v1108 : W := 0xe3fc7c000000018551706000000
def v1109 : W := 0xe3fc7c000000018110500000000
def v1110 : W := 0xe3fc7c00000003d753f56000000
def v1111 : W := 0xe3fc7c380000000441206000000
def v1112 : W := 0xfffffffffffffffff7f57ffbfab
def v1113 : W := 0xffff8000ffc001a1b4000252000
def v1114 : W := 0xffff83c7ffffe3fbb6851ffb6a8
def v1115 : W := 0xe3fc7fffc63e1d8dd9fff718b83
def v1116 : W := 0xe3fc7c3fc63e1fdfd3f57718b83
def v1117 : W := 0xeffc7cffc63e1dbdf5737718b83
def v1118 : W := 0xe3fc7c380000018551f56000000
def v1119 : W := 0xfffc7fffc63e1fddd1f57718b83
def v1120 : W := 0xf3ffff3fc63e1fcfdbfcf718b83
def v1121 : W := 0xffffffffc63e1dadfd7af718b83
def v1122 : W := 0xffffffff06381fff7ffff008801
def v1123 : W := 0xe3fc7c380000018551706500280
def v1124 : W := 0xe3fc7c38000003c753f46000000
def v1125 : W := 0xe3fc7c380000018753706000000
def v1126 : W := 0xe3fc7c3800000185597ae000000
def v1127 : W := 0xe3fc7c38000001a575726000000
def v1128 : W := 0xe3fc7c38000003d753706000000
def v1129 : W := 0xe3fc7c38000003d551f56000000
def v1130 : W := 0xe3fc7c3800001d8551706000903
def v1131 : W := 0xe3fc7c3f06381d8dd1707218903
def v1132 : W := 0xe3fc7c3f0038018551706000000
def v1133 : W := 0xe3fc7c3800381d8551706000801
def v1134 : W := 0xe3fc7c3800061d8551706000102
def v1135 : W := 0xe3fc7c380006018551706000382
def v1136 : W := 0xe3fc7c380038018551706000a81
def v1137 : W := 0xe3fc7c38003e018551706000280
def v1138 : W := 0xe3fc7c3806001d8551706000000
def v1139 : W := 0xe3fc7c38c006018551706500280
def v1140 : W := 0xe3fc7c38c006018551706000000
def v1141 : W := 0xe3fc7c3f003803d551f56da06a8
def v1142 : W := 0xe3fc7c3f0038018551706500280
def v1143 : W := 0xe3fc7c3f06381c0c41207008801
def v1144 : W := 0xe3fc7c3f06381d8d51707508a81
def v1145 : W := 0xe3fc7c3fc000018551706500000
def v1146 : W := 0xe3fc7c3f06381d8dd1707718b83
def v1147 : W := 0xfffffffffe3fffffffffffb8fab
def v1148 : W := 0xe3fc7c3fc03e03d753f56da06a8
def v1149 : W := 0xe3fc7c3fc03e1d8dd1707718b83
def v1150 : W := 0xe3fc7c3fc6381d8dd1707718801
def v1151 : W := 0xe3fc7ff8000003d75bffe000000
def v1152 : W := 0xe3fc7c3fc63e1d8dd1707218903
def v1153 : W := 0xe3fc7c3fc63e1d8cc1707718b83
def v1154 : W := 0xe3fc7c3fc63e1d85d1706710382
def v1155 : W := 0xe3fc7c3fc63e1c0dd1207218903
def v1156 : W := 0xe3fc7c3fc63e1c0cc1707218b83
def v1157 : W := 0xe3fc7c3fc63e1d8d51707508a81
def v1158 : W := 0xe3fc7c3fc63e1d8dd1207718903
def v1159 : W := 0xe3fc7f3800399d8559fce004c65
def v1160 : W := 0xe3fc7c3ff83fe18551706da06a8
def v1161 : W := 0xe3fc7f380000018559fce000000
def v1162 : W := 0xe3fc7ff800000185597ae000000
def v1163 : W := 0xe3fc7ff80000018551f56000000
def v1164 : W := 0xe3ff8000000001a336000000000
def v1165 : W := 0xe3fc7fffc03fe18559ffe5006a8
def v1166 : W := 0xe3fc7ff8003fe18551f560006a8
def v1167 : W := 0xe3fc7ff80007fd85597ae004156
def v1168 : W := 0xe3ff8007c7c001a9b400175a000
def v1169 : W := 0xe3fffc07c7fe01abb650175b280
def v1170 : W := 0xe3ff8007c7c003fbb6001ffb000
def v1171 : W := 0xe3ff8038000001a77f2ae000000
def v1172 : W := 0xe3ff8007ffc001abb6001ffb000
def v1173 : W := 0xe3fffc38000001a57d7ae000000
def v1174 : W := 0xe3fffc38000001875b78e000000
def v1175 : W := 0xe3fc7c3fc63e1c0cc1207718b83
def v1176 : W := 0xeffc7cffd83e61b575736520288
def v1177 : W := 0xeffc7000000003f737d52000000
def v1178 : W := 0xec007fc7d83fe19000d505206a8
def v1179 : W := 0xe3fffff8000001a77fffe000000
def v1180 : W := 0xe3fffc3fc03e01a77f7ae500280
def v1181 : W := 0xe3fffc38000003f77fffe000000
def v1182 : W := 0xec007cc7d83e63d000d50da06a8
def v1183 : W := 0xec007cc7d83e619000510520288
def v1184 : W := 0xeffc0000000003f336000000000
def v1185 : W := 0xeffc0000000001b134000000000
def v1186 : W := 0xec007fc7d83fe3d000d50da06a8
def v1187 : W := 0xeffc0cc0000003f376734000000
def v1188 : W := 0xeffc0cc0000001b174734000000
def v1189 : W := 0xeffc7cf80000019551716000000
def v1190 : W := 0xeffc7cc0000001b575736000000
def v1191 : W := 0xeffc7c38000001b575706000000
def v1192 : W := 0xeffc7cc7d83e63f777f76da06a8
def v1193 : W := 0xeffc7cf8000001a575726000000
def v1194 : W := 0xeffc7cf8d806619551716520288
def v1195 : W := 0xeffc7cf8000003f777f76000000
def v1196 : W := 0xeffffcf8000003f77fffe000000
def v1197 : W := 0xefff8007dfc001bbb600177b000
def v1198 : W := 0xeffc7ff8000003f77fffe000000
def v1199 : W := 0xeffc7ff8000001b57dffe000000
def v1200 : W := 0xeffffcf8000001b77f7be000000
def v1201 : W := 0xefff8007dfc003fbb6001ffb000
def v1202 : W := 0xf3fc7f38000003c551f46000000
def v1203 : W := 0xf0007f3fe03f9fc449fced84fe7
def v1204 : W := 0xf0007f07e7ff9fc880d41f9dfe7
def v1205 : W := 0xf3fc7f3f203983c551f46880420
def v1206 : W := 0xf3ff8007e7c003ebb6001fdb000
def v1207 : W := 0xf3fff338000003c71b8ca000000
def v1208 : W := 0xf3ff8007ffc003cb92001ffb000
def v1209 : W := 0xf3ffff38000003d75bfde000000
def v1210 : W := 0xf3ffff38000002464bace000000
def v1211 : W := 0xf3ffff38000001855978e000000
def v1212 : W := 0xf3ffff38003f9fc75bfce004fe7
def v1213 : W := 0xf3ffff38000003e77ffee000000
def v1214 : W := 0xf3ffff3fe03f83c75bfced806a0
def v1215 : W := 0xfc000000000003d000000000000
def v1216 : W := 0xf3fffff8000003c75bffe000000
def v1217 : W := 0xfc007307fff99fd880841fffc65
def v1218 : W := 0xfc0003c7f801e3d000850da0428
def v1219 : W := 0xfc000007fe3e1fd880001fb8b83
def v1220 : W := 0xfc000007fe0003d880001fb8000
def v1221 : W := 0xfc000fc7ffc7ffd880001fff156
def v1222 : W := 0xfc000fc7f807e3d000000da0000
def v1223 : W := 0xfc000cc7f80663d000510da0288
def v1224 : W := 0xfc007307f83983d000840da0420
def v1225 : W := 0xfc007007f83803d000d50da06a8
def v1226 : W := 0xfc007c07fffe1fd880501ffbb83
def v1227 : W := 0xfc007c07f83e03d000500da0280
def v1228 : W := 0xf3fffc38000003c753706000000
def v1229 : W := 0xfffffffff83fe3f77fffe500280
def v1230 : W := 0xfc007fc7f80003d000d50da0000
def v1231 : W := 0xfc007fc7c03e03d000d50500280
def v1232 : W := 0xfc007fc7003803d000d50da06a8
def v1233 : W := 0xfc007fc0f807e3d000d50000000
def v1234 : W := 0xfc007fc7203983d000d50880420
def v1235 : W := 0xfc007fc7c63e1fd880d51718b83
def v1236 : W := 0xfc007fc7f83fe00000000000000
def v1237 : W := 0xfc007fc7f83fe19000510520288
def v1238 : W := 0xffffffc7ffffe3fbb6501ffb280
def v1239 : W := 0xfc007fc7f83fe18000d505006a8
def v1240 : W := 0xfc007fc7f83fe18000500da06a8
def v1241 : W := 0xfffffffff83fe3f77fffe880420
def v1242 : W := 0xfc007fc7f83fe3d000500da0280
def v1243 : W := 0xfc007fc7f83fe24000d508806a8
def v1244 : W := 0xffffffc7ffffe3fbb6841ffb420
def v1245 : W := 0xfc007fc7f83fe24000840da06a8
def v1246 : W := 0xfc007fc7f83fe3c000d40d806a0
def v1247 : W := 0xfc007fc7f83fe250008508a0428
def v1248 : W := 0xfc007fc7f83fe3d000d50880420
def v1249 : W := 0xfc007fc7f83fe3d000d50500280
def v1250 : W := 0xfc007fc7f83fe3d000840da0420
def v1251 : W := 0xfc007fc7ffc003d880d51ffb000
def v1252 : W := 0xfc007fc7fffffe4880841adfd77
def v1253 : W := 0xfc007fc7fffffd888050175ebd7
def v1254 : W := 0xfc007fc7ffffffd880d51ffbfab
def v1255 : W := 0xfc007fc7ffffffd880d51fbdfef
def v1256 : W := 0xfffc0000000003d110000000000
def v1257 : W := 0xfc007ffff83fffd449ffeda4fff
def v1258 : W := 0xfc007ffff83ffe4449aee884d77
def v1259 : W := 0xfc007ff8f807ffd449ffe004156
def v1260 : W := 0xfc007fc7ffffffd880d51fffeed
def v1261 : W := 0xfc007fc7ffffffd880d51fff7fe
def v1262 : W := 0xfc007fc7ffffffd880d51ffffff
def v1263 : W := 0xfc007ffff83ffd84497ae504bd7
def v1264 : W := 0xfc007fff20399fd449ffe884c65
def v1265 : W := 0xfc007ffff83fffd449fdeda4fef
def v1266 : W := 0xfc007ffff83fffd449ffeda4eed
def v1267 : W := 0xfc007ffff83fffd449ffeda47fe
def v1268 : W := 0xfc3f8007ffc003f0a4000ff2000
def v1269 : W := 0xfc038007ffc003faa6001ffb000
def v1270 : W := 0xfc038007f9c003f226000de3000
def v1271 : W := 0xfc007ffffe3fffdcc1f57fb8fab
def v1272 : W := 0xfffc7ff8000003d753f56000000
def v1273 : W := 0xfffc7c38000003d551706000000
def v1274 : W := 0xfffc7fc0000003f777f76000000
def v1275 : W := 0xfffc7fc0000003d110d50000000
def v1276 : W := 0xfffc7ff80000018551706000000
def v1277 : W := 0xfffc7fc7f83fe3f777f76da06a8
def v1278 : W := 0xfffc7ff83801e3d551f568a0428
def v1279 : W := 0xfffc7ff8003fffd551f56000fab
def v1280 : W := 0xfffc7ff8000003f575f76000000
def v1281 : W := 0xfffc7ff8f807e18551706000000
def v1282 : W := 0xfffc7ffff83fe3f575f76da06a8
def v1283 : W := 0xfc007fc7ffffffd880d51ffefff
def v1284 : W := 0xffff8fffffc003fbfe2adffb000
def v1285 : W := 0xffff80000000026226000000000
def v1286 : W := 0xffff8000000001a134000000000
def v1287 : W := 0xffff8c3fffc61ffbf6205ffb102
def v1288 : W := 0xffff83c7ffc003fbbe8f9ffb000
def v1289 : W := 0xffff803fffc01ffff7207ffb903
def v1290 : W := 0xffff8cc7ffc663fbf6225ffb112
def v1291 : W := 0xffff8cc7ffc003fbf6735ffb000
def v1292 : W := 0xfffff007fff803ffb7503ffba81
def v1293 : W := 0xfffff007ffc003ffb7d53ffb000
def v1294 : W := 0xfffff007fff803ffb7843ffbc21
def v1295 : W := 0xfffff33fffc003ffbf8cbffb000
def v1296 : W := 0xffffffff27c003ff7ffff889000
def v1297 : W := 0xfffffff8ffc003f7ffffe252000
def v1298 : W := 0xffffffffffffe3fffffffffb6a8
def v1299 : W := 0xfffffffffffe1ffffffffffbb83
def v1300 : W := 0xffff8000000003f737002000000
def v1301 : W := 0xffff8000000003f3360008a1000
def v1302 : W := 0xffff8000000003f336000520000
def v1303 : W := 0xffff8000000003f376224000000
def v1304 : W := 0xffff8000000003f33e0a8000000
def v1305 : W := 0xffff800007c003fb36001009000
def v1306 : W := 0xffff800007c003f3b6000252000
def v1307 : W := 0xffff8000180003f336000062000
def v1308 : W := 0xffff8000380003f3360008a0000
def v1309 : W := 0xffff8007000003f336000da0000
def v1310 : W := 0xffff8000dfc003fbb600177b000
def v1311 : W := 0xffff8000d80003f336000520000
def v1312 : W := 0xffff8000f80003f336000000000
def v1313 : W := 0xffff8000ffc00262a6000252000
def v1314 : W := 0xffff8000ffc003f3b6000772000
def v1315 : W := 0xffff8000ffc003fbb600125b000
def v1316 : W := 0xffff800727c0026a26001889000
def v1317 : W := 0xffff8007200003f336000880000
def v1318 : W := 0xffff800707c003fbb6001ffb000
def v1319 : W := 0xffff800727c003fbb6001adb000
def v1320 : W := 0xffff800727c003fb36001da9000
def v1321 : W := 0xffff8007c00003f336000500000
def v1322 : W := 0xffff8007ffc00028a400125a000
def v1323 : W := 0xffff8007f83fe3f336000da06a8
def v1324 : W := 0xffff8007e7c003fbb6001f99000
def v1325 : W := 0xffff8007f9c003fbb6001ffb000
def v1326 : W := 0xffff8007ffc001b9b400177a000
def v1327 : W := 0xffff8007ffc001abb600175b000
def v1328 : W := 0xffff8007ffc001a9b4001ffb000
def v1329 : W := 0xffff8007ffc0026bb6001adb000
def v1330 : W := 0xffff8007ffc0026aa6001ffb000
def v1331 : W := 0xffff8007c7c003fbb600175b000
def v1332 : W := 0xffff83c039c1e3f33e0a8046054
def v1333 : W := 0xffff8038000003f777206000000
def v1334 : W := 0xffff8007ffc003fb36001da9000
def v1335 : W := 0xffff8007ffc003f3b6000ff2000
def v1336 : W := 0xffff8007ffc003ebb6001fdb000
def v1337 : W := 0xffff8007ffc003faa6001ffb000
def v1338 : W := 0xffff8007ffc003f9b4001ffa000
def v1339 : W := 0xffff8007ffc003fbb6001adb000
def v1340 : W := 0xffff8007ffc003fbb600175a000
def v1341 : W := 0xffff8038000003f73f08a000000
def v1342 : W := 0xffff8038000003f37e2ac000000
def v1343 : W := 0xffff8338000003f33e088000000
def v1344 : W := 0xffff803ff80003f77f2aeda0000
def v1345 : W := 0xffff8300000003f33e8c8000000
def v1346 : W := 0xffff83c0000003f33e0a8000000
def v1347 : W := 0xffff83c0000003f336850000000
def v1348 : W := 0xffff833827c19ff33e088004044
def v1349 : W := 0xffff83c03801e3f3368508a0428
def v1350 : W := 0xffff8fc0000003f37effc000000
def v1351 : W := 0xffff8cc0000003f376224000000
def v1352 : W := 0xffff8c00000003f376704000000
def v1353 : W := 0xffff83f8000003f77fafe000000
def v1354 : W := 0xffff83c7f801e3f33e8f8da0428
def v1355 : W := 0xffff8cc0000003f336510000000
def v1356 : W := 0xffff8c38000003f376204000000
def v1357 : W := 0xffff8cc7f80663f376734da0288
def v1358 : W := 0xffff8cc0d80663f336510520288
def v1359 : W := 0xffff8fc0000003f336000000000
def v1360 : W := 0xffff8cf8000003f77f7be000000
def v1361 : W := 0xffff8ff8000003f37eafc000000
def v1362 : W := 0xffff8ff8000002626e2ac000000
def v1363 : W := 0xffff8ff8000001a17c2ac000000
def v1364 : W := 0xffff8fc0f807e3f336000000000
def v1365 : W := 0xffff8ff8000003f37e7bc000000
def v1366 : W := 0xffff8ff839c1e3f37e2ac8e7054
def v1367 : W := 0xffff8ff8000003f77f2ae000000
def v1368 : W := 0xfffff000000003f336d50000000
def v1369 : W := 0xffff8ffff807e3f37e2acda0000
def v1370 : W := 0xffff8007ffc0027aa6001afb000
def v1371 : W := 0xfffffc3839c003f7777068e3000
def v1372 : W := 0xfffff300000003f336840000000
def v1373 : W := 0xfffff007f83803f737d52da06a8
def v1374 : W := 0xfffff000000003f737842000000
def v1375 : W := 0xfffff007003803f336d50da06a8
def v1376 : W := 0xfffff038000003f77fffe000000
def v1377 : W := 0xfffff038000003f737002000000
def v1378 : W := 0xfffff338000002662f8ca000000
def v1379 : W := 0xfffff307203983f336840880420
def v1380 : W := 0xfffff338000003f77faee000000
def v1381 : W := 0xfffff338000003f73fdda000000
def v1382 : W := 0xfffffc07c03e03f336500500280
def v1383 : W := 0xfffff3c0000003f73fdfa000000
def v1384 : W := 0xfffff33ff83983f73f8cada0420
def v1385 : W := 0xfffff33839c183f73f8ca8e7464
def v1386 : W := 0xfffffc00000003f336500000000
def v1387 : W := 0xfffff3f8000003f73f8fa000000
def v1388 : W := 0xfffffc38000003f777f56000000
def v1389 : W := 0xfffffc38000001a575706000000
def v1390 : W := 0xfffffc38003e1ff777706000b83
def v1391 : W := 0xfffffc38000003f77f7ae000000
def v1392 : W := 0xffffffc0000003f33edf8000000
def v1393 : W := 0xfffffcf8000003f777736000000
def v1394 : W := 0xfffffcc0000003f777f76000000
def v1395 : W := 0xfffffc3ff83e03f777706da0280
def v1396 : W := 0xffffff38000003f77ffce000000
def v1397 : W := 0xffffffc0000003f77fffe000000
def v1398 : W := 0xffffffc0000003f737d52000000
def v1399 : W := 0xffffffc0000003f376f74000000
def v1400 : W := 0xffffffc7f83fe3f737d52da06a8
def v1401 : W := 0xffffffc7f83fe3f376f74da06a8
def v1402 : W := 0xffffffc7f83fe3f33edf8da06a8
def v1403 : W := 0xfffffff8000000246d2ae000000
def v1404 : W := 0xfffffff8000001b57d7be000000
def v1405 : W := 0xfffffff8000001a77f7ae000000
def v1406 : W := 0xfffffff8000001a57dffe000000
def v1407 : W := 0xfffffff8000002666fffe000000
def v1408 : W := 0xfffffff8000603f77fffe000382
def v1409 : W := 0xfffffff8000003f77fffe520000
def v1410 : W := 0xfffffff8000003f73fdda000000
def v1411 : W := 0xfffffff8000003f37effc000000
def v1412 : W := 0xfffffff8000003d75bfde000000
def v1413 : W := 0xfffffff8000002766fafe000000
def v1414 : W := 0xfffffff8000003e77ffee000000
def v1415 : W := 0xfffffff8000003f66fffe000000
def v1416 : W := 0xfffffff8000003f57dffe000000
def v1417 : W := 0xfffffff8000003f77faee000000
def v1418 : W := 0xfffffff8000003f77f7ae000000
def v1419 : W := 0xfffffff8000003f777f56000000
def v1420 : W := 0xfffffff8000003f77fffe500280
def v1421 : W := 0xfffffff800001ff77fffe004156
def v1422 : W := 0xfffffff8000003f77fffe8a0428
def v1423 : W := 0xfffffff8000003f77fffe881420
def v1424 : W := 0xfffffff8000003f77fffe520288
def v1425 : W := 0xfffffff800001ff77fffe000903
def v1426 : W := 0xfffffff8000003f77fffe8a1000
def v1427 : W := 0xfffffff800019ff77fffe004044
def v1428 : W := 0xfffffff8000183f77fffe004464
def v1429 : W := 0xfffffff800001ff77fffe004845
def v1430 : W := 0xfffffff80001e3f77fffe004054
def v1431 : W := 0xfffffff80001e3f77fffe000428
def v1432 : W := 0xfffffff8003e03f77fffe000280
def v1433 : W := 0xfffffff8003803f77fffe0006a8
def v1434 : W := 0xfffffff8000663f77fffe000288
def v1435 : W := 0xfffffff8000663f77fffe000112
def v1436 : W := 0xfffffff800061ff77fffe000102
def v1437 : W := 0xfffffff80007e3f77fffe000000
def v1438 : W := 0xfffffff800381ff77fffe000801
def v1439 : W := 0xfffffff8003803f77fffe000c21
def v1440 : W := 0xfffffff8003803f77fffe000a81
def v1441 : W := 0xfffffff8003983f77fffe000420
def v1442 : W := 0xfffffff8003ffff77fffe000fab
def v1443 : W := 0xfffffff8003ffe666faee004d77
def v1444 : W := 0xfffffff8003ffda57d7ae004bd7
def v1445 : W := 0xfffffff8003ffff77fffe0047fe
def v1446 : W := 0xfffffff801c003f77fffe005044
def v1447 : W := 0xfffffff8003ffff77fffe004eed
def v1448 : W := 0xfffffff8000002677faee000000
def v1449 : W := 0xfffff000000003f737502000000
def v1450 : W := 0xfffffff827c003f77fffe000000
def v1451 : W := 0xfffffff8200183f77fffe000000
def v1452 : W := 0xfffffff8180003f77fffe062000
def v1453 : W := 0xfffffff806001ff77fffe000000
def v1454 : W := 0xfffffff801c003f77fffe046054
def v1455 : W := 0xfffffff807c01ff77fffe004044
def v1456 : W := 0xfffffff8180063f77fffe042010
def v1457 : W := 0xfffffff8180063f77fffe020008
def v1458 : W := 0xfffffff821c183f77fffe004044
def v1459 : W := 0xfffffff821c003f77fffe881000
def v1460 : W := 0xfffffff8200183f77fffe880420
def v1461 : W := 0xfffffff821f99ff77fffe885c65
def v1462 : W := 0xfffffff83801e3f77fffe000000
def v1463 : W := 0xfffffff827c7fff77fffe004156
def v1464 : W := 0xfffffff827c19ff77fffe885464
def v1465 : W := 0xfffffff8380003f77fffe8a0000
def v1466 : W := 0xfffffff827f99ff77fffe004c65
def v1467 : W := 0xfffffff839c003f77fffe042000
def v1468 : W := 0xfffffff8383fe3f77fffe8a06a8
def v1469 : W := 0xfffffff8d80663f77fffe000000
def v1470 : W := 0xfffffff839c1e3f77fffe8e7054
def v1471 : W := 0xfffffff839c1e2666faee8c7474
def v1472 : W := 0xfffffff839c1e3f77fffe8a546c
def v1473 : W := 0xfffffff839c1e3f77fffe8e647c
def v1474 : W := 0xfffffff839c1e3f77fffe8e3428
def v1475 : W := 0xfffffff8c00603f77fffe000000
def v1476 : W := 0xfffffff83fc1fff77fffe046054
def v1477 : W := 0xfffffff839c7fff77fffe046156
def v1478 : W := 0xfffffff8d80003f77fffe520000
def v1479 : W := 0xfffffff8c00603f77fffe500280
def v1480 : W := 0xfffffff8f807e3f77fffe8a0428
def v1481 : W := 0xfffffff8f80003f77fffe000000
def v1482 : W := 0xfffffff8d83fe3f77fffe5206a8
def v1483 : W := 0xfffffff8f807e3f77fffe520288
def v1484 : W := 0xfffffff8f83fe3f77fffe0006a8
def v1485 : W := 0xfffffff8f807e3f77fffeda06a8
def v1486 : W := 0xfffffff8ffc7fff77fffe004044
def v1487 : W := 0xfffffff8f9c7e3f77fffe046054
def v1488 : W := 0xfffffff839c1e1a57d7ae046054
def v1489 : W := 0xfffffffff80663f77fffeda0288
def v1490 : W := 0xffffffff3839e3f77fffe8a0428
def v1491 : W := 0xffffffff003803f77fffe500280
def v1492 : W := 0xffffffff003803f77fffe000000
def v1493 : W := 0xffffffff003803f77fffe880420
def v1494 : W := 0xffffffff200003f77fffe880000
def v1495 : W := 0xffffffff003fe3f77fffeda06a8
def v1496 : W := 0xffffffff203fe3f77fffe8806a8
def v1497 : W := 0xffffffff203983f77fffeda06a8
def v1498 : W := 0xffffffff27f99ff77fffe884464
def v1499 : W := 0xffffffff21f983f77fffe885464
def v1500 : W := 0xffffffffc03fe3f77fffe5006a8
def v1501 : W := 0xffffffffc00003f77fffe500000
def v1502 : W := 0xffffffff3839e3f77fffeda06a8
def v1503 : W := 0xffffffffc03e03f77fffeda06a8
def v1504 : W := 0xffffffffe03f83f77fffed806a0
def v1505 : W := 0xffffffffd83e63f77fffeda06a8
def v1506 : W := 0xffffffffd83e63f77fffe520288
def v1507 : W := 0xfffffffff801e3f77fffeda0428
def v1508 : W := 0xfffffffff83fe3f777f56da06a8
def v1509 : W := 0xfffffffff83983f77fffeda0420
def v1510 : W := 0xfffffffff83803f77fffeda06a8
def v1511 : W := 0xfffffffff807e3f77fffeda0000
def v1512 : W := 0xfffffffff83fe1a57d7ae500280
def v1513 : W := 0xfffffffff83e03f77fffeda0280
def v1514 : W := 0xfffffffff83fe3f57dffeda06a8
def v1515 : W := 0xfffffffff83fe3f37effcda06a8
def v1516 : W := 0xfffffffff83fe3f73fddada06a8
def v1517 : W := 0xfffffffff83fe3f66fffeda06a8
def v1518 : W := 0xfffffffff83ffff77fffeda4eed
def v1519 : W := 0xfffffffff83ffff77fffeda47fe
def v1520 : W := 0xfffffffff83ffff77fffeda0fab
def v1521 : W := 0xfffffffff9ffe3f77fffede36a8
def v1522 : W := 0xfffffffff9ffe3f77fffeda56ec
def v1523 : W := 0xfffffffff9c003f77fffede3000
def v1524 : W := 0xfffffffffffffff77fffeda46ec
def v1525 : W := 0xfffffffff9ffe3f77fffede66fc
def v1526 : W := 0xffffffff000003f77fffeda0000
def v1527 : W := 0xffff8007ffc7e3fbb6001ffb000
def v1528 : W := 0xffff8007ffc003fbb6851ffb000
def v1529 : W := 0xffff8007ffc003fbb6511ffb288
def v1530 : W := 0xffff8007ffc003fbb6511ffb000
def v1531 : W := 0xffff8007ffc003fbb6841ffb420
def v1532 : W := 0xffff8007ffc003fbb6851ffb428
def v1533 : W := 0xffff8007ffc1e3fbb6001ffb428
def v1534 : W := 0xffff8007ffc663fbb6001ffb288
def v1535 : W := 0xffff8007ffc663fbb6001ffb112
def v1536 : W := 0xffff8007fff803fbb6001ffbc21
def v1537 : W := 0xffff8007fff803fbb6001ffb6a8
def v1538 : W := 0xffff8007fff983fbb6001ffb420
def v1539 : W := 0xffff8307ffc183fbb6841ffb420
def v1540 : W := 0xffff80c7ffc063fbb6011ffb008
def v1541 : W := 0xffff80c7ffc003fbb6031ffb000
def v1542 : W := 0xffff803fffc01ffbb6001ffb000
def v1543 : W := 0xffff8307ffc183fbb6001ffb000
def v1544 : W := 0xffff80c7ffc063fbb6021ffb010
def v1545 : W := 0xffff83c7ffc1e3fbb6001ffb000
def v1546 : W := 0xffff83c7ffc003fbb6851ffb000
def v1547 : W := 0xffff8c07ffc603fbb6501ffb280
def v1548 : W := 0xffff8c07ffc603fbb6001ffb000
def v1549 : W := 0xffff8cc7ffc663fbb6001ffb000
def v1550 : W := 0xffff8cc7ffc003fbb6511ffb000
def v1551 : W := 0xffff8fc7ffc7e3fbb6511ffb288
def v1552 : W := 0xffff8cc7ffffe3fbb6511ffb6a8
def v1553 : W := 0xffff8fc7ffc003fbb6001ffb000
def v1554 : W := 0xffff8fc7ffffe3fbb6001ffb6a8
def v1555 : W := 0xffff8fc7ffc7e3fbb6d51ffb6a8
def v1556 : W := 0xffff8fc7ffc7e3fbb6851ffb428
def v1557 : W := 0xfffff007fff803fbb6501ffb280
def v1558 : W := 0xfffff007fff803fbb6001ffb000
def v1559 : W := 0xfffff007ffc003fbb6d51ffb000
def v1560 : W := 0xfffff007fff803fbb6841ffb420
def v1561 : W := 0xfffff007ffffe3fbb6d51ffb6a8
def v1562 : W := 0xfffff307ffc003fbb6841ffb000
def v1563 : W := 0xfffffc07fffe03fbb6d51ffb6a8
def v1564 : W := 0xfffff3c7fff9e3fbb6d51ffb6a8
def v1565 : W := 0xfffff307ffffe3fbb6841ffb6a8
def v1566 : W := 0xfffff307fff983fbb6d51ffb6a8
def v1567 : W := 0xfffff3c7fff9e3fbb6851ffb428
def v1568 : W := 0xfffffcc7fffe63fbb6511ffb288
def v1569 : W := 0xfffffc07ffffe3fbb6501ffb6a8
def v1570 : W := 0xffffff07ffff83fbb6d41ffb6a0
def v1571 : W := 0xfffffcc7fffe63fbb6d51ffb6a8
def v1572 : W := 0xffff8007ffc003fbb6501ffb280
def v1573 : W := 0xffffffc007c003fbb6d5125b000
def v1574 : W := 0xffffffc0ffc7e3f3b6d50252000
def v1575 : W := 0xffffffc727f983fb36d51889420
def v1576 : W := 0xffffffc7ffc663fbb6d51ffb288
def v1577 : W := 0xffffffc7fff983fbb6d51ffb420
def v1578 : W := 0xffffffc7fff803fbb6d51ffb6a8
def v1579 : W := 0xffffffc7ffc7e3fbb6d51ffb000
def v1580 : W := 0xffffffc7fffe03fbb6d51ffb280
def v1581 : W := 0xffffffc7ffffe3f9b4d51ffa6a8
def v1582 : W := 0xffffffc7ffffe3f3b6d50ff26a8
def v1583 : W := 0xffffffc7ffffe3fb36d51da96a8
def v1584 : W := 0xffffffc7ffffe3faa6d51ffb6a8
def v1585 : W := 0xfc007fc7f83fe3d202d50da16a8
def v1586 : W := 0xfc007fc7f83fe3d202d50da06a8
def v1587 : W := 0xfc007fc7f83fe3d110d50da06a8
def v1588 : W := 0xfc007fc7ffffffd080d50ff67fe
def v1589 : W := 0xfc007fc7ffffffd800d51dadeed
def v1590 : W := 0xfc007ffffe3fffd000d50da06a8
def v1591 : W := 0xfc007ffff83fffd441f56da0fab
def v1592 : W := 0xfc03ffc7f9ffe3d20add8da56ec
def v1593 : W := 0xffc3ffc7f83fe3d202d50da06a8
def v1594 : W := 0xffc07fc7f83fe3d312d50da06a8
def v1595 : W := 0xfc03ffffffffffd008dd8da46ec
def v1596 : W := 0xe3fc7c3fc63e1d9dd1707738b83
def v1597 : W := 0xe3fc7c3fc63e1d9dd1717738b8b
def v1598 : W := 0xe3fc7c3fc63e1d9dd1717718b83
def v1599 : W := 0xe3fc7cffc63e1d8dd1737718b83
def v1600 : W := 0xe3fc7c3fde3e7d8dd170775ab93
def v1601 : W := 0xe3fc7c3fde3e7d8dd1707738b8b
def v1602 : W := 0xe3fc7c3ffe3ffd8dd1707718b83
def v1603 : W := 0xe3fc7fffc63ffd8dd1707718b83
def v1604 : W := 0xe3fc7cffc63e7d8dd1727718b93
def v1605 : W := 0xe3fc7cffc63e7d8dd1717718b8b
def v1606 : W := 0xeffc7c3fde3e1d9dd1707738b83
def v1607 : W := 0xeffc7cffde3e7d8dd1707718b83
def v1608 : W := 0xeffc7cffc63e1d9dd1717718b83
def v1609 : W := 0xf3fc7f3fe63f9d8dd1707718b83
def v1610 : W := 0xd3c3f33f27f99e5e0b8db88dc65
def v1611 : W := 0xfffc7fffc63e1d8dd1707718b83
def v1612 : W := 0xfffc7c3ffe3e1d8dd1707718b83
def v1613 : W := 0xd3c3f33f27f99e5e0b8cb8adc65
def v1614 : W := 0xfffc7ffffe3ffd9dd1717738b8b
def v1615 : W := 0xd3c3f3ff27f9fe4e0b8eb88dc75
def v1616 : W := 0xd3c3f33ffffffe4e0b8cb88dc65
def v1617 : W := 0xd3c3f33f3ff9fe4e0b8cb8adc6d
def v1618 : W := 0xd3c3f33f27f99e5e0b8db8adc6d
def v1619 : W := 0xd3c3f3ff27f9fe4e0b8db88dc6d
def v1620 : W := 0xd3c3f3ff27f99e4e0b8fb88dc65
def v1621 : W := 0xdfc3f33f3ff99e5e0b8cb8adc65
def v1622 : W := 0xdc0073c73839e250008508a0428
def v1623 : W := 0xd3c3ffff27fffe4e0b8cb88dc65
def v1624 : W := 0xdfc3f3ff3ff9fe4e0b8cb88dc65
def v1625 : W := 0xdfc3f3ff27f99e5e0b8db88dc65
def v1626 : W := 0xf3c3ff3fe7ff9e4e0b8cb88dc65
def v1627 : W := 0xffc3ffff27f99e4e0b8cb88dc65
def v1628 : W := 0xffc3f33ffff99e4e0b8cb88dc65
def v1629 : W := 0xffc3fffffffffe5e0b8db8adc6d
def v1630 : W := 0xc3c07007003803df13d53da9ea9
def v1631 : W := 0xfc3ffffffffffc20ec2ac256156
def v1632 : W := 0xfc007fc0d80663d000d50520288
def v1633 : W := 0x24202840881420
def v1634 : W := 0x19000510520288
def v1635 : W := 0x18110500500280
def v1636 : W := 0x19110510000000
def v1637 : W := 0x19110000520000
def v1638 : W := 0x252020008a1000
def v1639 : W := 0x250008508a0428
def v1640 : W := 0x25202850000000
def v1641 : W := 0x3fe000000000006a8
def v1642 : W := 0x3801e000000008a0428
def v1643 : W := 0x27c19c0000000004044
def v1644 : W := 0x39c1e00000000046054
def v1645 : W := 0xf807e00000000000000
def v1646 : W := 0xd806600000000520288
def v1647 : W := 0xd806600080000252112
def v1648 : W := 0x70038000800001889c21
def v1649 : W := 0x70038000000000da06a8
def v1650 : W := 0x72039800000000880420
def v1651 : W := 0x7fffffc0800001dadeed
def v1652 : W := 0x7fffffc0080000ff67fe
def v1653 : W := 0xcc00000000040734000000
def v1654 : W := 0x3806001c0000000000000
def v1655 : W := 0x3c000000000088f8000000
def v1656 : W := 0x3c00001e00000850000428
def v1657 : W := 0xc3800061c0040204000102
def v1658 : W := 0xff800000000482ac000000
def v1659 : W := 0xcc00006600040224000112
def v1660 : W := 0xcc00006600000510000288
def v1661 : W := 0xfc00007e00000000000000
def v1662 : W := 0x70000000000401d52000000
def v1663 : W := 0x703800381c0401002000801
def v1664 : W := 0x70000038000401502000a81
def v1665 : W := 0x70000038000000d500006a8
def v1666 : W := 0x70000038000401842000c21
def v1667 : W := 0x733800000004098ca000000
def v1668 : W := 0x73000039800000840000420
def v1669 : W := 0x7c00003e000000500000280
def v1670 : W := 0x7fc00000000000d50000000
def v1671 : W := 0x7ff8003ffc0441f56000fab
def v1672 : W := 0x3800001c000020a088005044
def v1673 : W := 0x3800001c000202c0a8046054
def v1674 : W := 0x3c000000000001d0204210102
def v1675 : W := 0x3803807c01c0008088004044
def v1676 : W := 0x3c000000000020e4224252112
def v1677 : W := 0x3c003806001c00c0204210102
def v1678 : W := 0x3c000000000000d11003008801
def v1679 : W := 0x3f8ff807c7fc20ec2ac256156
def v1680 : W := 0x3f8038ffc7fc20ec2ac256156
def v1681 : W := 0x3c0003806001c0c01003008801
def v1682 : W := 0x3c000000000000e03003009801
def v1683 : W := 0x3c3f33807f99c0e0b8cb00dc65
def v1684 : W := 0x3c3803f27f99c0e0b08b88dc65
def v1685 : W := 0x3fc7c38063e1c0dd1707218b83
def v1686 : W := 0x10038300000002420a8c8000000
def v1687 : W := 0x100003002001824000840880420
def v1688 : W := 0xc0000c01800601000010020008
def v1689 : W := 0x100003002001800000000000000
def v1690 : W := 0x1003830021c1800008088004044
def v1691 : W := 0xc0000c00000003024030000000
def v1692 : W := 0x100383380000000008088000000
def v1693 : W := 0x10038ff827c7fc00482ac004156
def v1694 : W := 0x1003833827c19e420a8c8885464
def v1695 : W := 0x13c3833827c19c0e0b08b00d845
def v1696 : W := 0x1003f33827f99c04098ca004c65
def v1697 : W := 0x1003f33821f99e460b8ca885c65
def v1698 : W := 0x103f833827c19c20ec2ac256156
def v1699 : W := 0x1c00000038000250000008a0000
def v1700 : W := 0x13c3833827c19e4e0b8cb88dc65
def v1701 : W := 0x1c0003c03801e00000000000000
def v1702 : W := 0x1c0003c00000025000850000000
def v1703 : W := 0x1c0383c0000000202c0a8000000
def v1704 : W := 0x1c0383c039c1e2722e0a88e7054
def v1705 : W := 0x1c3f83f83fc1fc20ec2ac256156
def v1706 : W := 0x1c038ff839c7fc206c2ac046156
def v1707 : W := 0x1c0383f83fc1fc202c0a8046054
def v1708 : W := 0x1c03fff8000002766fffe000000
def v1709 : W := 0x203c0000c600000080000210000
def v1710 : W := 0x20000c00c006000000000000000
def v1711 : W := 0x203c0000c000018190000710000
def v1712 : W := 0x20000c00c006018000500500280
def v1713 : W := 0x203c0c00c0060000c0204210102
def v1714 : W := 0x23fc0c38c6061c0dd1207218903
def v1715 : W := 0x203c0c38c6061d81d0704710382
def v1716 : W := 0x203c7c38c03e1d85d1706710b83
def v1717 : W := 0x203c0c38ffc7fc00c0204256156
def v1718 : W := 0x203f8c38c7c61c20ec2ac256156
def v1719 : W := 0x203c7c38c63e1c04c1706210b83
def v1720 : W := 0x2c000cc0d806600000000000000
def v1721 : W := 0x2c000000d800019000000520000
def v1722 : W := 0x23fc0c38c6061d8dd1707718b83
def v1723 : W := 0x2c000cc00000019000510000000
def v1724 : W := 0x2c3c0000d8000020a4000252000
def v1725 : W := 0x2c3c0cc00000002064224000000
def v1726 : W := 0x2c3c0cc0c00601b1f4734710382
def v1727 : W := 0x2c3c0cc0d80001b1f4734772000
def v1728 : W := 0x2c3c0cc0d80661b0e473477239a
def v1729 : W := 0x2c3c0cc0d80661b1f4224772112
def v1730 : W := 0x2c3c0cc0ffc7fc20e4224256156
def v1731 : W := 0x2c3c0cc0d80661b1f4734252112
def v1732 : W := 0x2c3c7ff8000001b57dffe000000
def v1733 : W := 0x2c3f8cf8dfc67c20ec2ac256156
def v1734 : W := 0x3c000000f800000000000000000
def v1735 : W := 0x3c000fc00000000000000000000
def v1736 : W := 0x2c3c0cf8de067c20e4224252112
def v1737 : W := 0x3c3f8038ffc01c20ec2ac256156
def v1738 : W := 0x3c3f8000ffc7fc20a4000256156
def v1739 : W := 0x3c3f83c0ffc1e020ac0a8256054
def v1740 : W := 0x3c3f8338ffc19c20ac088256044
def v1741 : W := 0x3c3f8fc0f9c7e020ec2ac256156
def v1742 : W := 0x3c3f8fc0000003f37effc000000
def v1743 : W := 0x3c3f8ff8000002726eafc000000
def v1744 : W := 0x3c3f8ff8000001b17c7bc000000
def v1745 : W := 0x3c3f8ff8c6061c20ec2ac210102
def v1746 : W := 0x3c3f8ff807c01c20ec2ac256156
def v1747 : W := 0x3c3f8ff8d8066020ec2ac252112
def v1748 : W := 0x3c3f8ff8ffc7fdb0ec7bc7763de
def v1749 : W := 0x3c3f8ff8ffc7fdb1fc7bc256156
def v1750 : W := 0x3c3f8ff8ffc7fdb1fc2ac776156
def v1751 : W := 0x3c3f8ff8ffc7fe72ee2acaf7156
def v1752 : W := 0x3c3f8ff8ffc7fe70ecafcaf657e
def v1753 : W := 0x3c3f8ff8ffc7fe72eeafc256156
def v1754 : W := 0x3c3f8ffffffffc20ec2acff67fe
def v1755 : W := 0x3c3ffff8000000246dffe000000
def v1756 : W := 0x3c3ffff8fffffc20ecffc2567fe
def v1757 : W := 0xc00070070038000000000000000
def v1758 : W := 0xc0000007000003d000000da0000
def v1759 : W := 0xc0007000000003d000d50000000
def v1760 : W := 0xc00070070038024000840880420
def v1761 : W := 0xc00070070038018000500500280
def v1762 : W := 0xc3c000070000018910001508000
def v1763 : W := 0xc3c000070000024a02001889000
def v1764 : W := 0xc3c000070600000800001008000
def v1765 : W := 0xc3c070000000024603842000000
def v1766 : W := 0xc3c070070038000c01003008801
def v1767 : W := 0xc3c07007000003df13d53da9000
def v1768 : W := 0xc3c07007003803dd11d53da8ea9
def v1769 : W := 0xc3c07007003803cf13d43d89ea1
def v1770 : W := 0xc3c07007003803df13d53508a81
def v1771 : W := 0xc3c07007003803df13503da9a81
def v1772 : W := 0xc3c07007003803de03d53da9ea9
def v1773 : W := 0xc3c07007003803df13843da9c21
def v1774 : W := 0xc3c0700727f99e4e0384388dc65
def v1775 : W := 0xc3c07007003803df13d53889c21
def v1776 : W := 0xc3c0703f06381e4e03843889c21
def v1777 : W := 0xc3c0703f27f99c0c0100388dc65
def v1778 : W := 0xc3c07ff8000003d75bffe000000
def v1779 : W := 0xd00073000000024000840000000
def v1780 : W := 0xd00000072000024000000880000
def v1781 : W := 0xd003f33f27f99e40088c8884464
def v1782 : W := 0xd0007307203983d000d50da06a8
def v1783 : W := 0xd003f30721f982420a8c8885464
def v1784 : W := 0xd3c0733f26399e4c01843888c21
def v1785 : W := 0xd3c073072039824e03843889c21
def v1786 : W := 0xd3c3833f27c19e4a0a08988d044
def v1787 : W := 0xd3c3800727f99e4a0200188dc65
def v1788 : W := 0xd3c3830727c1824a0a8c988d464
def v1789 : W := 0xd3c3803f27c01e4e0b08b88d845
def v1790 : W := 0xd3c3f30721f9824e0b8cb88dc65
def v1791 : W := 0xd3c3f33807c01e4e0b8cb00d845
def v1792 : W := 0xd3c3f338000003d71bdda000000
def v1793 : W := 0xd3c3f33f27f99fdf1b8cbdadc65
def v1794 : W := 0xd3c3f33f27f99fcf1bdcbd8dee5
def v1795 : W := 0xd3c3f33f27f99fde0bddbdadeed
def v1796 : W := 0xd3c3f33f27f99fdf1bddb88dc65
def v1797 : W := 0xd3c3fff8000002464bffe000000
def v1798 : W := 0xd3c3f33ffffffe4e0b8cbdadeed
def v1799 : W := 0xd3c3ffff27fffe4e0bddb88deed
def v1800 : W := 0xdfc3f3c0000003f73fdfa000000
def v1801 : W := 0xdc0073c73839e3d000d50da06a8
def v1802 : W := 0xdfc3f3f8000002762f8fa000000
def v1803 : W := 0xe0000007c000018000000500000
def v1804 : W := 0xe0007c07c03e03d000d50da06a8
def v1805 : W := 0xe03c7c07c03e0181d0704710382
def v1806 : W := 0xe3c07c07c03e018d11503508a81
def v1807 : W := 0xe3fc0007c60003db92001fb9000
def v1808 : W := 0xe3fc0c3fc6061d89d0205718102
def v1809 : W := 0xe3fc003fc6001d8dd1207718903
def v1810 : W := 0xe3fc0c07c6060189d0705718382
def v1811 : W := 0xe3fc7007c638018d91503718a81
def v1812 : W := 0xe3fc7c07c03e018dd1707718b83
def v1813 : W := 0xd3c3f33f0038024e0b8cb889c21
def v1814 : W := 0xe3fc7c3fc63e1fcfd3f47f99fa3
def v1815 : W := 0xe3fc7c3fc63e1fdfd3707fb9b83
def v1816 : W := 0xe3fc7fffc63ffd8dd1f57718fab
def v1817 : W := 0xeffc0007d80003fbb6001ffb000
def v1818 : W := 0xeffc0007de0001b9b400177a000
def v1819 : W := 0xe3fc7c3fc63e1fddd1f57fb8fab
def v1820 : W := 0xf3fc7f3fe63f9fcdd1f47f98fa3
def v1821 : W := 0xf3c3ff3fe7ff9fce0bdcbd8dee5
def v1822 : W := 0xf0007f07e03f83c000d40d806a0
def v1823 : W := 0xfc03ffc7f9ffe3f02cdf8de66fc
def v1824 : W := 0xfc03ffc0000003f22edf8000000
def v1825 : W := 0xfc3c7fc7f83fe3d1d0f54fb07aa
def v1826 : W := 0xfc3c7fc0000003f174f74000000
def v1827 : W := 0xfc3c7fc7f83fe3f0e4f74ff27ba
def v1828 : W := 0xfc3c7ffffe3fffd0c0f54fb07aa
def v1829 : W := 0xfc3ffff8ffc7fff0ecffc256156
def v1830 : W := 0xfc3f8fffffc7fff0ec2acff6156
def v1831 : W := 0xfc3ffff8000003f06cffc000000
def v1832 : W := 0xffc07fc0000003d713d52000000
def v1833 : W := 0xffc00007f80003db12001da9000
def v1834 : W := 0xffc07ffffe3fffdc01d53da8ea9
def v1835 : W := 0xffc07fc7f83fe3dd11d53da8ea9
def v1836 : W := 0xffc07fc7f83fe3de03d53da9ea9
def v1837 : W := 0xffc3f33ffff99fde0b8cbdadc65
def v1838 : W := 0xfc3c0007f80003f1b4000ff2000
def v1839 : W := 0xffc3ffff27f99fde0bddb88dc65
def v1840 : W := 0xffc3fff8000003d60bdda000000
def v1841 : W := 0xfffc0007fe0003d990001fb8000
def v1842 : W := 0xfffc7c3ffe3e1fddd1707fb8b83
def v1843 : W := 0xffff803fffc01ffbfe2adfff156
def v1844 : W := 0xffff803fffc01fffbf08bfff845
def v1845 : W := 0xffff833fffc19ffbbe089fff044
def v1846 : W := 0xffff83c7ffc1e3fbbe0a9fff054
def v1847 : W := 0xffffff3fffff9ffffffcfffffe7
def v1848 : W := 0xfffffff806001ffffffff218903
def v1849 : W := 0xfffffff807c01ff7ffffe256156
def v1850 : W := 0xfffffff807c01fff7ffff00d845
def v1851 : W := 0xfffffff8c6061ff7ffffe210102
def v1852 : W := 0xfffffff8c00603f7ffffe710382
def v1853 : W := 0xfffffff8d80003f7ffffe772000
def v1854 : W := 0xffffffff000003ff7ffffda9000
def v1855 : W := 0xffffffff003803ff7ffff889c21
def v1856 : W := 0xffffffff003803ff7ffff508a81
def v1857 : W := 0xffffffffc60003fffffff718000
def v1858 : W := 0xffffffffe7ff9fffffffff9dfe7
def v1859 : W := 0xfffffffffff99fffffffffffc65
def v1860 : W := 0xffffffffffc7ffffffffffff156
def v1861 : W := 0xfffffffffffffffffffff75ebd7
def v1862 : W := 0xfffffffffffffffdfdfffffefff
def v1863 : W := 0xffffffffffffffeffffeffdfff7
def v1864 : W := 0xfffffffffffffffeeffffffffff
def v1865 : W := 0xffffffffffffffffffaeffffd77
def v1866 : W := 0xffffffffffffffffff7affffbd7
def v1867 : W := 0xfffffffffffffffffffffadfd77
def v1868 : W := 0xfffffff8d80663f7ffffe252112

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 108, Nat.testBit (3941132928 * 2 ^ 32 + 3934841472) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_2 : BinaryTree (List W) := (.node [v0,v6,v7] (.node [v0,v8,v9] (.node [v0,v8,v10] .nil .nil) .nil) (.node [v0,v11,v7] .nil .nil))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_2 : everyKey (rowOK 1 tree_1) tree_2 = true := by decide +kernel
theorem closed_2 : Closed 2 tree_2 := closed_next 1 (by decide) tree_2 tree_1 closed_1 ok_tree_2
def tree_3 : BinaryTree (List W) := (.node [v0,v11,v12,v3] (.node [v13,v0,v2,v3] (.node [v14,v0,v1,v3] (.node [v15,v0,v1,v2] (.node [v16,v0,v1,v17] (.node [v18,v0,v6,v3] .nil .nil) .nil) (.node [v19,v0,v1,v7] (.node [v20,v0,v1,v10] .nil .nil) .nil)) (.node [v21,v0,v1,v22] (.node [v21,v0,v1,v23] (.node [v21,v0,v1,v24] .nil .nil) .nil) (.node [v21,v0,v1,v25] .nil .nil))) (.node [v0,v8,v26,v3] (.node [v27,v0,v3,v23] (.node [v27,v0,v3,v28] (.node [v29,v0,v2,v23] .nil .nil) .nil) (.node [v0,v8,v30,v3] (.node [v0,v8,v31,v7] .nil .nil) .nil)) (.node [v0,v6,v12,v3] (.node [v0,v8,v32,v33] (.node [v0,v8,v34,v35] .nil .nil) .nil) (.node [v0,v36,v37,v3] .nil .nil)))) (.node [v0,v1,v38,v39] (.node [v0,v1,v2,v10] (.node [v0,v40,v41,v3] (.node [v0,v40,v42,v7] (.node [v0,v40,v43,v3] .nil .nil) .nil) (.node [v0,v1,v44,v3] (.node [v0,v40,v2,v7] .nil .nil) .nil)) (.node [v0,v1,v45,v39] (.node [v0,v1,v46,v7] (.node [v0,v1,v2,v9] .nil .nil) .nil) (.node [v0,v1,v7,v47] .nil .nil))) (.node [v1,v48,v3,v49] (.node [v50,v1,v2,v23] (.node [v0,v2,v51,v39] (.node [v0,v52,v2,v39] .nil .nil) .nil) (.node [v53,v1,v2,v3] .nil .nil)) (.node [v2,v54,v3,v55] (.node [v2,v54,v3,v56] (.node [v1,v48,v3,v23] .nil .nil) .nil) (.node [v2,v54,v3,v23] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4llll : BinaryTree (List W) := (.node [v57,v2,v54,v3,v4] (.node [v58,v59,v0,v2,v3] (.node [v60,v0,v40,v42,v3] (.node [v61,v16,v0,v1,v2] (.node [v62,v16,v0,v1,v2] (.node [v63,v21,v0,v1,v4] .nil .nil) .nil) (.node [v60,v19,v0,v1,v3] (.node [v64,v21,v0,v1,v4] .nil .nil) .nil)) (.node [v58,v19,v0,v1,v3] (.node [v58,v16,v0,v1,v2] (.node [v65,v0,v31,v66,v3] .nil .nil) .nil) (.node [v58,v21,v0,v1,v4] .nil .nil))) (.node [v58,v0,v40,v42,v3] (.node [v58,v0,v8,v34,v3] (.node [v58,v27,v0,v3,v4] (.node [v58,v29,v0,v2,v4] .nil .nil) .nil) (.node [v58,v0,v31,v66,v3] .nil .nil)) (.node [v58,v1,v48,v3,v4] (.node [v58,v67,v1,v2,v3] (.node [v58,v50,v1,v2,v4] .nil .nil) .nil) (.node [v58,v2,v54,v3,v4] .nil .nil)))) (.node [v68,v0,v8,v34,v3] (.node [v68,v19,v0,v1,v3] (.node [v69,v0,v8,v34,v3] (.node [v69,v27,v0,v3,v4] (.node [v70,v0,v8,v34,v3] .nil .nil) .nil) (.node [v68,v16,v0,v1,v2] (.node [v71,v21,v0,v1,v4] .nil .nil) .nil)) (.node [v68,v29,v0,v2,v4] (.node [v68,v59,v0,v2,v3] (.node [v68,v21,v0,v1,v4] .nil .nil) .nil) (.node [v68,v27,v0,v3,v4] .nil .nil))) (.node [v68,v1,v48,v3,v4] (.node [v68,v50,v1,v2,v4] (.node [v68,v0,v40,v42,v3] (.node [v68,v0,v31,v66,v3] .nil .nil) .nil) (.node [v68,v67,v1,v2,v3] .nil .nil)) (.node [v72,v59,v0,v2,v3] (.node [v73,v67,v1,v2,v3] (.node [v68,v2,v54,v3,v4] .nil .nil) .nil) (.node [v72,v0,v31,v66,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llll : everyKey (rowOK 3 tree_3) tree_4llll = true := by decide +kernel
def tree_4lllr : BinaryTree (List W) := (.node [v74,v0,v1,v75,v3] (.node [v76,v0,v1,v2,v7] (.node [v77,v78,v0,v1,v3] (.node [v79,v1,v48,v3,v4] (.node [v80,v16,v0,v1,v2] (.node [v81,v0,v40,v42,v3] .nil .nil) .nil) (.node [v82,v0,v1,v2,v3] (.node [v83,v2,v54,v3,v4] .nil .nil) .nil)) (.node [v84,v0,v1,v2,v7] (.node [v85,v0,v1,v2,v3] (.node [v86,v0,v1,v2,v3] .nil .nil) .nil) (.node [v87,v88,v1,v2,v3] .nil .nil))) (.node [v74,v89,v0,v1,v3] (.node [v90,v91,v0,v1,v3] (.node [v92,v93,v0,v1,v3] (.node [v94,v95,v0,v2,v3] .nil .nil) .nil) (.node [v74,v91,v0,v1,v3] .nil .nil)) (.node [v74,v0,v40,v2,v3] (.node [v74,v96,v0,v1,v3] (.node [v74,v78,v0,v1,v3] .nil .nil) .nil) (.node [v74,v0,v1,v97,v3] .nil .nil)))) (.node [v98,v99,v0,v2,v3] (.node [v100,v101,v0,v1,v17] (.node [v102,v27,v0,v3,v5] (.node [v103,v0,v40,v2,v3] (.node [v103,v91,v0,v1,v3] .nil .nil) .nil) (.node [v104,v0,v1,v2,v3] .nil .nil)) (.node [v105,v101,v0,v1,v2] (.node [v106,v107,v0,v1,v2] (.node [v108,v101,v0,v1,v2] .nil .nil) .nil) (.node [v109,v110,v1,v2,v3] .nil .nil))) (.node [v111,v0,v1,v2,v3] (.node [v112,v0,v1,v2,v3] (.node [v113,v2,v54,v3,v5] (.node [v114,v1,v48,v3,v5] .nil .nil) .nil) (.node [v115,v0,v1,v2,v3] .nil .nil)) (.node [v116,v0,v1,v2,v3] (.node [v117,v0,v1,v2,v3] (.node [v118,v0,v1,v2,v3] .nil .nil) .nil) (.node [v119,v0,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lllr : everyKey (rowOK 3 tree_3) tree_4lllr = true := by decide +kernel
def tree_4lll : BinaryTree (List W) := .node [v81,v19,v0,v1,v3] tree_4llll tree_4lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by
  change (_ && everyKey _ tree_4llll && everyKey _ tree_4lllr) = true
  rw [ok_tree_4llll, ok_tree_4lllr]
  decide +kernel
def tree_4llrl : BinaryTree (List W) := (.node [v120,v0,v6,v2,v3] (.node [v121,v0,v122,v3,v5] (.node [v123,v0,v1,v2,v7] (.node [v124,v0,v1,v125,v3] (.node [v126,v0,v1,v2,v3] (.node [v127,v0,v1,v2,v3] .nil .nil) .nil) (.node [v123,v0,v1,v128,v3] (.node [v124,v0,v1,v2,v129] .nil .nil) .nil)) (.node [v130,v0,v1,v2,v39] (.node [v131,v0,v1,v2,v129] (.node [v123,v0,v1,v2,v132] .nil .nil) .nil) (.node [v130,v133,v1,v2,v23] .nil .nil))) (.node [v134,v135,v0,v1,v23] (.node [v136,v0,v6,v3,v5] (.node [v18,v0,v1,v46,v3] (.node [v137,v138,v0,v2,v23] .nil .nil) .nil) (.node [v139,v21,v0,v1,v4] .nil .nil)) (.node [v134,v140,v0,v1,v4] (.node [v134,v141,v0,v1,v4] (.node [v134,v135,v0,v1,v25] .nil .nil) .nil) (.node [v120,v16,v0,v1,v2] .nil .nil)))) (.node [v101,v142,v0,v1,v3] (.node [v107,v0,v1,v2,v39] (.node [v143,v0,v1,v2,v3] (.node [v120,v0,v1,v144,v3] (.node [v120,v0,v40,v2,v3] .nil .nil) .nil) (.node [v107,v0,v1,v2,v3] (.node [v145,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v101,v146,v0,v1,v2] (.node [v147,v0,v1,v2,v3] (.node [v148,v0,v8,v3,v5] .nil .nil) .nil) (.node [v101,v149,v0,v1,v2] .nil .nil))) (.node [v101,v0,v6,v150,v3] (.node [v101,v29,v0,v2,v5] (.node [v101,v99,v0,v2,v3] (.node [v101,v21,v0,v1,v5] .nil .nil) .nil) (.node [v101,v27,v0,v3,v5] .nil .nil)) (.node [v101,v0,v1,v17,v151] (.node [v101,v0,v1,v17,v3] (.node [v101,v0,v1,v152,v3] .nil .nil) .nil) (.node [v101,v0,v1,v17,v132] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llrl : everyKey (rowOK 3 tree_3) tree_4llrl = true := by decide +kernel
def tree_4llrr : BinaryTree (List W) := (.node [v153,v29,v0,v2,v4] (.node [v101,v2,v54,v3,v5] (.node [v101,v0,v1,v2,v39] (.node [v101,v0,v1,v2,v7] (.node [v101,v0,v1,v2,v154] (.node [v101,v0,v1,v2,v151] .nil .nil) .nil) (.node [v101,v0,v1,v2,v129] (.node [v101,v0,v1,v2,v155] .nil .nil) .nil)) (.node [v101,v110,v1,v2,v3] (.node [v101,v50,v1,v2,v5] (.node [v101,v0,v1,v144,v151] .nil .nil) .nil) (.node [v101,v1,v48,v3,v5] .nil .nil))) (.node [v156,v0,v1,v2,v129] (.node [v157,v0,v1,v150,v3] (.node [v158,v0,v1,v2,v3] (.node [v159,v0,v1,v2,v160] .nil .nil) .nil) (.node [v156,v146,v0,v1,v2] .nil .nil)) (.node [v153,v21,v0,v1,v4] (.node [v153,v19,v0,v1,v3] (.node [v153,v16,v0,v1,v2] .nil .nil) .nil) (.node [v153,v59,v0,v2,v3] .nil .nil)))) (.node [v161,v0,v1,v2,v23] (.node [v153,v50,v1,v2,v4] (.node [v153,v0,v31,v66,v3] (.node [v153,v0,v8,v34,v3] (.node [v153,v27,v0,v3,v4] .nil .nil) .nil) (.node [v153,v0,v40,v42,v3] .nil .nil)) (.node [v153,v2,v54,v3,v4] (.node [v153,v1,v48,v3,v4] (.node [v153,v67,v1,v2,v3] .nil .nil) .nil) (.node [v162,v0,v1,v2,v129] .nil .nil))) (.node [v146,v0,v1,v2,v163] (.node [v164,v2,v54,v4,v5] (.node [v164,v0,v1,v2,v23] (.node [v161,v1,v48,v4,v5] .nil .nil) .nil) (.node [v165,v0,v1,v2,v129] .nil .nil)) (.node [v146,v0,v1,v2,v166] (.node [v146,v0,v1,v2,v167] (.node [v146,v0,v1,v2,v4] .nil .nil) .nil) (.node [v146,v0,v1,v2,v132] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llrr : everyKey (rowOK 3 tree_3) tree_4llrr = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := .node [v101,v0,v1,v2,v168] tree_4llrl tree_4llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by
  change (_ && everyKey _ tree_4llrl && everyKey _ tree_4llrr) = true
  rw [ok_tree_4llrl, ok_tree_4llrr]
  decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v169,v0,v1,v2,v3] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrll : BinaryTree (List W) := (.node [v170,v2,v3,v4,v171] (.node [v20,v172,v0,v3,v28] (.node [v16,v0,v1,v2,v5] (.node [v16,v0,v1,v2,v173] (.node [v16,v0,v1,v150,v2] (.node [v16,v174,v0,v1,v2] .nil .nil) .nil) (.node [v16,v0,v1,v2,v175] (.node [v16,v0,v1,v2,v176] .nil .nil) .nil)) (.node [v16,v0,v1,v2,v33] (.node [v16,v0,v1,v2,v177] (.node [v16,v0,v1,v2,v178] .nil .nil) .nil) (.node [v179,v0,v1,v2,v4] .nil .nil))) (.node [v170,v180,v181,v4,v5] (.node [v20,v0,v1,v7,v4] (.node [v20,v0,v1,v30,v3] (.node [v20,v172,v0,v3,v23] .nil .nil) .nil) (.node [v20,v0,v1,v182,v132] .nil .nil)) (.node [v170,v2,v3,v56,v183] (.node [v170,v2,v181,v4,v184] (.node [v170,v2,v181,v185,v5] .nil .nil) .nil) (.node [v170,v2,v3,v23,v183] .nil .nil)))) (.node [v89,v0,v1,v128,v3] (.node [v91,v96,v0,v1,v3] (.node [v186,v0,v1,v2,v3] (.node [v187,v0,v1,v2,v3] (.node [v170,v2,v3,v188,v5] .nil .nil) .nil) (.node [v189,v0,v1,v2,v23] (.node [v135,v0,v1,v2,v39] .nil .nil) .nil)) (.node [v91,v0,v1,v2,v7] (.node [v91,v0,v1,v125,v3] (.node [v91,v0,v40,v3,v173] .nil .nil) .nil) (.node [v91,v0,v1,v3,v190] .nil .nil))) (.node [v191,v0,v1,v3,v28] (.node [v192,v0,v1,v3,v23] (.node [v192,v59,v0,v3,v5] (.node [v89,v0,v1,v2,v7] .nil .nil) .nil) (.node [v191,v99,v0,v3,v4] .nil .nil)) (.node [v193,v194,v1,v3,v23] (.node [v193,v194,v1,v3,v49] (.node [v191,v0,v1,v3,v23] .nil .nil) .nil) (.node [v195,v0,v1,v3,v196] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrll : everyKey (rowOK 3 tree_3) tree_4lrll = true := by decide +kernel
def tree_4lrlr : BinaryTree (List W) := (.node [v19,v0,v1,v3,v33] (.node [v19,v0,v1,v197,v3] (.node [v142,v0,v1,v3,v132] (.node [v142,v0,v1,v3,v23] (.node [v198,v0,v1,v3,v4] (.node [v195,v54,v3,v4,v5] .nil .nil) .nil) (.node [v142,v0,v1,v3,v199] (.node [v142,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v19,v0,v40,v3,v5] (.node [v19,v200,v0,v3,v5] (.node [v201,v0,v1,v3,v5] .nil .nil) .nil) (.node [v19,v0,v1,v12,v3] .nil .nil))) (.node [v19,v0,v1,v3,v202] (.node [v19,v0,v1,v3,v173] (.node [v19,v0,v1,v203,v3] (.node [v19,v0,v1,v150,v3] .nil .nil) .nil) (.node [v19,v0,v1,v3,v204] .nil .nil)) (.node [v19,v0,v1,v3,v205] (.node [v19,v0,v1,v3,v206] (.node [v19,v0,v1,v3,v5] .nil .nil) .nil) (.node [v19,v0,v1,v3,v207] .nil .nil)))) (.node [v21,v0,v1,v208,v5] (.node [v209,v21,v0,v1,v4] (.node [v96,v0,v1,v42,v3] (.node [v210,v0,v1,v2,v3] (.node [v211,v0,v1,v3,v4] .nil .nil) .nil) (.node [v96,v0,v1,v2,v3] .nil .nil)) (.node [v21,v0,v212,v4,v5] (.node [v21,v213,v0,v1,v4] (.node [v21,v214,v0,v1,v5] .nil .nil) .nil) (.node [v21,v0,v1,v150,v4] .nil .nil))) (.node [v21,v0,v1,v4,v215] (.node [v21,v0,v1,v173,v4] (.node [v21,v0,v1,v216,v4] (.node [v21,v0,v1,v217,v4] .nil .nil) .nil) (.node [v21,v0,v1,v4,v5] .nil .nil)) (.node [v21,v0,v1,v218,v5] (.node [v21,v0,v1,v4,v33] (.node [v21,v0,v1,v4,v219] .nil .nil) .nil) (.node [v21,v0,v1,v220,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrlr : everyKey (rowOK 3 tree_3) tree_4lrlr = true := by decide +kernel
def tree_4lrl : BinaryTree (List W) := .node [v195,v0,v1,v3,v23] tree_4lrll tree_4lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by
  change (_ && everyKey _ tree_4lrll && everyKey _ tree_4lrlr) = true
  rw [ok_tree_4lrll, ok_tree_4lrlr]
  decide +kernel
def tree_4lrrl : BinaryTree (List W) := (.node [v99,v0,v2,v3,v4] (.node [v221,v1,v3,v222,v5] (.node [v214,v0,v1,v17,v3] (.node [v223,v0,v1,v2,v3] (.node [v224,v0,v1,v2,v4] (.node [v21,v0,v52,v4,v5] .nil .nil) .nil) (.node [v214,v0,v1,v225,v3] (.node [v226,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v221,v1,v227,v228,v5] (.node [v221,v229,v227,v4,v5] (.node [v230,v0,v1,v2,v3] .nil .nil) .nil) (.node [v221,v1,v3,v23,v231] .nil .nil))) (.node [v232,v0,v2,v3,v23] (.node [v200,v0,v2,v3,v23] (.node [v233,v0,v1,v2,v23] (.node [v138,v0,v1,v2,v39] .nil .nil) .nil) (.node [v234,v235,v2,v3,v23] .nil .nil)) (.node [v99,v0,v236,v3,v4] (.node [v237,v0,v2,v3,v4] (.node [v232,v48,v3,v4,v5] .nil .nil) .nil) (.node [v99,v0,v2,v3,v238] .nil .nil)))) (.node [v239,v0,v2,v3,v4] (.node [v59,v0,v2,v3,v240] (.node [v59,v0,v66,v3,v5] (.node [v241,v0,v2,v3,v5] (.node [v99,v0,v2,v3,v132] .nil .nil) .nil) (.node [v59,v0,v2,v3,v173] (.node [v59,v0,v150,v2,v3] .nil .nil) .nil)) (.node [v59,v0,v2,v3,v242] (.node [v59,v0,v2,v3,v5] (.node [v59,v0,v2,v3,v243] .nil .nil) .nil) (.node [v59,v0,v2,v3,v33] .nil .nil))) (.node [v29,v0,v244,v2,v4] (.node [v29,v0,v245,v4,v5] (.node [v29,v246,v0,v2,v4] (.node [v29,v247,v0,v2,v5] .nil .nil) .nil) (.node [v29,v0,v248,v2,v5] .nil .nil)) (.node [v29,v0,v2,v4,v5] (.node [v29,v0,v2,v173,v4] (.node [v29,v0,v150,v2,v4] .nil .nil) .nil) (.node [v29,v0,v2,v4,v249] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrrl : everyKey (rowOK 3 tree_3) tree_4lrrl = true := by decide +kernel
def tree_4lrrr : BinaryTree (List W) := (.node [v250,v0,v1,v2,v23] (.node [v27,v0,v251,v3,v4] (.node [v252,v0,v1,v2,v3] (.node [v29,v0,v2,v253,v5] (.node [v29,v0,v2,v254,v5] (.node [v29,v0,v2,v4,v33] .nil .nil) .nil) (.node [v29,v0,v45,v4,v5] (.node [v29,v0,v2,v132,v5] .nil .nil) .nil)) (.node [v27,v0,v255,v3,v4] (.node [v27,v0,v150,v3,v4] (.node [v247,v0,v1,v256,v3] .nil .nil) .nil) (.node [v27,v0,v34,v3,v5] .nil .nil))) (.node [v27,v0,v3,v132,v5] (.node [v27,v0,v3,v4,v257] (.node [v27,v0,v3,v4,v5] (.node [v27,v0,v3,v173,v4] .nil .nil) .nil) (.node [v27,v0,v3,v4,v33] .nil .nil)) (.node [v258,v1,v2,v259,v23] (.node [v258,v0,v1,v2,v39] (.node [v260,v0,v2,v3,v4] .nil .nil) .nil) (.node [v261,v0,v1,v2,v129] .nil .nil)))) (.node [v262,v263,v2,v3,v4] (.node [v264,v1,v2,v3,v265] (.node [v266,v1,v2,v3,v267] (.node [v268,v229,v3,v4,v5] (.node [v269,v180,v3,v4,v5] .nil .nil) .nil) (.node [v264,v0,v1,v2,v7] .nil .nil)) (.node [v270,v1,v271,v3,v5] (.node [v270,v272,v2,v3,v5] (.node [v273,v0,v3,v4,v5] .nil .nil) .nil) (.node [v274,v1,v2,v3,v275] .nil .nil))) (.node [v276,v1,v2,v3,v173] (.node [v277,v278,v2,v3,v5] (.node [v279,v280,v2,v3,v4] (.node [v281,v8,v3,v4,v5] .nil .nil) .nil) (.node [v276,v1,v282,v3,v5] .nil .nil)) (.node [v0,v283,v1,v2,v3] (.node [v0,v284,v1,v2,v3] (.node [v276,v1,v2,v3,v175] .nil .nil) .nil) (.node [v0,v285,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrrr : everyKey (rowOK 3 tree_3) tree_4lrrr = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := .node [v29,v0,v2,v4,v286] tree_4lrrl tree_4lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by
  change (_ && everyKey _ tree_4lrrl && everyKey _ tree_4lrrr) = true
  rw [ok_tree_4lrrl, ok_tree_4lrrr]
  decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v21,v0,v1,v132,v5] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v287,v16,v0,v1,v2] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rlll : BinaryTree (List W) := (.node [v0,v8,v288,v3,v23] (.node [v0,v8,v289,v3,v5] (.node [v0,v8,v150,v34,v3] (.node [v0,v8,v1,v182,v132] (.node [v0,v8,v1,v7,v4] (.node [v0,v8,v31,v12,v3] .nil .nil) .nil) (.node [v0,v8,v150,v290,v3] (.node [v0,v8,v291,v3,v5] .nil .nil) .nil)) (.node [v0,v8,v290,v3,v5] (.node [v0,v8,v292,v34,v3] (.node [v0,v8,v293,v3,v5] .nil .nil) .nil) (.node [v0,v8,v294,v3,v5] .nil .nil))) (.node [v0,v8,v295,v3,v5] (.node [v0,v8,v34,v3,v5] (.node [v0,v8,v34,v3,v173] (.node [v0,v8,v34,v251,v3] .nil .nil) .nil) (.node [v0,v8,v34,v3,v33] .nil .nil)) (.node [v0,v8,v296,v3,v4] (.node [v0,v8,v297,v3,v5] (.node [v0,v8,v298,v3,v173] .nil .nil) .nil) (.node [v0,v8,v299,v3,v4] .nil .nil)))) (.node [v0,v245,v1,v3,v300] (.node [v0,v212,v225,v3,v4] (.node [v0,v6,v42,v3,v5] (.node [v0,v8,v3,v32,v5] (.node [v0,v8,v3,v301,v5] .nil .nil) .nil) (.node [v0,v6,v2,v3,v173] (.node [v0,v6,v150,v3,v4] .nil .nil) .nil)) (.node [v0,v122,v31,v3,v5] (.node [v0,v302,v2,v3,v23] (.node [v0,v212,v2,v3,v23] .nil .nil) .nil) (.node [v0,v245,v1,v3,v23] .nil .nil))) (.node [v0,v303,v3,v4,v5] (.node [v0,v304,v1,v2,v3] (.node [v0,v305,v1,v3,v306] (.node [v0,v305,v1,v3,v23] .nil .nil) .nil) (.node [v0,v307,v1,v2,v129] .nil .nil)) (.node [v0,v308,v2,v3,v4] (.node [v0,v309,v2,v310,v23] (.node [v0,v311,v3,v4,v5] .nil .nil) .nil) (.node [v0,v312,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlll : everyKey (rowOK 3 tree_3) tree_4rlll = true := by decide +kernel
def tree_4rllr : BinaryTree (List W) := (.node [v0,v40,v42,v3,v5] (.node [v0,v31,v2,v3,v313] (.node [v0,v31,v66,v150,v3] (.node [v0,v31,v37,v3,v173] (.node [v0,v31,v314,v66,v3] (.node [v0,v31,v1,v2,v7] .nil .nil) .nil) (.node [v0,v31,v315,v3,v5] (.node [v0,v31,v37,v3,v5] .nil .nil) .nil)) (.node [v0,v31,v66,v3,v5] (.node [v0,v31,v66,v3,v243] (.node [v0,v31,v66,v3,v173] .nil .nil) .nil) (.node [v0,v31,v66,v3,v33] .nil .nil))) (.node [v0,v40,v12,v42,v3] (.node [v0,v11,v150,v3,v4] (.node [v0,v11,v42,v3,v5] (.node [v0,v316,v2,v3,v5] .nil .nil) .nil) (.node [v0,v11,v2,v3,v173] .nil .nil)) (.node [v0,v40,v42,v3,v173] (.node [v0,v40,v42,v150,v3] (.node [v0,v40,v12,v2,v3] .nil .nil) .nil) (.node [v0,v40,v42,v3,v202] .nil .nil)))) (.node [v0,v40,v2,v3,v129] (.node [v0,v40,v2,v3,v173] (.node [v0,v40,v282,v3,v5] (.node [v0,v40,v317,v3,v5] (.node [v0,v40,v42,v3,v33] .nil .nil) .nil) (.node [v0,v40,v318,v3,v4] .nil .nil)) (.node [v0,v40,v2,v3,v204] (.node [v0,v40,v2,v3,v319] (.node [v0,v40,v2,v3,v23] .nil .nil) .nil) (.node [v0,v40,v2,v3,v175] .nil .nil))) (.node [v0,v320,v2,v3,v238] (.node [v0,v278,v321,v3,v5] (.node [v0,v278,v66,v3,v5] (.node [v0,v322,v2,v3,v173] .nil .nil) .nil) (.node [v0,v323,v236,v3,v238] .nil .nil)) (.node [v0,v324,v2,v3,v4] (.node [v0,v325,v236,v3,v4] (.node [v0,v326,v236,v3,v4] .nil .nil) .nil) (.node [v0,v327,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rllr : everyKey (rowOK 3 tree_3) tree_4rllr = true := by decide +kernel
def tree_4rll : BinaryTree (List W) := .node [v0,v36,v2,v3,v328] tree_4rlll tree_4rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by
  change (_ && everyKey _ tree_4rlll && everyKey _ tree_4rllr) = true
  rw [ok_tree_4rlll, ok_tree_4rllr]
  decide +kernel
def tree_4rlrl : BinaryTree (List W) := (.node [v0,v1,v329,v3,v5] (.node [v0,v1,v330,v331,v24] (.node [v0,v1,v332,v2,v3] (.node [v0,v333,v282,v3,v5] (.node [v0,v229,v2,v3,v23] (.node [v0,v229,v225,v3,v4] .nil .nil) .nil) (.node [v0,v333,v2,v3,v175] (.node [v0,v333,v2,v3,v173] .nil .nil) .nil)) (.node [v0,v1,v334,v2,v3] (.node [v0,v1,v335,v2,v3] (.node [v0,v1,v248,v2,v129] .nil .nil) .nil) (.node [v0,v1,v330,v336,v4] .nil .nil))) (.node [v0,v1,v12,v46,v3] (.node [v0,v1,v337,v3,v4] (.node [v0,v1,v338,v182,v4] (.node [v0,v1,v330,v331,v23] .nil .nil) .nil) (.node [v0,v1,v339,v3,v5] .nil .nil)) (.node [v0,v1,v42,v3,v340] (.node [v0,v1,v43,v3,v341] (.node [v0,v1,v12,v3,v47] .nil .nil) .nil) (.node [v0,v1,v42,v7,v341] .nil .nil)))) (.node [v0,v1,v152,v3,v4] (.node [v0,v1,v225,v227,v4] (.node [v0,v1,v41,v3,v341] (.node [v0,v1,v66,v3,v23] (.node [v0,v1,v37,v3,v23] .nil .nil) .nil) (.node [v0,v1,v225,v208,v3] (.node [v0,v1,v41,v331,v4] .nil .nil) .nil)) (.node [v0,v1,v342,v3,v4] (.node [v0,v1,v225,v3,v228] (.node [v0,v1,v225,v3,v23] .nil .nil) .nil) (.node [v0,v1,v343,v3,v4] .nil .nil))) (.node [v0,v1,v236,v3,v23] (.node [v0,v1,v344,v3,v275] (.node [v0,v1,v345,v3,v4] (.node [v0,v1,v256,v3,v4] .nil .nil) .nil) (.node [v0,v1,v346,v3,v4] .nil .nil)) (.node [v0,v1,v318,v3,v347] (.node [v0,v1,v236,v3,v275] (.node [v0,v1,v236,v3,v348] .nil .nil) .nil) (.node [v0,v1,v318,v3,v199] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlrl : everyKey (rowOK 3 tree_3) tree_4rlrl = true := by decide +kernel
def tree_4rlrr : BinaryTree (List W) := (.node [v0,v1,v2,v349,v39] (.node [v0,v1,v2,v208,v129] (.node [v0,v1,v17,v3,v132] (.node [v0,v1,v350,v3,v4] (.node [v0,v1,v351,v3,v4] (.node [v0,v1,v318,v331,v132] .nil .nil) .nil) (.node [v0,v1,v17,v3,v4] (.node [v0,v1,v17,v3,v163] .nil .nil) .nil)) (.node [v0,v1,v352,v3,v4] (.node [v0,v1,v180,v3,v353] (.node [v0,v1,v180,v3,v23] .nil .nil) .nil) (.node [v0,v1,v2,v354,v3] .nil .nil))) (.node [v0,v1,v2,v355,v39] (.node [v0,v1,v2,v26,v3] (.node [v0,v1,v2,v30,v3] (.node [v0,v1,v2,v46,v129] .nil .nil) .nil) (.node [v0,v1,v2,v34,v35] .nil .nil)) (.node [v0,v1,v2,v356,v3] (.node [v0,v1,v2,v357,v129] (.node [v0,v1,v2,v358,v39] .nil .nil) .nil) (.node [v0,v1,v2,v359,v4] .nil .nil)))) (.node [v0,v1,v2,v3,v360] (.node [v0,v1,v2,v3,v361] (.node [v0,v1,v2,v181,v23] (.node [v0,v1,v2,v227,v23] (.node [v0,v1,v2,v362,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v363] .nil .nil)) (.node [v0,v1,v2,v3,v364] (.node [v0,v1,v2,v3,v365] (.node [v0,v1,v2,v3,v366] .nil .nil) .nil) (.node [v0,v1,v2,v3,v367] .nil .nil))) (.node [v0,v1,v2,v3,v368] (.node [v0,v1,v2,v3,v369] (.node [v0,v1,v2,v3,v370] (.node [v0,v1,v2,v3,v24] .nil .nil) .nil) (.node [v0,v1,v2,v3,v371] .nil .nil)) (.node [v0,v1,v2,v3,v372] (.node [v0,v1,v2,v3,v373] (.node [v0,v1,v2,v3,v28] .nil .nil) .nil) (.node [v0,v1,v2,v3,v56] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlrr : everyKey (rowOK 3 tree_3) tree_4rlrr = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := .node [v0,v1,v318,v160,v4] tree_4rlrl tree_4rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by
  change (_ && everyKey _ tree_4rlrl && everyKey _ tree_4rlrr) = true
  rw [ok_tree_4rlrl, ok_tree_4rlrr]
  decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v0,v374,v2,v3,v173] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v375] (.node [v0,v1,v2,v3,v353] (.node [v0,v1,v2,v3,v376] (.node [v0,v1,v2,v3,v377] (.node [v0,v1,v2,v3,v378] (.node [v0,v1,v2,v3,v379] .nil .nil) .nil) (.node [v0,v1,v2,v3,v380] (.node [v0,v1,v2,v3,v49] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v381] (.node [v0,v1,v2,v3,v196] (.node [v0,v1,v2,v3,v382] .nil .nil) .nil) (.node [v0,v1,v2,v3,v23] .nil .nil))) (.node [v0,v1,v2,v3,v383] (.node [v0,v1,v2,v3,v384] (.node [v0,v1,v2,v3,v385] (.node [v0,v1,v2,v3,v386] .nil .nil) .nil) (.node [v0,v1,v2,v3,v387] .nil .nil)) (.node [v0,v1,v2,v3,v388] (.node [v0,v1,v2,v3,v300] (.node [v0,v1,v2,v3,v306] .nil .nil) .nil) (.node [v0,v1,v2,v3,v389] .nil .nil)))) (.node [v0,v1,v2,v3,v390] (.node [v0,v1,v2,v3,v391] (.node [v0,v1,v2,v3,v392] (.node [v0,v1,v2,v3,v393] (.node [v0,v1,v2,v3,v394] .nil .nil) .nil) (.node [v0,v1,v2,v3,v25] (.node [v0,v1,v2,v3,v395] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v396] (.node [v0,v1,v2,v3,v397] (.node [v0,v1,v2,v3,v398] .nil .nil) .nil) (.node [v0,v1,v2,v3,v399] .nil .nil))) (.node [v0,v1,v2,v3,v400] (.node [v0,v1,v2,v3,v401] (.node [v0,v1,v2,v3,v402] (.node [v0,v1,v2,v3,v403] .nil .nil) .nil) (.node [v0,v1,v2,v3,v404] .nil .nil)) (.node [v0,v1,v2,v3,v405] (.node [v0,v1,v2,v3,v406] (.node [v0,v1,v2,v3,v407] .nil .nil) .nil) (.node [v0,v1,v2,v3,v408] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrll : everyKey (rowOK 3 tree_3) tree_4rrll = true := by decide +kernel
def tree_4rrlr : BinaryTree (List W) := (.node [v0,v1,v2,v409,v23] (.node [v0,v1,v2,v151,v410] (.node [v0,v1,v2,v3,v411] (.node [v0,v1,v2,v3,v412] (.node [v0,v1,v2,v3,v413] (.node [v0,v1,v2,v3,v414] .nil .nil) .nil) (.node [v0,v1,v2,v3,v415] (.node [v0,v1,v2,v3,v416] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v417] (.node [v0,v1,v2,v3,v39] (.node [v0,v1,v2,v3,v418] .nil .nil) .nil) (.node [v0,v1,v2,v160,v39] .nil .nil))) (.node [v0,v1,v2,v419,v129] (.node [v0,v1,v2,v151,v129] (.node [v0,v1,v2,v151,v319] (.node [v0,v1,v2,v151,v163] .nil .nil) .nil) (.node [v0,v1,v2,v420,v129] .nil .nil)) (.node [v0,v1,v2,v421,v23] (.node [v0,v1,v2,v422,v173] (.node [v0,v1,v2,v423,v173] .nil .nil) .nil) (.node [v0,v1,v2,v424,v129] .nil .nil)))) (.node [v0,v1,v2,v7,v132] (.node [v0,v1,v2,v425,v132] (.node [v0,v1,v2,v310,v39] (.node [v0,v1,v2,v426,v129] (.node [v0,v1,v2,v426,v319] .nil .nil) .nil) (.node [v0,v1,v2,v427,v132] .nil .nil)) (.node [v0,v1,v2,v7,v428] (.node [v0,v1,v2,v7,v4] (.node [v0,v1,v2,v7,v23] .nil .nil) .nil) (.node [v0,v1,v2,v7,v341] .nil .nil))) (.node [v0,v1,v2,v182,v132] (.node [v0,v1,v2,v182,v220] (.node [v0,v1,v2,v182,v429] (.node [v0,v1,v2,v430,v4] .nil .nil) .nil) (.node [v0,v1,v2,v182,v166] .nil .nil)) (.node [v0,v1,v2,v336,v132] (.node [v0,v1,v2,v431,v132] (.node [v0,v1,v2,v432,v132] .nil .nil) .nil) (.node [v0,v1,v2,v331,v39] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrlr : everyKey (rowOK 3 tree_3) tree_4rrlr = true := by decide +kernel
def tree_4rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v433] tree_4rrll tree_4rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by
  change (_ && everyKey _ tree_4rrll && everyKey _ tree_4rrlr) = true
  rw [ok_tree_4rrll, ok_tree_4rrlr]
  decide +kernel
def tree_4rrrl : BinaryTree (List W) := (.node [v0,v2,v51,v4,v129] (.node [v0,v1,v45,v132,v33] (.node [v0,v1,v434,v3,v173] (.node [v0,v1,v144,v3,v173] (.node [v0,v1,v2,v132,v435] (.node [v0,v1,v2,v32,v33] .nil .nil) .nil) (.node [v0,v1,v144,v3,v129] (.node [v0,v1,v144,v3,v319] .nil .nil) .nil)) (.node [v0,v1,v45,v3,v23] (.node [v0,v1,v45,v3,v372] (.node [v0,v1,v436,v3,v23] .nil .nil) .nil) (.node [v0,v1,v45,v4,v129] .nil .nil))) (.node [v0,v1,v38,v132,v33] (.node [v0,v1,v3,v38,v23] (.node [v0,v1,v3,v38,v370] (.node [v0,v1,v437,v3,v173] .nil .nil) .nil) (.node [v0,v1,v38,v4,v129] .nil .nil)) (.node [v0,v52,v2,v132,v33] (.node [v0,v52,v2,v4,v129] (.node [v0,v52,v2,v3,v23] .nil .nil) .nil) (.node [v0,v2,v3,v51,v23] .nil .nil)))) (.node [v50,v307,v1,v2,v5] (.node [v438,v1,v2,v3,v5] (.node [v439,v1,v2,v3,v4] (.node [v440,v1,v2,v3,v4] (.node [v0,v2,v51,v132,v33] .nil .nil) .nil) (.node [v441,v1,v2,v3,v4] .nil .nil)) (.node [v50,v302,v2,v4,v5] (.node [v442,v50,v1,v2,v4] (.node [v443,v50,v1,v2,v5] .nil .nil) .nil) (.node [v50,v305,v1,v4,v5] .nil .nil))) (.node [v50,v1,v2,v4,v444] (.node [v50,v1,v2,v173,v4] (.node [v50,v1,v150,v2,v4] (.node [v50,v445,v1,v2,v4] .nil .nil) .nil) (.node [v50,v1,v2,v4,v5] .nil .nil)) (.node [v50,v1,v2,v446,v5] (.node [v50,v1,v2,v4,v33] (.node [v50,v1,v2,v4,v447] .nil .nil) .nil) (.node [v50,v1,v2,v448,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrrl : everyKey (rowOK 3 tree_3) tree_4rrrl = true := by decide +kernel
def tree_4rrrr : BinaryTree (List W) := (.node [v1,v48,v3,v173,v4] (.node [v110,v1,v2,v3,v275] (.node [v67,v1,v2,v3,v449] (.node [v450,v1,v2,v3,v4] (.node [v50,v2,v51,v4,v5] (.node [v50,v1,v38,v4,v5] .nil .nil) .nil) (.node [v67,v1,v2,v3,v173] (.node [v67,v1,v150,v2,v3] .nil .nil) .nil)) (.node [v67,v1,v2,v3,v451] (.node [v67,v1,v2,v3,v5] (.node [v67,v1,v2,v3,v452] .nil .nil) .nil) (.node [v67,v1,v2,v3,v33] .nil .nil))) (.node [v229,v48,v3,v4,v5] (.node [v453,v1,v2,v3,v4] (.node [v110,v1,v2,v3,v132] (.node [v110,v1,v2,v3,v4] .nil .nil) .nil) (.node [v454,v1,v2,v3,v5] .nil .nil)) (.node [v1,v48,v455,v3,v4] (.node [v1,v48,v150,v3,v4] (.node [v1,v456,v2,v3,v4] .nil .nil) .nil) (.node [v1,v48,v227,v4,v5] .nil .nil)))) (.node [v2,v457,v54,v3,v4] (.node [v1,v48,v3,v4,v33] (.node [v1,v48,v3,v4,v5] (.node [v1,v48,v3,v4,v458] (.node [v1,v48,v3,v228,v5] .nil .nil) .nil) (.node [v1,v48,v3,v4,v459] .nil .nil)) (.node [v180,v54,v3,v4,v5] (.node [v150,v2,v54,v3,v4] (.node [v1,v48,v3,v132,v5] .nil .nil) .nil) (.node [v2,v460,v54,v3,v4] .nil .nil))) (.node [v2,v54,v3,v4,v5] (.node [v2,v54,v3,v185,v5] (.node [v2,v54,v3,v173,v4] (.node [v2,v54,v181,v4,v5] .nil .nil) .nil) (.node [v2,v54,v3,v4,v184] .nil .nil)) (.node [v2,v54,v3,v132,v5] (.node [v2,v54,v3,v4,v33] (.node [v2,v54,v3,v4,v461] .nil .nil) .nil) (.node [v259,v51,v38,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrrr : everyKey (rowOK 3 tree_3) tree_4rrrr = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := .node [v50,v1,v2,v132,v5] tree_4rrrl tree_4rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by
  change (_ && everyKey _ tree_4rrrl && everyKey _ tree_4rrrr) = true
  rw [ok_tree_4rrrl, ok_tree_4rrrr]
  decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v0,v1,v2,v4,v35] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v1,v2,v3,v462] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v0,v443,v1,v345,v3] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lllllll : BinaryTree (List W) := (.node [v63,v0,v1,v2,v3,v25] (.node [v63,v134,v135,v0,v1,v4] (.node [v463,v0,v1,v2,v3,v23] (.node [v464,v0,v1,v2,v3,v173] (.node [v465,v0,v1,v2,v3,v23] .nil .nil) (.node [v466,v0,v1,v2,v3,v173] .nil .nil)) (.node [v467,v0,v1,v2,v3,v4] (.node [v467,v101,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v63,v0,v1,v318,v3,v4] (.node [v63,v468,v0,v1,v3,v4] (.node [v63,v101,v0,v1,v2,v3] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v23] (.node [v63,v0,v1,v2,v349,v4] .nil .nil) .nil))) (.node [v469,v0,v1,v2,v3,v4] (.node [v63,v0,v1,v2,v3,v199] (.node [v63,v0,v1,v2,v3,v347] (.node [v63,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v63,v0,v1,v2,v160,v4] (.node [v63,v0,v1,v2,v3,v132] .nil .nil) .nil)) (.node [v62,v470,v0,v1,v2,v3] (.node [v62,v471,v0,v1,v2,v3] (.node [v62,v100,v101,v0,v1,v2] .nil .nil) .nil) (.node [v62,v101,v0,v1,v17,v3] (.node [v62,v120,v0,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllll : everyKey (rowOK 4 tree_4) tree_5lllllll = true := by decide +kernel
def tree_5llllllr : BinaryTree (List W) := (.node [v62,v0,v1,v2,v151,v4] (.node [v62,v0,v1,v2,v3,v173] (.node [v62,v0,v1,v17,v3,v4] (.node [v62,v101,v0,v1,v2,v132] (.node [v62,v101,v0,v1,v2,v151] .nil .nil) (.node [v62,v101,v0,v1,v144,v3] .nil .nil)) (.node [v62,v0,v1,v2,v3,v472] (.node [v62,v0,v1,v2,v473,v4] .nil .nil) .nil)) (.node [v62,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v2,v3,v319] (.node [v62,v0,v1,v2,v3,v163] .nil .nil) .nil) (.node [v62,v0,v1,v2,v3,v132] (.node [v62,v0,v1,v2,v3,v129] .nil .nil) .nil))) (.node [v474,v161,v0,v1,v2,v4] (.node [v475,v476,v0,v2,v3,v4] (.node [v477,v478,v1,v2,v3,v4] (.node [v62,v0,v1,v144,v3,v4] .nil .nil) .nil) (.node [v479,v0,v1,v2,v3,v4] (.node [v480,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v481,v0,v1,v2,v3,v4] (.node [v482,v0,v1,v2,v3,v4] (.node [v474,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v483,v0,v1,v2,v3,v4] (.node [v483,v164,v0,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllllr : everyKey (rowOK 4 tree_4) tree_5llllllr = true := by decide +kernel
def tree_5llllll : BinaryTree (List W) := .node [v62,v101,v0,v1,v2,v3] tree_5lllllll tree_5llllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllll : everyKey (rowOK 4 tree_4) tree_5llllll = true := by
  change (_ && everyKey _ tree_5lllllll && everyKey _ tree_5llllllr) = true
  rw [ok_tree_5lllllll, ok_tree_5llllllr]
  decide +kernel
def tree_5lllllr : BinaryTree (List W) := (.node [v484,v485,v1,v2,v3,v4] (.node [v486,v247,v0,v1,v2,v3] (.node [v487,v0,v1,v2,v3,v23] (.node [v488,v214,v0,v1,v2,v3] (.node [v489,v0,v1,v2,v3,v173] (.node [v489,v0,v1,v225,v3,v4] .nil .nil) (.node [v489,v0,v1,v2,v3,v23] .nil .nil)) (.node [v487,v0,v326,v2,v3,v4] (.node [v488,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v490,v0,v1,v2,v3,v4] (.node [v491,v492,v1,v2,v3,v4] (.node [v491,v0,v1,v2,v3,v23] .nil .nil) .nil) (.node [v493,v0,v320,v2,v3,v4] (.node [v494,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v495,v0,v1,v2,v3,v4] (.node [v496,v0,v1,v2,v3,v275] (.node [v496,v0,v1,v2,v3,v173] (.node [v486,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v495,v0,v443,v1,v2,v3] (.node [v496,v497,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v484,v0,v1,v2,v3,v275] (.node [v484,v0,v1,v2,v3,v23] (.node [v484,v101,v498,v1,v2,v3] .nil .nil) .nil) (.node [v484,v492,v1,v2,v3,v4] (.node [v484,v497,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v499,v0,v1,v150,v3,v4] (.node [v500,v101,v0,v1,v2,v3] (.node [v484,v110,v1,v2,v3,v4] (.node [v484,v498,v1,v2,v3,v132] (.node [v484,v498,v1,v2,v3,v4] .nil .nil) .nil) (.node [v501,v0,v1,v2,v3,v4] (.node [v484,v478,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v502,v274,v1,v2,v3,v4] (.node [v503,v0,v1,v2,v3,v4] (.node [v500,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v504,v0,v1,v2,v3,v23] (.node [v504,v505,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v506,v0,v305,v1,v3,v4] (.node [v499,v0,v507,v2,v3,v4] (.node [v499,v0,v1,v2,v3,v23] (.node [v499,v0,v1,v236,v3,v4] .nil .nil) .nil) (.node [v508,v0,v1,v2,v3,v4] (.node [v508,v0,v245,v1,v3,v4] .nil .nil) .nil)) (.node [v509,v0,v1,v2,v3,v4] (.node [v509,v0,v307,v1,v2,v3] (.node [v506,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v510,v0,v1,v2,v3,v238] (.node [v510,v0,v1,v2,v3,v173] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllr : everyKey (rowOK 4 tree_4) tree_5lllllr = true := by decide +kernel
def tree_5lllll : BinaryTree (List W) := .node [v511,v0,v1,v150,v3,v4] tree_5llllll tree_5lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by
  change (_ && everyKey _ tree_5llllll && everyKey _ tree_5lllllr) = true
  rw [ok_tree_5llllll, ok_tree_5lllllr]
  decide +kernel
def tree_5llllrl : BinaryTree (List W) := (.node [v60,v0,v1,v2,v3,v4] (.node [v512,v0,v513,v2,v3,v4] (.node [v512,v99,v0,v2,v3,v4] (.node [v512,v514,v0,v2,v3,v4] (.node [v515,v0,v1,v2,v3,v4] (.node [v515,v0,v1,v248,v2,v3] .nil .nil) (.node [v512,v101,v514,v0,v2,v3] .nil .nil)) (.node [v512,v476,v0,v2,v3,v4] (.node [v512,v514,v0,v2,v3,v132] .nil .nil) .nil)) (.node [v512,v0,v1,v2,v3,v238] (.node [v512,v0,v1,v2,v3,v23] (.node [v512,v0,v1,v236,v3,v4] .nil .nil) .nil) (.node [v512,v0,v516,v2,v3,v4] (.node [v512,v0,v507,v2,v3,v4] .nil .nil) .nil))) (.node [v517,v0,v1,v2,v160,v4] (.node [v518,v0,v1,v2,v3,v4] (.node [v518,v101,v0,v1,v2,v3] (.node [v519,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v517,v0,v1,v2,v3,v23] (.node [v520,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v60,v0,v1,v42,v3,v341] (.node [v60,v101,v0,v1,v2,v3] (.node [v521,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v60,v0,v1,v2,v3,v23] (.node [v60,v0,v1,v225,v3,v4] .nil .nil) .nil)))) (.node [v522,v0,v1,v2,v3,v132] (.node [v523,v0,v1,v2,v3,v4] (.node [v60,v0,v1,v436,v3,v4] (.node [v60,v0,v1,v2,v3,v132] (.node [v60,v0,v1,v2,v3,v199] .nil .nil) .nil) (.node [v524,v0,v1,v2,v3,v4] (.node [v525,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v65,v0,v1,v66,v3,v4] (.node [v526,v0,v1,v2,v3,v4] (.node [v527,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v522,v0,v1,v2,v3,v4] (.node [v65,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v58,v102,v0,v1,v2,v3] (.node [v58,v84,v528,v1,v2,v3] (.node [v529,v0,v1,v2,v3,v4] (.node [v529,v0,v1,v180,v3,v4] .nil .nil) .nil) (.node [v58,v92,v91,v0,v1,v3] (.node [v58,v76,v530,v0,v2,v3] .nil .nil) .nil)) (.node [v58,v98,v0,v1,v2,v3] (.node [v58,v109,v0,v1,v2,v3] (.node [v58,v100,v101,v0,v1,v2] .nil .nil) .nil) (.node [v58,v113,v0,v1,v2,v3] (.node [v58,v114,v0,v1,v2,v3] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrl : everyKey (rowOK 4 tree_4) tree_5llllrl = true := by decide +kernel
def tree_5llllrr : BinaryTree (List W) := (.node [v58,v195,v0,v1,v3,v4] (.node [v58,v164,v0,v1,v2,v4] (.node [v58,v101,v0,v1,v2,v132] (.node [v58,v101,v531,v0,v1,v3] (.node [v58,v134,v135,v0,v1,v4] (.node [v58,v137,v138,v0,v2,v4] .nil .nil) (.node [v58,v107,v0,v1,v2,v3] .nil .nil)) (.node [v58,v101,v0,v1,v2,v3] (.node [v58,v101,v0,v1,v150,v3] .nil .nil) .nil)) (.node [v58,v157,v0,v1,v2,v3] (.node [v58,v532,v0,v1,v2,v3] (.node [v58,v159,v0,v1,v2,v3] .nil .nil) .nil) (.node [v58,v161,v0,v1,v2,v4] (.node [v58,v156,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v58,v531,v0,v1,v3,v199] (.node [v58,v192,v0,v1,v3,v4] (.node [v58,v170,v2,v3,v4,v183] (.node [v58,v20,v172,v0,v3,v4] .nil .nil) .nil) (.node [v58,v531,v0,v1,v3,v4] (.node [v58,v531,v0,v1,v3,v23] .nil .nil) .nil)) (.node [v58,v468,v0,v1,v3,v4] (.node [v58,v191,v0,v1,v3,v4] (.node [v58,v531,v0,v1,v3,v132] .nil .nil) .nil) (.node [v58,v193,v194,v1,v3,v4] (.node [v58,v533,v0,v1,v3,v4] .nil .nil) .nil)))) (.node [v58,v0,v8,v288,v3,v4] (.node [v58,v234,v235,v2,v3,v4] (.node [v58,v214,v0,v1,v2,v3] (.node [v58,v142,v0,v1,v3,v4] (.node [v58,v534,v0,v1,v3,v4] .nil .nil) .nil) (.node [v58,v200,v0,v2,v3,v4] (.node [v58,v221,v1,v3,v4,v231] .nil .nil) .nil)) (.node [v58,v258,v1,v2,v259,v4] (.node [v58,v247,v0,v1,v2,v3] (.node [v58,v232,v0,v2,v3,v4] .nil .nil) .nil) (.node [v58,v0,v443,v1,v2,v3] (.node [v58,v264,v1,v2,v3,v535] .nil .nil) .nil))) (.node [v58,v0,v309,v2,v310,v4] (.node [v58,v0,v245,v1,v3,v4] (.node [v58,v0,v302,v2,v3,v4] (.node [v58,v0,v212,v2,v3,v4] .nil .nil) .nil) (.node [v58,v0,v307,v1,v2,v3] (.node [v58,v0,v305,v1,v3,v4] .nil .nil) .nil)) (.node [v58,v0,v229,v2,v3,v4] (.node [v58,v0,v40,v2,v3,v4] (.node [v58,v0,v31,v2,v3,v536] .nil .nil) .nil) (.node [v58,v0,v1,v330,v331,v4] (.node [v58,v0,v1,v248,v2,v3] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrr : everyKey (rowOK 4 tree_4) tree_5llllrr = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := .node [v58,v130,v133,v1,v2,v4] tree_5llllrl tree_5llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by
  change (_ && everyKey _ tree_5llllrl && everyKey _ tree_5llllrr) = true
  rw [ok_tree_5llllrl, ok_tree_5llllrr]
  decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v510,v0,v516,v2,v3,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrlll : BinaryTree (List W) := (.node [v58,v0,v1,v537,v3,v4] (.node [v58,v0,v1,v538,v3,v4] (.node [v58,v0,v1,v150,v3,v199] (.node [v58,v0,v1,v150,v3,v23] (.node [v58,v0,v1,v66,v3,v4] .nil .nil) (.node [v58,v0,v1,v150,v3,v4] .nil .nil)) (.node [v58,v0,v1,v225,v3,v4] (.node [v58,v0,v1,v150,v3,v132] .nil .nil) .nil)) (.node [v58,v0,v1,v539,v3,v4] (.node [v58,v0,v1,v540,v3,v4] (.node [v58,v0,v1,v541,v3,v4] .nil .nil) .nil) (.node [v58,v0,v1,v318,v3,v4] (.node [v58,v0,v1,v236,v3,v4] .nil .nil) .nil))) (.node [v58,v0,v1,v2,v181,v4] (.node [v58,v0,v1,v2,v34,v3] (.node [v58,v0,v1,v2,v208,v3] (.node [v58,v0,v1,v180,v3,v4] .nil .nil) .nil) (.node [v58,v0,v1,v2,v227,v4] (.node [v58,v0,v1,v2,v358,v132] .nil .nil) .nil)) (.node [v58,v0,v1,v2,v3,v542] (.node [v58,v0,v1,v2,v3,v23] (.node [v58,v0,v1,v2,v3,v163] .nil .nil) .nil) (.node [v58,v0,v1,v2,v3,v275] (.node [v58,v0,v1,v2,v3,v348] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlll : everyKey (rowOK 4 tree_4) tree_5lllrlll = true := by decide +kernel
def tree_5lllrllr : BinaryTree (List W) := (.node [v58,v0,v1,v2,v3,v543] (.node [v58,v0,v1,v2,v3,v4] (.node [v58,v0,v1,v2,v3,v25] (.node [v58,v0,v1,v2,v3,v544] (.node [v58,v0,v1,v2,v3,v238] .nil .nil) (.node [v58,v0,v1,v2,v3,v545] .nil .nil)) (.node [v58,v0,v1,v2,v3,v185] (.node [v58,v0,v1,v2,v3,v228] .nil .nil) .nil)) (.node [v58,v0,v1,v2,v3,v546] (.node [v58,v0,v1,v2,v3,v547] (.node [v58,v0,v1,v2,v3,v347] .nil .nil) .nil) (.node [v58,v0,v1,v2,v3,v548] (.node [v58,v0,v1,v2,v3,v549] .nil .nil) .nil))) (.node [v58,v0,v1,v2,v3,v448] (.node [v58,v0,v1,v2,v3,v218] (.node [v58,v0,v1,v2,v3,v167] (.node [v58,v0,v1,v2,v3,v199] .nil .nil) .nil) (.node [v58,v0,v1,v2,v3,v446] (.node [v58,v0,v1,v2,v3,v254] .nil .nil) .nil)) (.node [v58,v0,v1,v2,v3,v416] (.node [v58,v0,v1,v2,v3,v220] (.node [v58,v0,v1,v2,v3,v253] .nil .nil) .nil) (.node [v58,v0,v1,v2,v3,v166] (.node [v58,v0,v1,v2,v3,v39] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrllr : everyKey (rowOK 4 tree_4) tree_5lllrllr = true := by decide +kernel
def tree_5lllrll : BinaryTree (List W) := .node [v58,v0,v1,v2,v3,v550] tree_5lllrlll tree_5lllrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrll : everyKey (rowOK 4 tree_4) tree_5lllrll = true := by
  change (_ && everyKey _ tree_5lllrlll && everyKey _ tree_5lllrllr) = true
  rw [ok_tree_5lllrlll, ok_tree_5lllrllr]
  decide +kernel
def tree_5lllrlr : BinaryTree (List W) := (.node [v551,v0,v1,v2,v3,v4] (.node [v552,v0,v1,v2,v3,v4] (.node [v58,v0,v1,v45,v3,v4] (.node [v58,v0,v1,v553,v3,v4] (.node [v58,v0,v1,v2,v3,v554] (.node [v58,v0,v1,v2,v3,v132] .nil .nil) (.node [v58,v0,v1,v555,v3,v4] .nil .nil)) (.node [v58,v0,v1,v556,v3,v4] (.node [v58,v0,v1,v436,v3,v4] .nil .nil) .nil)) (.node [v58,v0,v2,v3,v51,v4] (.node [v58,v0,v52,v2,v3,v4] (.node [v58,v0,v1,v3,v38,v4] .nil .nil) .nil) (.node [v557,v0,v1,v2,v3,v4] (.node [v558,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v559,v0,v1,v2,v3,v4] (.node [v560,v0,v1,v2,v3,v4] (.node [v561,v0,v1,v2,v3,v4] (.node [v562,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v559,v0,v1,v2,v208,v3] (.node [v563,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v564,v0,v1,v2,v3,v4] (.node [v564,v101,v0,v1,v2,v3] (.node [v565,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v566,v0,v1,v2,v3,v4] (.node [v567,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v69,v102,v0,v1,v2,v3] (.node [v70,v0,v1,v2,v34,v3] (.node [v568,v0,v1,v45,v3,v4] (.node [v568,v0,v1,v2,v3,v4] (.node [v569,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v570,v0,v1,v2,v3,v4] (.node [v571,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v572,v0,v1,v2,v3,v4] (.node [v573,v0,v1,v2,v3,v4] (.node [v70,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v574,v0,v1,v2,v3,v4] (.node [v575,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v576,v0,v1,v2,v151,v4] (.node [v69,v0,v1,v2,v34,v3] (.node [v69,v0,v8,v288,v3,v4] (.node [v69,v101,v0,v1,v2,v3] .nil .nil) .nil) (.node [v69,v0,v1,v2,v3,v132] (.node [v69,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v577,v153,v0,v1,v2,v4] (.node [v577,v153,v0,v1,v2,v163] (.node [v577,v101,v153,v0,v1,v2] .nil .nil) .nil) (.node [v577,v153,v0,v1,v2,v132] (.node [v577,v153,v0,v1,v2,v167] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlr : everyKey (rowOK 4 tree_4) tree_5lllrlr = true := by decide +kernel
def tree_5lllrl : BinaryTree (List W) := .node [v58,v0,v1,v2,v3,v578] tree_5lllrll tree_5lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by
  change (_ && everyKey _ tree_5lllrll && everyKey _ tree_5lllrlr) = true
  rw [ok_tree_5lllrll, ok_tree_5lllrlr]
  decide +kernel
def tree_5lllrrl : BinaryTree (List W) := (.node [v68,v471,v0,v1,v2,v3] (.node [v71,v0,v1,v2,v3,v579] (.node [v580,v0,v1,v2,v3,v4] (.node [v581,v0,v1,v2,v3,v4] (.node [v577,v0,v1,v2,v160,v4] (.node [v577,v0,v1,v2,v3,v23] .nil .nil) (.node [v577,v0,v1,v2,v151,v4] .nil .nil)) (.node [v582,v0,v1,v2,v3,v4] (.node [v583,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v71,v0,v1,v330,v331,v4] (.node [v71,v101,v0,v1,v2,v3] (.node [v580,v0,v1,v3,v38,v4] .nil .nil) .nil) (.node [v71,v0,v1,v2,v3,v4] (.node [v71,v0,v1,v2,v3,v24] .nil .nil) .nil))) (.node [v68,v584,v0,v1,v2,v3] (.node [v585,v0,v1,v2,v3,v4] (.node [v585,v0,v1,v2,v3,v228] (.node [v71,v0,v1,v2,v3,v132] .nil .nil) .nil) (.node [v586,v0,v1,v2,v3,v4] (.node [v586,v0,v1,v2,v3,v185] .nil .nil) .nil)) (.node [v68,v92,v91,v0,v1,v3] (.node [v68,v76,v530,v0,v2,v3] (.node [v68,v84,v528,v1,v2,v3] .nil .nil) .nil) (.node [v68,v100,v101,v0,v1,v2] (.node [v68,v102,v0,v1,v2,v3] .nil .nil) .nil)))) (.node [v68,v101,v0,v1,v2,v473] (.node [v68,v113,v0,v1,v2,v3] (.node [v68,v587,v0,v1,v2,v3] (.node [v68,v98,v0,v1,v2,v3] (.node [v68,v109,v0,v1,v2,v3] .nil .nil) .nil) (.node [v68,v114,v0,v1,v2,v3] (.node [v68,v470,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v68,v137,v138,v0,v2,v4] (.node [v68,v130,v133,v1,v2,v4] (.node [v68,v169,v0,v1,v2,v3] .nil .nil) .nil) (.node [v68,v120,v0,v1,v2,v3] (.node [v68,v134,v135,v0,v1,v4] .nil .nil) .nil))) (.node [v68,v164,v0,v1,v2,v4] (.node [v68,v101,v0,v1,v2,v132] (.node [v68,v101,v0,v1,v2,v151] (.node [v68,v101,v0,v1,v2,v3] .nil .nil) .nil) (.node [v68,v161,v0,v1,v2,v4] (.node [v68,v156,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v68,v192,v0,v1,v3,v4] (.node [v68,v170,v2,v3,v4,v183] (.node [v68,v20,v172,v0,v3,v4] .nil .nil) .nil) (.node [v68,v193,v194,v1,v3,v4] (.node [v68,v191,v0,v1,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrl : everyKey (rowOK 4 tree_4) tree_5lllrrl = true := by decide +kernel
def tree_5lllrrr : BinaryTree (List W) := (.node [v68,v0,v1,v236,v3,v4] (.node [v68,v0,v245,v1,v3,v4] (.node [v68,v258,v1,v2,v259,v4] (.node [v68,v234,v235,v2,v3,v4] (.node [v68,v221,v1,v3,v4,v231] (.node [v68,v214,v0,v1,v2,v3] .nil .nil) (.node [v68,v200,v0,v2,v3,v4] .nil .nil)) (.node [v68,v247,v0,v1,v2,v3] (.node [v68,v232,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v68,v0,v8,v288,v3,v4] (.node [v68,v0,v443,v1,v2,v3] (.node [v68,v264,v1,v2,v3,v535] .nil .nil) .nil) (.node [v68,v0,v302,v2,v3,v4] (.node [v68,v0,v212,v2,v3,v4] .nil .nil) .nil))) (.node [v68,v0,v229,v2,v3,v4] (.node [v68,v0,v309,v2,v310,v4] (.node [v68,v0,v307,v1,v2,v3] (.node [v68,v0,v305,v1,v3,v4] .nil .nil) .nil) (.node [v68,v0,v40,v2,v3,v4] (.node [v68,v0,v31,v2,v3,v536] .nil .nil) .nil)) (.node [v68,v0,v1,v42,v3,v341] (.node [v68,v0,v1,v330,v331,v4] (.node [v68,v0,v1,v248,v2,v3] .nil .nil) .nil) (.node [v68,v0,v1,v344,v3,v4] (.node [v68,v0,v1,v66,v3,v4] .nil .nil) .nil)))) (.node [v68,v0,v1,v2,v3,v163] (.node [v68,v0,v1,v2,v358,v132] (.node [v68,v0,v1,v180,v3,v4] (.node [v68,v0,v1,v17,v3,v4] (.node [v68,v0,v1,v588,v3,v4] .nil .nil) .nil) (.node [v68,v0,v1,v2,v34,v3] (.node [v68,v0,v1,v2,v208,v3] .nil .nil) .nil)) (.node [v68,v0,v1,v2,v3,v472] (.node [v68,v0,v1,v2,v181,v4] (.node [v68,v0,v1,v2,v227,v4] .nil .nil) .nil) (.node [v68,v0,v1,v2,v3,v173] (.node [v68,v0,v1,v2,v3,v410] .nil .nil) .nil))) (.node [v68,v0,v1,v2,v3,v589] (.node [v68,v0,v1,v2,v3,v275] (.node [v68,v0,v1,v2,v3,v590] (.node [v68,v0,v1,v2,v3,v23] .nil .nil) .nil) (.node [v68,v0,v1,v2,v3,v238] (.node [v68,v0,v1,v2,v3,v591] .nil .nil) .nil)) (.node [v68,v0,v1,v2,v3,v185] (.node [v68,v0,v1,v2,v3,v228] (.node [v68,v0,v1,v2,v3,v319] .nil .nil) .nil) (.node [v68,v0,v1,v2,v3,v592] (.node [v68,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrr : everyKey (rowOK 4 tree_4) tree_5lllrrr = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := .node [v68,v195,v0,v1,v3,v4] tree_5lllrrl tree_5lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by
  change (_ && everyKey _ tree_5lllrrl && everyKey _ tree_5lllrrr) = true
  rw [ok_tree_5lllrrl, ok_tree_5lllrrr]
  decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v577,v146,v0,v1,v2,v4] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v58,v0,v1,v42,v3,v341] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrllll : BinaryTree (List W) := (.node [v68,v0,v1,v2,v3,v132] (.node [v68,v0,v1,v2,v3,v253] (.node [v68,v0,v1,v2,v3,v254] (.node [v68,v0,v1,v2,v3,v167] (.node [v68,v0,v1,v2,v3,v199] .nil .nil) (.node [v68,v0,v1,v2,v3,v218] .nil .nil)) (.node [v68,v0,v1,v2,v3,v448] (.node [v68,v0,v1,v2,v3,v446] .nil .nil) .nil)) (.node [v68,v0,v1,v2,v3,v155] (.node [v68,v0,v1,v2,v3,v175] (.node [v68,v0,v1,v2,v3,v220] .nil .nil) .nil) (.node [v68,v0,v1,v2,v3,v166] (.node [v68,v0,v1,v2,v3,v129] .nil .nil) .nil))) (.node [v68,v0,v52,v2,v3,v4] (.node [v68,v0,v1,v434,v3,v4] (.node [v68,v0,v1,v593,v3,v4] (.node [v68,v0,v1,v144,v3,v4] .nil .nil) .nil) (.node [v68,v0,v1,v3,v38,v4] (.node [v68,v0,v1,v45,v3,v4] .nil .nil) .nil)) (.node [v594,v0,v1,v2,v3,v4] (.node [v595,v0,v1,v2,v3,v4] (.node [v68,v0,v2,v3,v51,v4] .nil .nil) .nil) (.node [v596,v0,v1,v2,v3,v4] (.node [v597,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllll : everyKey (rowOK 4 tree_4) tree_5llrllll = true := by decide +kernel
def tree_5llrlllr : BinaryTree (List W) := (.node [v598,v0,v1,v2,v3,v4] (.node [v599,v0,v1,v2,v3,v4] (.node [v600,v0,v1,v2,v3,v218] (.node [v601,v0,v1,v2,v3,v4] (.node [v602,v0,v1,v2,v3,v4] .nil .nil) (.node [v600,v0,v1,v2,v3,v4] .nil .nil)) (.node [v603,v0,v1,v2,v3,v4] (.node [v604,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v605,v0,v1,v2,v3,v254] (.node [v605,v0,v1,v2,v3,v4] (.node [v606,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v607,v0,v1,v2,v3,v446] (.node [v607,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v608,v0,v1,v2,v3,v4] (.node [v73,v264,v1,v2,v3,v535] (.node [v73,v101,v0,v1,v2,v3] (.node [v609,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v73,v0,v1,v2,v3,v132] (.node [v73,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v610,v0,v1,v2,v3,v4] (.node [v611,v0,v1,v2,v3,v4] (.node [v608,v0,v1,v2,v3,v448] .nil .nil) .nil) (.node [v612,v0,v1,v2,v3,v4] (.node [v613,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlllr : everyKey (rowOK 4 tree_4) tree_5llrlllr = true := by decide +kernel
def tree_5llrlll : BinaryTree (List W) := .node [v614,v0,v1,v2,v3,v4] tree_5llrllll tree_5llrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlll : everyKey (rowOK 4 tree_4) tree_5llrlll = true := by
  change (_ && everyKey _ tree_5llrllll && everyKey _ tree_5llrlllr) = true
  rw [ok_tree_5llrllll, ok_tree_5llrlllr]
  decide +kernel
def tree_5llrllr : BinaryTree (List W) := (.node [v80,v0,v1,v2,v358,v132] (.node [v81,v200,v0,v2,v3,v4] (.node [v72,v0,v1,v2,v3,v132] (.node [v72,v0,v31,v2,v3,v536] (.node [v72,v101,v0,v1,v2,v3] (.node [v615,v0,v1,v2,v3,v4] .nil .nil) (.node [v72,v192,v0,v1,v3,v4] .nil .nil)) (.node [v72,v0,v1,v2,v3,v4] (.node [v72,v0,v1,v66,v3,v4] .nil .nil) .nil)) (.node [v616,v0,v1,v2,v3,v4] (.node [v617,v0,v1,v2,v3,v220] (.node [v617,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v81,v101,v0,v1,v2,v3] (.node [v81,v471,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v81,v0,v1,v2,v3,v132] (.node [v81,v0,v1,v2,v3,v173] (.node [v81,v0,v1,v42,v3,v341] (.node [v81,v0,v40,v2,v3,v4] .nil .nil) .nil) (.node [v81,v0,v1,v2,v3,v199] (.node [v81,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v80,v471,v0,v1,v2,v3] (.node [v80,v584,v0,v1,v2,v3] (.node [v618,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v80,v101,v0,v1,v2,v132] (.node [v80,v101,v0,v1,v2,v3] .nil .nil) .nil)))) (.node [v79,v0,v229,v2,v3,v4] (.node [v619,v0,v1,v2,v3,v4] (.node [v80,v0,v1,v2,v3,v167] (.node [v80,v0,v1,v2,v3,v4] (.node [v80,v0,v1,v2,v3,v173] .nil .nil) .nil) (.node [v80,v0,v1,v2,v3,v132] (.node [v80,v0,v1,v2,v3,v175] .nil .nil) .nil)) (.node [v79,v161,v0,v1,v2,v4] (.node [v79,v101,v0,v1,v2,v3] (.node [v79,v114,v0,v1,v2,v3] .nil .nil) .nil) (.node [v79,v232,v0,v2,v3,v4] (.node [v79,v221,v1,v3,v4,v231] .nil .nil) .nil))) (.node [v83,v101,v0,v1,v2,v3] (.node [v79,v0,v1,v2,v3,v4] (.node [v79,v0,v1,v2,v3,v228] (.node [v79,v0,v1,v2,v227,v4] .nil .nil) .nil) (.node [v83,v113,v0,v1,v2,v3] (.node [v79,v0,v1,v2,v3,v132] .nil .nil) .nil)) (.node [v83,v195,v0,v1,v3,v4] (.node [v83,v170,v2,v3,v4,v183] (.node [v83,v164,v0,v1,v2,v4] .nil .nil) .nil) (.node [v83,v0,v1,v2,v181,v4] (.node [v83,v0,v1,v180,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllr : everyKey (rowOK 4 tree_4) tree_5llrllr = true := by decide +kernel
def tree_5llrll : BinaryTree (List W) := .node [v612,v0,v1,v2,v3,v253] tree_5llrlll tree_5llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by
  change (_ && everyKey _ tree_5llrlll && everyKey _ tree_5llrllr) = true
  rw [ok_tree_5llrlll, ok_tree_5llrllr]
  decide +kernel
def tree_5llrlrl : BinaryTree (List W) := (.node [v620,v0,v1,v2,v3,v5] (.node [v621,v0,v1,v2,v3,v132] (.node [v622,v0,v1,v2,v3,v4] (.node [v623,v0,v1,v2,v3,v4] (.node [v83,v0,v1,v2,v3,v132] (.node [v83,v0,v1,v2,v3,v4] .nil .nil) (.node [v624,v0,v1,v2,v3,v4] .nil .nil)) (.node [v625,v0,v1,v2,v3,v132] (.node [v625,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v626,v0,v1,v2,v3,v4] (.node [v627,v0,v1,v2,v3,v132] (.node [v627,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v621,v0,v1,v2,v3,v4] (.node [v628,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v629,v630,v0,v2,v3,v5] (.node [v631,v0,v1,v2,v3,v173] (.node [v584,v0,v1,v2,v357,v3] (.node [v632,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v631,v633,v1,v2,v3,v5] (.node [v631,v0,v1,v2,v3,v175] .nil .nil) .nil)) (.node [v634,v78,v0,v1,v3,v5] (.node [v629,v0,v1,v2,v3,v175] (.node [v629,v0,v1,v2,v3,v173] .nil .nil) .nil) (.node [v635,v0,v1,v2,v3,v5] (.node [v636,v0,v1,v2,v3,v5] .nil .nil) .nil)))) (.node [v637,v0,v31,v2,v3,v5] (.node [v77,v0,v1,v2,v3,v4] (.node [v638,v0,v1,v2,v3,v5] (.node [v638,v164,v0,v1,v2,v5] (.node [v638,v161,v0,v1,v2,v5] .nil .nil) .nil) (.node [v639,v0,v1,v2,v3,v4] (.node [v640,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v641,v0,v1,v2,v3,v173] (.node [v641,v0,v1,v42,v3,v5] (.node [v77,v0,v1,v2,v3,v132] .nil .nil) .nil) (.node [v642,v0,v1,v2,v3,v173] (.node [v643,v0,v1,v2,v3,v173] .nil .nil) .nil))) (.node [v84,v264,v1,v2,v3,v173] (.node [v84,v74,v0,v1,v2,v3] (.node [v644,v0,v1,v2,v3,v4] (.node [v645,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v84,v153,v528,v1,v2,v3] (.node [v84,v120,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v84,v0,v1,v2,v3,v23] (.node [v84,v0,v1,v2,v3,v173] (.node [v84,v0,v1,v12,v2,v3] .nil .nil) .nil) (.node [v84,v0,v1,v2,v3,v204] (.node [v84,v0,v1,v2,v3,v319] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrl : everyKey (rowOK 4 tree_4) tree_5llrlrl = true := by decide +kernel
def tree_5llrlrr : BinaryTree (List W) := (.node [v646,v0,v1,v2,v3,v4] (.node [v84,v528,v1,v2,v3,v33] (.node [v84,v647,v1,v2,v3,v5] (.node [v84,v0,v1,v2,v3,v129] (.node [v84,v0,v1,v2,v3,v265] (.node [v84,v0,v1,v2,v3,v449] .nil .nil) (.node [v84,v0,v1,v2,v3,v175] .nil .nil)) (.node [v84,v648,v1,v2,v3,v5] (.node [v84,v649,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v84,v528,v1,v2,v3,v452] (.node [v84,v528,v1,v2,v3,v173] (.node [v84,v528,v1,v150,v2,v3] .nil .nil) .nil) (.node [v84,v528,v1,v2,v3,v451] (.node [v84,v528,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v87,v0,v1,v2,v3,v23] (.node [v650,v153,v0,v1,v2,v3] (.node [v84,v633,v1,v2,v3,v5] (.node [v84,v67,v1,v2,v3,v5] .nil .nil) .nil) (.node [v651,v0,v1,v2,v3,v5] (.node [v650,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v652,v498,v1,v2,v3,v4] (.node [v652,v653,v1,v2,v3,v4] (.node [v652,v264,v1,v2,v3,v173] .nil .nil) .nil) (.node [v654,v0,v1,v2,v3,v4] (.node [v655,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v76,v59,v0,v2,v3,v5] (.node [v76,v530,v0,v2,v3,v173] (.node [v76,v120,v0,v1,v2,v3] (.node [v76,v74,v0,v1,v2,v3] (.node [v656,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v76,v530,v0,v150,v2,v3] (.node [v76,v153,v530,v0,v2,v3] .nil .nil) .nil)) (.node [v76,v530,v0,v2,v3,v242] (.node [v76,v530,v0,v2,v3,v5] (.node [v76,v530,v0,v2,v3,v240] .nil .nil) .nil) (.node [v76,v630,v0,v2,v3,v5] (.node [v76,v530,v0,v2,v3,v33] .nil .nil) .nil))) (.node [v76,v0,v1,v2,v3,v319] (.node [v76,v0,v1,v66,v3,v5] (.node [v76,v0,v1,v12,v2,v3] (.node [v76,v0,v31,v2,v3,v173] .nil .nil) .nil) (.node [v76,v0,v1,v2,v3,v23] (.node [v76,v0,v1,v2,v3,v173] .nil .nil) .nil)) (.node [v76,v0,v1,v2,v3,v243] (.node [v76,v0,v1,v2,v3,v452] (.node [v76,v0,v1,v2,v3,v204] .nil .nil) .nil) (.node [v76,v0,v1,v2,v3,v175] (.node [v76,v0,v1,v2,v3,v313] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrr : everyKey (rowOK 4 tree_4) tree_5llrlrr = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := .node [v84,v0,v1,v2,v3,v240] tree_5llrlrl tree_5llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by
  change (_ && everyKey _ tree_5llrlrl && everyKey _ tree_5llrlrr) = true
  rw [ok_tree_5llrlrl, ok_tree_5llrlrr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v83,v0,v1,v2,v3,v185] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrll : BinaryTree (List W) := (.node [v92,v89,v0,v1,v2,v3] (.node [v657,v0,v1,v2,v3,v4] (.node [v658,v0,v1,v2,v3,v5] (.node [v659,v0,v1,v2,v3,v5] (.node [v76,v0,v660,v2,v3,v5] (.node [v76,v0,v661,v2,v3,v5] .nil .nil) (.node [v76,v0,v662,v2,v3,v5] .nil .nil)) (.node [v663,v0,v1,v2,v3,v5] (.node [v663,v153,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v664,v514,v0,v2,v3,v4] (.node [v664,v665,v0,v2,v3,v4] (.node [v94,v0,v1,v2,v3,v23] .nil .nil) .nil) (.node [v666,v0,v1,v2,v3,v4] (.node [v664,v0,v31,v2,v3,v173] .nil .nil) .nil))) (.node [v92,v91,v0,v1,v3,v173] (.node [v92,v153,v91,v0,v1,v3] (.node [v667,v89,v0,v1,v2,v3] (.node [v668,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v92,v91,v0,v1,v203,v3] (.node [v92,v91,v0,v1,v150,v3] .nil .nil) .nil)) (.node [v92,v91,v0,v1,v3,v206] (.node [v92,v91,v0,v1,v3,v5] (.node [v92,v91,v0,v1,v3,v204] .nil .nil) .nil) (.node [v92,v91,v0,v1,v3,v33] (.node [v92,v91,v0,v1,v3,v205] .nil .nil) .nil)))) (.node [v74,v669,v0,v1,v3,v4] (.node [v92,v0,v1,v97,v3,v5] (.node [v92,v0,v40,v2,v3,v5] (.node [v92,v19,v0,v1,v3,v5] (.node [v92,v78,v0,v1,v3,v5] .nil .nil) .nil) (.node [v92,v0,v1,v2,v3,v23] (.node [v92,v0,v1,v318,v3,v4] .nil .nil) .nil)) (.node [v670,v0,v1,v2,v3,v5] (.node [v671,v0,v1,v2,v3,v5] (.node [v92,v0,v1,v75,v3,v5] .nil .nil) .nil) (.node [v74,v101,v0,v1,v2,v3] (.node [v90,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v74,v531,v0,v1,v3,v4] (.node [v74,v91,v0,v1,v3,v173] (.node [v74,v91,v0,v1,v3] (.node [v74,v91,v0,v1,v2,v3] .nil .nil) .nil) (.node [v74,v91,v0,v1,v3,v5] (.node [v74,v91,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v74,v0,v1,v12,v3,v4] (.node [v74,v0,v31,v1,v2,v3] (.node [v74,v264,v0,v1,v2,v3] .nil .nil) .nil) (.node [v74,v0,v1,v150,v3,v4] (.node [v74,v0,v1,v42,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrll : everyKey (rowOK 4 tree_4) tree_5llrrll = true := by decide +kernel
def tree_5llrrlr : BinaryTree (List W) := (.node [v100,v101,v0,v1,v2,v176] (.node [v102,v0,v1,v150,v2,v3] (.node [v672,v0,v1,v150,v2,v3] (.node [v103,v0,v1,v2,v3,v173] (.node [v74,v0,v1,v2,v3,v341] (.node [v74,v0,v1,v2,v3,v4] .nil .nil) (.node [v74,v0,v1,v2,v3,v132] .nil .nil)) (.node [v103,v0,v1,v2,v3,v341] (.node [v103,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v673,v0,v1,v2,v3,v5] (.node [v674,v0,v1,v2,v3,v5] (.node [v672,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v102,v0,v8,v288,v3,v5] (.node [v102,v153,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v102,v0,v1,v2,v3,v33] (.node [v102,v0,v1,v2,v3,v675] (.node [v102,v0,v1,v2,v3,v173] (.node [v102,v0,v1,v2,v251,v3] .nil .nil) .nil) (.node [v102,v0,v1,v2,v3,v676] (.node [v102,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v100,v101,v153,v0,v1,v2] (.node [v100,v120,v101,v0,v1,v2] (.node [v677,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v100,v101,v0,v1,v2,v173] (.node [v100,v101,v0,v1,v150,v2] .nil .nil) .nil)))) (.node [v678,v153,v0,v1,v2,v4] (.node [v100,v0,v1,v2,v182,v4] (.node [v100,v101,v0,v1,v2,v33] (.node [v100,v101,v0,v1,v2,v178] (.node [v100,v101,v0,v1,v2,v5] .nil .nil) .nil) (.node [v100,v0,v1,v2,v3,v23] (.node [v100,v16,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v678,v120,v0,v1,v2,v4] (.node [v679,v0,v1,v2,v3,v4] (.node [v106,v0,v1,v2,v3,v23] .nil .nil) .nil) (.node [v678,v101,v0,v1,v2,v5] (.node [v678,v101,v0,v1,v2,v173] .nil .nil) .nil))) (.node [v471,v0,v40,v2,v3,v5] (.node [v105,v0,v1,v2,v3,v132] (.node [v105,v0,v1,v2,v3,v4] (.node [v105,v0,v1,v2,v3,v173] .nil .nil) .nil) (.node [v471,v89,v0,v1,v2,v3] (.node [v471,v169,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v471,v0,v1,v2,v3,v23] (.node [v471,v0,v1,v2,v3,v151] (.node [v471,v0,v1,v2,v357,v3] .nil .nil) .nil) (.node [v471,v0,v1,v2,v3,v242] (.node [v471,v0,v1,v2,v3,v451] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrlr : everyKey (rowOK 4 tree_4) tree_5llrrlr = true := by decide +kernel
def tree_5llrrl : BinaryTree (List W) := .node [v74,v0,v1,v2,v3,v23] tree_5llrrll tree_5llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by
  change (_ && everyKey _ tree_5llrrll && everyKey _ tree_5llrrlr) = true
  rw [ok_tree_5llrrll, ok_tree_5llrrlr]
  decide +kernel
def tree_5llrrrl : BinaryTree (List W) := (.node [v98,v0,v1,v2,v3,v173] (.node [v109,v680,v1,v2,v3,v681] (.node [v682,v0,v1,v2,v3,v5] (.node [v683,v0,v1,v2,v3,v257] (.node [v684,v0,v1,v2,v3,v5] (.node [v685,v0,v1,v2,v3,v5] .nil .nil) (.node [v683,v0,v1,v2,v3,v5] .nil .nil)) (.node [v686,v0,v1,v2,v3,v461] (.node [v686,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v687,v0,v1,v2,v3,v5] (.node [v687,v0,v1,v150,v2,v3] (.node [v682,v0,v1,v2,v3,v459] .nil .nil) .nil) (.node [v109,v153,v0,v1,v2,v3] (.node [v688,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v689,v0,v1,v2,v3,v5] (.node [v109,v0,v1,v2,v3,v5] (.node [v109,v0,v1,v2,v3,v173] (.node [v109,v0,v1,v150,v2,v3] .nil .nil) .nil) (.node [v109,v0,v1,v2,v3,v33] (.node [v109,v0,v1,v2,v3,v451] .nil .nil) .nil)) (.node [v98,v0,v323,v2,v3,v690] (.node [v98,v191,v0,v1,v3,v5] (.node [v98,v153,v0,v1,v2,v3] .nil .nil) .nil) (.node [v98,v0,v1,v236,v3,v5] (.node [v98,v0,v1,v150,v2,v3] .nil .nil) .nil)))) (.node [v114,v0,v229,v2,v3,v5] (.node [v691,v0,v1,v2,v3,v173] (.node [v98,v0,v1,v2,v3,v33] (.node [v98,v0,v1,v2,v3,v242] (.node [v98,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v692,v0,v1,v2,v3,v173] (.node [v693,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v114,v161,v0,v1,v2,v5] (.node [v114,v153,v0,v1,v2,v3] (.node [v694,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v114,v232,v0,v2,v3,v5] (.node [v114,v221,v1,v3,v5,v231] .nil .nil) .nil))) (.node [v114,v0,v1,v2,v3,v5] (.node [v114,v0,v1,v2,v3,v173] (.node [v114,v0,v1,v2,v227,v5] (.node [v114,v0,v1,v150,v2,v3] .nil .nil) .nil) (.node [v114,v0,v1,v2,v3,v458] (.node [v114,v0,v1,v2,v3,v695] .nil .nil) .nil)) (.node [v113,v153,v0,v1,v2,v3] (.node [v114,v0,v1,v2,v3,v33] (.node [v114,v0,v1,v2,v3,v696] .nil .nil) .nil) (.node [v113,v170,v2,v3,v5,v183] (.node [v113,v164,v0,v1,v2,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrl : everyKey (rowOK 4 tree_4) tree_5llrrrl = true := by decide +kernel
def tree_5llrrrr : BinaryTree (List W) := (.node [v169,v0,v1,v2,v3,v697] (.node [v698,v0,v1,v2,v3,v33] (.node [v113,v0,v1,v2,v3,v5] (.node [v113,v0,v1,v2,v3,v173] (.node [v113,v0,v1,v180,v3,v5] (.node [v113,v0,v1,v150,v2,v3] .nil .nil) (.node [v113,v0,v1,v2,v181,v5] .nil .nil)) (.node [v113,v0,v1,v2,v3,v184] (.node [v113,v0,v1,v2,v3,v699] .nil .nil) .nil)) (.node [v700,v0,v1,v2,v3,v5] (.node [v113,v0,v1,v2,v3,v33] (.node [v113,v0,v1,v2,v3,v701] .nil .nil) .nil) (.node [v698,v0,v1,v2,v3,v5] (.node [v702,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v703,v0,v1,v2,v3,v4] (.node [v704,v0,v1,v2,v3,v5] (.node [v705,v0,v1,v2,v3,v5] (.node [v706,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v707,v0,v1,v2,v3,v5] (.node [v704,v0,v1,v2,v3,v33] .nil .nil) .nil)) (.node [v169,v0,v1,v2,v3,v173] (.node [v169,v0,v1,v2,v3] (.node [v708,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v169,v0,v1,v2,v3,v5] (.node [v169,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v131,v120,v0,v1,v2,v3] (.node [v124,v0,v1,v2,v3,v173] (.node [v709,v0,v1,v338,v3,v4] (.node [v710,v0,v1,v2,v3,v4] (.node [v711,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v124,v0,v1,v128,v3,v5] (.node [v124,v120,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v712,v0,v1,v2,v3,v4] (.node [v123,v0,v1,v2,v3,v4] (.node [v123,v101,v0,v1,v2,v3] .nil .nil) .nil) (.node [v713,v0,v714,v2,v3,v5] (.node [v715,v0,v716,v2,v3,v4] .nil .nil) .nil))) (.node [v130,v0,v1,v2,v3,v23] (.node [v717,v718,v1,v2,v3,v4] (.node [v131,v719,v1,v2,v3,v5] (.node [v131,v0,v1,v2,v3,v173] .nil .nil) .nil) (.node [v130,v153,v133,v1,v2,v4] (.node [v130,v101,v133,v1,v2,v5] .nil .nil) .nil)) (.node [v130,v443,v133,v1,v2,v5] (.node [v130,v0,v1,v2,v132,v33] (.node [v130,v0,v1,v2,v4,v129] .nil .nil) .nil) (.node [v130,v720,v1,v2,v4,v5] (.node [v130,v442,v133,v1,v2,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrr : everyKey (rowOK 4 tree_4) tree_5llrrrr = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := .node [v113,v195,v0,v1,v3,v5] tree_5llrrrl tree_5llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by
  change (_ && everyKey _ tree_5llrrrl && everyKey _ tree_5llrrrr) = true
  rw [ok_tree_5llrrrl, ok_tree_5llrrrr]
  decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v471,v0,v1,v2,v3,v205] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v76,v0,v1,v2,v3,v129] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v68,v0,v1,v2,v3,v721] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrlllll : BinaryTree (List W) := (.node [v121,v0,v722,v2,v3,v5] (.node [v130,v133,v1,v2,v132,v5] (.node [v130,v133,v1,v2,v4,v447] (.node [v130,v133,v1,v2,v173,v4] (.node [v130,v133,v1,v150,v2,v4] .nil .nil) (.node [v130,v133,v1,v2,v4,v5] .nil .nil)) (.node [v130,v133,v1,v2,v448,v5] (.node [v130,v133,v1,v2,v4,v33] .nil .nil) .nil)) (.node [v723,v261,v1,v2,v3,v5] (.node [v724,v725,v1,v2,v3,v4] (.node [v130,v50,v1,v2,v4,v5] .nil .nil) .nil) (.node [v121,v0,v1,v2,v3,v173] (.node [v121,v120,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v137,v138,v0,v244,v2,v4] (.node [v137,v153,v138,v0,v2,v4] (.node [v137,v101,v138,v0,v2,v5] (.node [v726,v0,v727,v2,v3,v4] .nil .nil) .nil) (.node [v137,v138,v0,v248,v2,v5] (.node [v137,v138,v0,v245,v4,v5] .nil .nil) .nil)) (.node [v137,v138,v0,v2,v4,v5] (.node [v137,v138,v0,v2,v173,v4] (.node [v137,v138,v0,v150,v2,v4] .nil .nil) .nil) (.node [v137,v138,v0,v2,v4,v33] (.node [v137,v138,v0,v2,v4,v249] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllll : everyKey (rowOK 4 tree_4) tree_5lrlllll = true := by decide +kernel
def tree_5lrllllr : BinaryTree (List W) := (.node [v18,v101,v0,v1,v2,v3] (.node [v137,v0,v245,v3,v4,v5] (.node [v137,v728,v0,v2,v4,v5] (.node [v137,v138,v0,v45,v4,v5] (.node [v137,v138,v0,v2,v132,v5] .nil .nil) (.node [v137,v29,v0,v2,v4,v5] .nil .nil)) (.node [v137,v0,v8,v150,v3,v4] (.node [v137,v729,v0,v2,v4,v5] .nil .nil) .nil)) (.node [v137,v0,v180,v3,v4,v5] (.node [v137,v0,v730,v2,v4,v5] (.node [v137,v0,v1,v2,v3,v23] .nil .nil) .nil) (.node [v137,v0,v2,v51,v4,v5] (.node [v137,v0,v2,v181,v4,v5] .nil .nil) .nil))) (.node [v139,v20,v0,v1,v3,v4] (.node [v136,v0,v1,v46,v3,v5] (.node [v731,v0,v1,v2,v3,v4] (.node [v18,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v139,v101,v0,v1,v2,v3] (.node [v139,v134,v135,v0,v1,v4] .nil .nil) .nil)) (.node [v139,v0,v1,v338,v3,v4] (.node [v139,v0,v8,v1,v3,v4] (.node [v139,v732,v0,v1,v2,v4] .nil .nil) .nil) (.node [v139,v0,v1,v2,v3,v132] (.node [v139,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllllr : everyKey (rowOK 4 tree_4) tree_5lrllllr = true := by decide +kernel
def tree_5lrllll : BinaryTree (List W) := .node [v137,v138,v0,v2,v254,v5] tree_5lrlllll tree_5lrllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllll : everyKey (rowOK 4 tree_4) tree_5lrllll = true := by
  change (_ && everyKey _ tree_5lrlllll && everyKey _ tree_5lrllllr) = true
  rw [ok_tree_5lrlllll, ok_tree_5lrllllr]
  decide +kernel
def tree_5lrlllr : BinaryTree (List W) := (.node [v134,v0,v1,v318,v3,v4] (.node [v134,v135,v0,v1,v4,v5] (.node [v134,v153,v135,v0,v1,v4] (.node [v733,v0,v1,v2,v3,v4] (.node [v734,v0,v1,v2,v3,v4] (.node [v139,v0,v1,v735,v3,v4] .nil .nil) (.node [v736,v0,v1,v2,v3,v4] .nil .nil)) (.node [v134,v101,v135,v0,v1,v5] (.node [v737,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v134,v135,v0,v1,v208,v5] (.node [v134,v135,v0,v1,v150,v4] (.node [v134,v135,v0,v212,v4,v5] .nil .nil) .nil) (.node [v134,v135,v0,v1,v173,v4] (.node [v134,v135,v0,v1,v217,v4] .nil .nil) .nil))) (.node [v134,v21,v0,v1,v4,v5] (.node [v134,v135,v0,v1,v218,v5] (.node [v134,v135,v0,v1,v4,v33] (.node [v134,v135,v0,v1,v4,v215] .nil .nil) .nil) (.node [v134,v135,v0,v52,v4,v5] (.node [v134,v135,v0,v1,v132,v5] .nil .nil) .nil)) (.node [v134,v0,v212,v3,v4,v5] (.node [v134,v729,v0,v1,v4,v5] (.node [v134,v738,v0,v1,v4,v5] .nil .nil) .nil) (.node [v134,v0,v1,v338,v3,v4] (.node [v134,v0,v229,v3,v4,v5] .nil .nil) .nil)))) (.node [v120,v101,v0,v1,v2,v3] (.node [v134,v0,v1,v227,v4,v5] (.node [v134,v0,v1,v2,v160,v4] (.node [v134,v0,v1,v2,v3,v25] (.node [v134,v0,v1,v2,v3,v23] .nil .nil) .nil) (.node [v134,v0,v1,v739,v4,v5] (.node [v134,v0,v1,v2,v182,v4] .nil .nil) .nil)) (.node [v740,v0,v1,v2,v3,v4] (.node [v741,v0,v1,v150,v3,v4] (.node [v134,v0,v1,v38,v4,v5] .nil .nil) .nil) (.node [v742,v0,v1,v2,v3,v4] (.node [v743,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v120,v264,v0,v1,v2,v3] (.node [v120,v156,v0,v1,v2,v3] (.node [v120,v101,v0,v1,v2,v132] (.node [v120,v101,v0,v1,v2,v129] .nil .nil) .nil) (.node [v120,v261,v0,v1,v2,v3] (.node [v120,v91,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v120,v0,v1,v2,v46,v3] (.node [v120,v0,v31,v1,v2,v3] (.node [v120,v0,v714,v1,v2,v3] .nil .nil) .nil) (.node [v120,v0,v1,v2,v3,v151] (.node [v120,v0,v1,v2,v357,v3] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllr : everyKey (rowOK 4 tree_4) tree_5lrlllr = true := by decide +kernel
def tree_5lrlll : BinaryTree (List W) := .node [v139,v0,v1,v2,v182,v4] tree_5lrllll tree_5lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by
  change (_ && everyKey _ tree_5lrllll && everyKey _ tree_5lrlllr) = true
  rw [ok_tree_5lrllll, ok_tree_5lrlllr]
  decide +kernel
def tree_5lrllrl : BinaryTree (List W) := (.node [v101,v153,v0,v1,v2,v33] (.node [v107,v0,v1,v2,v3,v23] (.node [v744,v0,v1,v2,v3,v4] (.node [v120,v0,v1,v2,v3,v745] (.node [v120,v0,v1,v2,v3,v341] (.node [v120,v0,v1,v2,v3,v746] .nil .nil) (.node [v120,v0,v1,v2,v3,v132] .nil .nil)) (.node [v120,v0,v1,v2,v4,v129] (.node [v120,v0,v1,v2,v3,v697] .nil .nil) .nil)) (.node [v107,v101,v0,v1,v2,v3] (.node [v747,v0,v1,v2,v3,v4] (.node [v748,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v107,v0,v1,v2,v3,v160] (.node [v107,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v749,v0,v1,v2,v3,v5] (.node [v148,v0,v1,v2,v3,v5] (.node [v107,v0,v1,v2,v3,v5] (.node [v107,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v749,v161,v0,v1,v2,v5] (.node [v750,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v751,v0,v1,v2,v3,v5] (.node [v752,v0,v1,v2,v3,v5] (.node [v752,v164,v0,v1,v2,v5] .nil .nil) .nil) (.node [v101,v153,v0,v1,v2,v132] (.node [v101,v153,v0,v1,v2,v3] .nil .nil) .nil)))) (.node [v101,v191,v0,v1,v3,v5] (.node [v101,v20,v0,v1,v150,v3] (.node [v101,v16,v0,v1,v2,v5] (.node [v101,v164,v0,v1,v2,v5] (.node [v101,v161,v0,v1,v2,v5] .nil .nil) .nil) (.node [v101,v20,v172,v0,v3,v5] (.node [v101,v174,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v101,v753,v0,v1,v2,v5] (.node [v101,v170,v2,v3,v5,v183] (.node [v101,v754,v0,v1,v3,v5] .nil .nil) .nil) (.node [v101,v192,v0,v1,v3,v5] (.node [v101,v89,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v101,v221,v1,v3,v5,v231] (.node [v101,v755,v0,v1,v2,v3] (.node [v101,v195,v0,v1,v3,v5] (.node [v101,v193,v194,v1,v3,v5] .nil .nil) .nil) (.node [v101,v756,v0,v2,v3,v5] (.node [v101,v213,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v101,v234,v235,v2,v3,v5] (.node [v101,v200,v0,v2,v3,v5] (.node [v101,v757,v0,v1,v2,v5] .nil .nil) .nil) (.node [v101,v758,v0,v1,v2,v3] (.node [v101,v232,v0,v2,v3,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrl : everyKey (rowOK 4 tree_4) tree_5lrllrl = true := by decide +kernel
def tree_5lrllrr : BinaryTree (List W) := (.node [v101,v0,v1,v338,v2,v3] (.node [v101,v0,v245,v1,v3,v5] (.node [v101,v0,v8,v1,v150,v3] (.node [v101,v0,v759,v1,v2,v3] (.node [v101,v760,v0,v1,v2,v5] (.node [v101,v258,v1,v2,v259,v5] .nil .nil) (.node [v101,v680,v1,v2,v3,v681] .nil .nil)) (.node [v101,v0,v761,v1,v2,v5] (.node [v101,v0,v442,v1,v2,v3] .nil .nil) .nil)) (.node [v101,v0,v212,v2,v3,v5] (.node [v101,v0,v6,v2,v3,v5] (.node [v101,v0,v8,v288,v3,v5] .nil .nil) .nil) (.node [v101,v0,v122,v1,v3,v5] (.node [v101,v0,v302,v2,v3,v5] .nil .nil) .nil))) (.node [v101,v0,v40,v2,v3,v5] (.node [v101,v0,v445,v1,v2,v3] (.node [v101,v0,v762,v1,v2,v3] (.node [v101,v0,v305,v1,v3,v5] .nil .nil) .nil) (.node [v101,v0,v763,v1,v2,v5] (.node [v101,v0,v309,v2,v310,v5] .nil .nil) .nil)) (.node [v101,v0,v1,v764,v2,v3] (.node [v101,v0,v229,v2,v3,v5] (.node [v101,v0,v323,v2,v3,v690] .nil .nil) .nil) (.node [v101,v0,v1,v330,v331,v5] (.node [v101,v0,v1,v244,v2,v3] .nil .nil) .nil)))) (.node [v101,v0,v1,v236,v3,v5] (.node [v101,v0,v1,v150,v2,v3] (.node [v101,v0,v1,v765,v2,v5] (.node [v101,v0,v1,v125,v2,v3] (.node [v101,v0,v1,v128,v150,v3] .nil .nil) .nil) (.node [v101,v0,v1,v66,v3,v5] (.node [v101,v0,v1,v12,v2,v3] .nil .nil) .nil)) (.node [v101,v0,v1,v150,v3,v766] (.node [v101,v0,v1,v150,v46,v3] (.node [v101,v0,v1,v150,v2,v132] .nil .nil) .nil) (.node [v101,v0,v1,v225,v2,v3] (.node [v101,v0,v1,v455,v2,v3] .nil .nil) .nil))) (.node [v101,v0,v1,v180,v3,v5] (.node [v101,v0,v1,v17,v3] (.node [v101,v0,v1,v17,v2,v3] (.node [v101,v0,v1,v318,v2,v3] .nil .nil) .nil) (.node [v101,v0,v1,v17,v3,v5] (.node [v101,v0,v1,v17,v3,v4] .nil .nil) .nil)) (.node [v101,v0,v1,v2,v217,v3] (.node [v101,v0,v1,v2,v767,v3] (.node [v101,v0,v1,v2,v203,v3] .nil .nil) .nil) (.node [v101,v0,v1,v2,v255,v3] (.node [v101,v0,v1,v2,v457,v3] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrr : everyKey (rowOK 4 tree_4) tree_5lrllrr = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := .node [v101,v246,v0,v1,v2,v3] tree_5lrllrl tree_5lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by
  change (_ && everyKey _ tree_5lrllrl && everyKey _ tree_5lrllrr) = true
  rw [ok_tree_5lrllrl, ok_tree_5lrllrr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v120,v0,v1,v2,v3,v4] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrlll : BinaryTree (List W) := (.node [v101,v0,v1,v2,v3,v319] (.node [v101,v0,v1,v2,v3,v151] (.node [v101,v0,v1,v2,v227,v5] (.node [v101,v0,v1,v2,v768,v33] (.node [v101,v0,v1,v2,v357,v3] .nil .nil) (.node [v101,v0,v1,v2,v473,v5] .nil .nil)) (.node [v101,v0,v1,v2,v3,v160] (.node [v101,v0,v1,v2,v181,v5] .nil .nil) .nil)) (.node [v101,v0,v1,v2,v3,v182] (.node [v101,v0,v1,v2,v3,v769] (.node [v101,v0,v1,v2,v3,v216] .nil .nil) .nil) (.node [v101,v0,v1,v2,v3,v23] (.node [v101,v0,v1,v2,v3,v173] .nil .nil) .nil))) (.node [v101,v0,v1,v2,v3,v243] (.node [v101,v0,v1,v2,v3,v240] (.node [v101,v0,v1,v2,v3,v204] (.node [v101,v0,v1,v2,v3,v176] .nil .nil) .nil) (.node [v101,v0,v1,v2,v3,v452] (.node [v101,v0,v1,v2,v3,v449] .nil .nil) .nil)) (.node [v101,v0,v1,v2,v3,v129] (.node [v101,v0,v1,v2,v3,v175] (.node [v101,v0,v1,v2,v3,v202] .nil .nil) .nil) (.node [v101,v0,v1,v2,v3,v184] (.node [v101,v0,v1,v2,v3,v458] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlll : everyKey (rowOK 4 tree_4) tree_5lrlrlll = true := by decide +kernel
def tree_5lrlrllr : BinaryTree (List W) := (.node [v101,v0,v1,v2,v3,v770] (.node [v101,v0,v1,v2,v3,v461] (.node [v101,v0,v1,v2,v3,v178] (.node [v101,v0,v1,v2,v3,v242] (.node [v101,v0,v1,v2,v3,v451] .nil .nil) (.node [v101,v0,v1,v2,v3,v206] .nil .nil)) (.node [v101,v0,v1,v2,v3,v257] (.node [v101,v0,v1,v2,v3,v771] .nil .nil) .nil)) (.node [v101,v0,v1,v2,v3,v459] (.node [v101,v0,v1,v2,v3,v205] (.node [v101,v0,v1,v2,v3,v215] .nil .nil) .nil) (.node [v101,v0,v1,v2,v3,v444] (.node [v101,v0,v1,v2,v3,v249] .nil .nil) .nil))) (.node [v101,v0,v1,v2,v3,v177] (.node [v101,v0,v1,v2,v3,v772] (.node [v101,v0,v1,v2,v3,v286] (.node [v101,v0,v1,v2,v3,v447] .nil .nil) .nil) (.node [v101,v0,v1,v2,v3,v773] (.node [v101,v0,v1,v2,v3,v219] .nil .nil) .nil)) (.node [v101,v0,v1,v2,v151,v4] (.node [v101,v0,v1,v2,v151] (.node [v101,v0,v1,v2,v3,v33] .nil .nil) .nil) (.node [v101,v0,v1,v2,v774,v5] (.node [v101,v0,v1,v2,v151,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrllr : everyKey (rowOK 4 tree_4) tree_5lrlrllr = true := by decide +kernel
def tree_5lrlrll : BinaryTree (List W) := .node [v101,v0,v1,v2,v3,v5] tree_5lrlrlll tree_5lrlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrll : everyKey (rowOK 4 tree_4) tree_5lrlrll = true := by
  change (_ && everyKey _ tree_5lrlrlll && everyKey _ tree_5lrlrllr) = true
  rw [ok_tree_5lrlrlll, ok_tree_5lrlrllr]
  decide +kernel
def tree_5lrlrlr : BinaryTree (List W) := (.node [v775,v0,v1,v2,v3,v5] (.node [v101,v0,v1,v144,v3,v5] (.node [v101,v0,v1,v2,v4,v129] (.node [v101,v0,v1,v2,v776,v5] (.node [v101,v0,v1,v2,v777,v5] (.node [v101,v0,v1,v2,v778,v5] .nil .nil) (.node [v101,v0,v1,v2,v426,v5] .nil .nil)) (.node [v101,v0,v1,v2,v173,v132] (.node [v101,v0,v1,v2,v173,v129] .nil .nil) .nil)) (.node [v101,v0,v1,v2,v129,v5] (.node [v101,v0,v1,v2,v129] (.node [v101,v0,v1,v2,v175,v132] .nil .nil) .nil) (.node [v101,v0,v1,v2,v132,v33] (.node [v101,v0,v1,v2,v132,v5] .nil .nil) .nil))) (.node [v779,v0,v1,v2,v3,v5] (.node [v101,v0,v52,v2,v3,v5] (.node [v101,v0,v1,v3,v38,v5] (.node [v101,v0,v1,v45,v3,v5] .nil .nil) .nil) (.node [v779,v0,v1,v2,v181,v5] (.node [v101,v0,v2,v3,v51,v5] .nil .nil) .nil)) (.node [v159,v0,v1,v2,v3,v5] (.node [v780,v0,v1,v2,v3,v5] (.node [v780,v0,v1,v2,v227,v5] .nil .nil) .nil) (.node [v781,v0,v1,v2,v3,v5] (.node [v782,v0,v1,v2,v3,v5] .nil .nil) .nil)))) (.node [v783,v0,v1,v2,v3,v4] (.node [v156,v0,v1,v150,v2,v3] (.node [v532,v0,v1,v2,v3,v5] (.node [v784,v0,v1,v2,v3,v5] (.node [v785,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v156,v153,v0,v1,v2,v3] (.node [v157,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v156,v0,v1,v2,v3,v5] (.node [v156,v0,v1,v2,v3,v173] (.node [v156,v0,v1,v2,v768,v33] .nil .nil) .nil) (.node [v786,v0,v1,v2,v3,v5] (.node [v156,v0,v1,v2,v3,v33] .nil .nil) .nil))) (.node [v787,v0,v1,v2,v3,v4] (.node [v788,v0,v1,v2,v3,v4] (.node [v788,v161,v0,v1,v2,v4] (.node [v789,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v790,v0,v1,v2,v3,v4] (.node [v790,v164,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v153,v164,v0,v1,v2,v4] (.node [v153,v161,v0,v1,v2,v4] (.node [v791,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v153,v20,v172,v0,v3,v4] (.node [v153,v146,v0,v1,v2,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlr : everyKey (rowOK 4 tree_4) tree_5lrlrlr = true := by decide +kernel
def tree_5lrlrl : BinaryTree (List W) := .node [v101,v0,v1,v2,v792,v5] tree_5lrlrll tree_5lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by
  change (_ && everyKey _ tree_5lrlrll && everyKey _ tree_5lrlrlr) = true
  rw [ok_tree_5lrlrll, ok_tree_5lrlrlr]
  decide +kernel
def tree_5lrlrrl : BinaryTree (List W) := (.node [v153,v0,v245,v1,v3,v4] (.node [v153,v232,v0,v2,v3,v4] (.node [v153,v226,v0,v1,v2,v3] (.node [v153,v191,v0,v1,v3,v4] (.node [v153,v732,v0,v1,v2,v4] (.node [v153,v170,v2,v3,v4,v183] .nil .nil) (.node [v153,v192,v0,v1,v3,v4] .nil .nil)) (.node [v153,v195,v0,v1,v3,v4] (.node [v153,v193,v194,v1,v3,v4] .nil .nil) .nil)) (.node [v153,v793,v0,v1,v2,v4] (.node [v153,v221,v1,v3,v4,v231] (.node [v153,v214,v0,v1,v2,v3] .nil .nil) .nil) (.node [v153,v234,v235,v2,v3,v4] (.node [v153,v200,v0,v2,v3,v4] .nil .nil) .nil))) (.node [v153,v0,v443,v1,v2,v3] (.node [v153,v794,v0,v1,v2,v4] (.node [v153,v258,v1,v2,v259,v4] (.node [v153,v247,v0,v1,v2,v3] .nil .nil) .nil) (.node [v153,v0,v795,v1,v2,v3] (.node [v153,v264,v1,v2,v3,v535] .nil .nil) .nil)) (.node [v153,v0,v212,v2,v3,v4] (.node [v153,v0,v8,v288,v3,v4] (.node [v153,v0,v796,v1,v2,v4] .nil .nil) .nil) (.node [v153,v0,v797,v1,v3,v4] (.node [v153,v0,v302,v2,v3,v4] .nil .nil) .nil)))) (.node [v153,v0,v1,v42,v3,v341] (.node [v153,v0,v40,v2,v3,v4] (.node [v153,v0,v309,v2,v310,v4] (.node [v153,v0,v307,v1,v2,v3] (.node [v153,v0,v305,v1,v3,v4] .nil .nil) .nil) (.node [v153,v0,v31,v2,v3,v536] (.node [v153,v0,v798,v1,v2,v4] .nil .nil) .nil)) (.node [v153,v0,v1,v248,v2,v3] (.node [v153,v0,v1,v799,v2,v3] (.node [v153,v0,v229,v2,v3,v4] .nil .nil) .nil) (.node [v153,v0,v1,v800,v2,v4] (.node [v153,v0,v1,v330,v331,v4] .nil .nil) .nil))) (.node [v153,v0,v1,v2,v358,v132] (.node [v153,v0,v1,v180,v3,v4] (.node [v153,v0,v1,v236,v3,v4] (.node [v153,v0,v1,v66,v3,v4] .nil .nil) .nil) (.node [v153,v0,v1,v2,v34,v3] (.node [v153,v0,v1,v2,v208,v3] .nil .nil) .nil)) (.node [v153,v0,v1,v2,v181,v4] (.node [v153,v0,v1,v2,v227,v4] (.node [v153,v0,v1,v2,v801,v4] .nil .nil) .nil) (.node [v153,v0,v1,v2,v3,v23] (.node [v153,v0,v1,v2,v3,v163] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrl : everyKey (rowOK 4 tree_4) tree_5lrlrrl = true := by decide +kernel
def tree_5lrlrrr : BinaryTree (List W) := (.node [v153,v0,v1,v2,v132,v33] (.node [v153,v0,v1,v2,v3,v802] (.node [v153,v0,v1,v2,v3,v218] (.node [v153,v0,v1,v2,v3,v4] (.node [v153,v0,v1,v2,v3,v228] (.node [v153,v0,v1,v2,v3,v238] .nil .nil) (.node [v153,v0,v1,v2,v3,v185] .nil .nil)) (.node [v153,v0,v1,v2,v3,v167] (.node [v153,v0,v1,v2,v3,v199] .nil .nil) .nil)) (.node [v153,v0,v1,v2,v3,v448] (.node [v153,v0,v1,v2,v3,v446] (.node [v153,v0,v1,v2,v3,v254] .nil .nil) .nil) (.node [v153,v0,v1,v2,v3,v220] (.node [v153,v0,v1,v2,v3,v253] .nil .nil) .nil))) (.node [v153,v0,v1,v2,v803,v4] (.node [v153,v0,v1,v2,v410,v4] (.node [v153,v0,v1,v2,v3,v132] (.node [v153,v0,v1,v2,v3,v166] .nil .nil) .nil) (.node [v153,v0,v1,v2,v804,v4] (.node [v153,v0,v1,v2,v805,v4] .nil .nil) .nil)) (.node [v153,v0,v1,v2,v182,v4] (.node [v153,v0,v1,v2,v806,v4] (.node [v153,v0,v1,v2,v807,v4] .nil .nil) .nil) (.node [v153,v0,v1,v2,v4,v33] (.node [v153,v0,v1,v2,v4,v129] .nil .nil) .nil)))) (.node [v808,v0,v1,v2,v3,v4] (.node [v809,v0,v1,v2,v3,v4] (.node [v153,v0,v52,v2,v3,v4] (.node [v153,v0,v1,v3,v38,v4] (.node [v153,v0,v1,v45,v3,v4] .nil .nil) .nil) (.node [v809,v0,v1,v2,v181,v4] (.node [v153,v0,v2,v3,v51,v4] .nil .nil) .nil)) (.node [v810,v0,v1,v2,v3,v4] (.node [v811,v0,v1,v2,v3,v4] (.node [v811,v0,v1,v2,v227,v4] .nil .nil) .nil) (.node [v812,v0,v1,v2,v3,v4] (.node [v813,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v162,v0,v1,v2,v132,v5] (.node [v814,v0,v1,v2,v4,v33] (.node [v815,v0,v1,v2,v3,v4] (.node [v816,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v162,v0,v1,v2,v4,v33] (.node [v162,v0,v1,v2,v3,v173] .nil .nil) .nil)) (.node [v817,v0,v1,v2,v4,v33] (.node [v818,v0,v1,v2,v3,v4] (.node [v819,v0,v8,v3,v4,v5] .nil .nil) .nil) (.node [v820,v0,v1,v2,v4,v5] (.node [v821,v0,v1,v2,v132,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrr : everyKey (rowOK 4 tree_4) tree_5lrlrrr = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := .node [v153,v0,v1,v2,v3,v275] tree_5lrlrrl tree_5lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by
  change (_ && everyKey _ tree_5lrlrrl && everyKey _ tree_5lrlrrr) = true
  rw [ok_tree_5lrlrrl, ok_tree_5lrlrrr]
  decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v153,v822,v0,v1,v3,v4] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v101,v0,v1,v2,v251,v3] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrllll : BinaryTree (List W) := (.node [v164,v0,v1,v180,v4,v5] (.node [v161,v0,v1,v2,v4,v5] (.node [v161,v0,v1,v2,v173,v4] (.node [v161,v0,v229,v2,v4,v5] (.node [v161,v232,v0,v2,v4,v5] .nil .nil) (.node [v161,v0,v1,v150,v2,v4] .nil .nil)) (.node [v161,v0,v1,v2,v4,v458] (.node [v161,v0,v1,v2,v228,v5] .nil .nil) .nil)) (.node [v164,v170,v2,v4,v5,v183] (.node [v161,v0,v1,v2,v132,v5] (.node [v161,v0,v1,v2,v4,v33] .nil .nil) .nil) (.node [v164,v0,v1,v150,v2,v4] (.node [v164,v195,v0,v1,v4,v5] .nil .nil) .nil))) (.node [v164,v0,v1,v2,v132,v5] (.node [v164,v0,v1,v2,v4,v184] (.node [v164,v0,v1,v2,v185,v5] (.node [v164,v0,v1,v2,v173,v4] .nil .nil) .nil) (.node [v164,v0,v1,v2,v4,v33] (.node [v164,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v165,v0,v1,v2,v3,v173] (.node [v823,v0,v1,v2,v132,v5] (.node [v824,v0,v1,v2,v4,v33] .nil .nil) .nil) (.node [v825,v0,v1,v2,v4,v5] (.node [v165,v0,v1,v2,v132,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllll : everyKey (rowOK 4 tree_4) tree_5lrrllll = true := by decide +kernel
def tree_5lrrlllr : BinaryTree (List W) := (.node [v826,v0,v1,v2,v3,v4] (.node [v827,v0,v1,v2,v3,v4] (.node [v146,v0,v1,v2,v4,v5] (.node [v146,v0,v1,v2,v3,v4] (.node [v146,v0,v1,v2,v768,v4] .nil .nil) (.node [v146,v0,v1,v2,v4] .nil .nil)) (.node [v828,v0,v1,v2,v3,v4] (.node [v146,v0,v1,v2,v4,v33] .nil .nil) .nil)) (.node [v829,v0,v1,v2,v3,v4] (.node [v830,v0,v1,v2,v3,v4] (.node [v831,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v832,v0,v1,v2,v3,v4] (.node [v833,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v16,v0,v1,v2,v5] (.node [v16,v0,v1,v2,v3,v5] (.node [v16,v0,v1,v2,v358,v5] (.node [v834,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v16,v0,v1,v2,v132,v5] (.node [v16,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v174,v0,v1,v2,v3,v132] (.node [v174,v0,v1,v2,v3,v4] (.node [v174,v0,v1,v2,v358,v132] .nil .nil) .nil) (.node [v835,v0,v8,v3,v4,v5] (.node [v836,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlllr : everyKey (rowOK 4 tree_4) tree_5lrrlllr = true := by decide +kernel
def tree_5lrrlll : BinaryTree (List W) := .node [v837,v0,v1,v2,v4,v5] tree_5lrrllll tree_5lrrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlll : everyKey (rowOK 4 tree_4) tree_5lrrlll = true := by
  change (_ && everyKey _ tree_5lrrllll && everyKey _ tree_5lrrlllr) = true
  rw [ok_tree_5lrrllll, ok_tree_5lrrlllr]
  decide +kernel
def tree_5lrrllr : BinaryTree (List W) := (.node [v20,v0,v1,v318,v3,v4] (.node [v20,v172,v0,v3,v4,v5] (.node [v838,v0,v1,v2,v3,v4] (.node [v839,v0,v1,v2,v3,v173] (.node [v840,v0,v1,v2,v3,v5] (.node [v841,v0,v8,v3,v4,v5] .nil .nil) (.node [v842,v0,v1,v2,v3,v4] .nil .nil)) (.node [v843,v0,v1,v2,v3,v4] (.node [v844,v0,v1,v2,v3,v173] .nil .nil) .nil)) (.node [v20,v172,v0,v150,v3,v4] (.node [v20,v89,v0,v1,v3,v4] (.node [v20,v91,v0,v1,v3,v173] .nil .nil) .nil) (.node [v20,v172,v0,v3,v173,v4] (.node [v20,v172,v0,v255,v3,v4] .nil .nil) .nil))) (.node [v20,v0,v8,v150,v3,v4] (.node [v20,v172,v0,v3,v132,v5] (.node [v20,v172,v0,v3,v4,v33] (.node [v20,v172,v0,v3,v4,v257] .nil .nil) .nil) (.node [v20,v27,v0,v3,v4,v5] (.node [v20,v845,v0,v3,v4,v5] .nil .nil) .nil)) (.node [v20,v0,v1,v150,v3,v132] (.node [v20,v0,v1,v150,v3,v4] (.node [v20,v0,v1,v12,v3,v4] .nil .nil) .nil) (.node [v20,v0,v1,v225,v3,v4] (.node [v20,v0,v1,v455,v3,v4] .nil .nil) .nil)))) (.node [v754,v0,v1,v3,v4,v5] (.node [v20,v0,v1,v296,v3,v4] (.node [v20,v0,v1,v203,v3,v4] (.node [v20,v0,v1,v2,v3,v23] (.node [v20,v0,v1,v2,v3,v28] .nil .nil) .nil) (.node [v20,v0,v1,v251,v3,v4] (.node [v20,v0,v1,v34,v3,v5] .nil .nil) .nil)) (.node [v20,v0,v846,v3,v4,v5] (.node [v20,v0,v1,v3,v182,v4] (.node [v20,v0,v1,v3,v216,v4] .nil .nil) .nil) (.node [v20,v0,v847,v3,v4,v5] (.node [v20,v0,v848,v3,v4,v5] .nil .nil) .nil))) (.node [v849,v0,v1,v2,v3,v4] (.node [v850,v851,v0,v2,v3,v4] (.node [v852,v0,v1,v3,v4,v5] (.node [v822,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v850,v0,v8,v150,v3,v4] (.node [v850,v514,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v170,v0,v8,v150,v3,v4] (.node [v170,v195,v3,v4,v5,v183] (.node [v853,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v170,v0,v1,v2,v3,v23] (.node [v170,v0,v1,v2,v3,v56] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllr : everyKey (rowOK 4 tree_4) tree_5lrrllr = true := by decide +kernel
def tree_5lrrll : BinaryTree (List W) := .node [v854,v0,v1,v2,v3,v4] tree_5lrrlll tree_5lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by
  change (_ && everyKey _ tree_5lrrlll && everyKey _ tree_5lrrllr) = true
  rw [ok_tree_5lrrlll, ok_tree_5lrrllr]
  decide +kernel
def tree_5lrrlrl : BinaryTree (List W) := (.node [v135,v21,v0,v1,v4,v5] (.node [v170,v2,v3,v132,v5,v183] (.node [v170,v2,v3,v185,v5,v183] (.node [v170,v2,v54,v3,v4,v5] (.node [v170,v180,v3,v4,v5,v183] (.node [v170,v150,v2,v3,v4,v183] .nil .nil) (.node [v170,v2,v457,v3,v4,v183] .nil .nil)) (.node [v170,v2,v3,v173,v4,v183] (.node [v170,v2,v181,v4,v5,v183] .nil .nil) .nil)) (.node [v170,v2,v3,v4,v5,v183] (.node [v170,v2,v3,v4,v5,v855] (.node [v170,v2,v3,v4,v184,v183] .nil .nil) .nil) (.node [v170,v2,v3,v4,v33,v183] (.node [v170,v2,v3,v4,v461,v183] .nil .nil) .nil))) (.node [v856,v0,v1,v2,v3,v5] (.node [v857,v0,v1,v2,v3,v4] (.node [v858,v514,v0,v2,v3,v4] (.node [v859,v498,v1,v2,v3,v4] .nil .nil) .nil) (.node [v860,v0,v1,v2,v3,v5] (.node [v861,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v862,v0,v1,v2,v3,v4] (.node [v863,v0,v1,v2,v3,v4] (.node [v864,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v865,v0,v1,v2,v3,v4] (.node [v866,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v189,v0,v1,v2,v173,v4] (.node [v732,v0,v1,v2,v132,v5] (.node [v135,v0,v1,v2,v4,v129] (.node [v135,v0,v1,v2,v3,v23] (.node [v135,v0,v1,v225,v3,v4] .nil .nil) .nil) (.node [v732,v0,v1,v150,v2,v132] (.node [v135,v0,v1,v2,v132,v33] .nil .nil) .nil)) (.node [v753,v0,v1,v2,v4,v33] (.node [v867,v0,v1,v2,v3,v4] (.node [v868,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v189,v0,v1,v150,v2,v4] (.node [v189,v0,v1,v12,v2,v4] .nil .nil) .nil))) (.node [v91,v0,v1,v128,v3,v5] (.node [v91,v19,v0,v1,v3,v5] (.node [v869,v0,v1,v2,v3,v173] (.node [v189,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v91,v0,v40,v3,v4,v5] (.node [v91,v0,v8,v1,v3,v173] .nil .nil) .nil)) (.node [v91,v0,v1,v2,v3,v173] (.node [v91,v0,v1,v225,v3,v4] (.node [v91,v0,v1,v12,v2,v3] .nil .nil) .nil) (.node [v91,v0,v1,v2,v3,v319] (.node [v91,v0,v1,v2,v3,v23] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrl : everyKey (rowOK 4 tree_4) tree_5lrrlrl = true := by decide +kernel
def tree_5lrrlrr : BinaryTree (List W) := (.node [v192,v0,v1,v3,v4,v33] (.node [v89,v0,v1,v2,v3,v132] (.node [v870,v0,v1,v2,v3,v4] (.node [v91,v0,v1,v3,v173,v341] (.node [v91,v0,v1,v2,v3,v129] (.node [v91,v0,v1,v2,v3,v175] .nil .nil) (.node [v91,v0,v1,v3,v173,v871] .nil .nil)) (.node [v93,v0,v1,v2,v3,v4] (.node [v91,v0,v1,v3,v872,v5] .nil .nil) .nil)) (.node [v89,v0,v1,v42,v2,v3] (.node [v89,v0,v1,v12,v2,v3] (.node [v89,v0,v8,v1,v3,v4] .nil .nil) .nil) (.node [v89,v0,v1,v2,v3,v4] (.node [v89,v0,v1,v2,v3,v173] .nil .nil) .nil))) (.node [v192,v0,v1,v150,v3,v4] (.node [v873,v0,v1,v3,v4,v5] (.node [v873,v0,v1,v3,v173,v4] (.node [v874,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v192,v0,v31,v3,v536,v5] (.node [v875,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v192,v0,v1,v3,v4,v243] (.node [v192,v0,v1,v3,v173,v4] (.node [v192,v0,v1,v876,v3,v4] .nil .nil) .nil) (.node [v192,v0,v1,v3,v4,v877] (.node [v192,v0,v1,v3,v4,v5] .nil .nil) .nil)))) (.node [v191,v0,v1,v3,v4,v5] (.node [v531,v0,v1,v3,v4,v257] (.node [v531,v142,v0,v1,v3,v4] (.node [v878,v0,v1,v2,v3,v4] (.node [v192,v0,v1,v3,v132,v5] .nil .nil) .nil) (.node [v531,v0,v1,v2,v3,v23] (.node [v531,v0,v1,v338,v3,v4] .nil .nil) .nil)) (.node [v191,v0,v1,v150,v3,v4] (.node [v191,v0,v323,v3,v4,v690] (.node [v879,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v191,v0,v1,v3,v238,v5] (.node [v191,v0,v1,v3,v173,v4] .nil .nil) .nil))) (.node [v193,v0,v229,v3,v4,v5] (.node [v191,v0,v1,v3,v132,v5] (.node [v191,v0,v1,v3,v4,v33] (.node [v191,v0,v1,v3,v4,v257] .nil .nil) .nil) (.node [v880,v0,v1,v3,v4,v5] (.node [v533,v0,v1,v2,v3,v173] .nil .nil) .nil)) (.node [v193,v0,v1,v2,v3,v23] (.node [v193,v0,v1,v2,v3,v49] (.node [v193,v0,v1,v318,v3,v4] .nil .nil) .nil) (.node [v193,v194,v1,v150,v3,v4] (.node [v193,v881,v1,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrr : everyKey (rowOK 4 tree_4) tree_5lrrlrr = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := .node [v91,v0,v1,v2,v3,v204] tree_5lrrlrl tree_5lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by
  change (_ && everyKey _ tree_5lrrlrl && everyKey _ tree_5lrrlrr) = true
  rw [ok_tree_5lrrlrl, ok_tree_5lrrlrr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v170,v0,v180,v3,v4,v5] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrll : BinaryTree (List W) := (.node [v882,v0,v1,v3,v4,v5] (.node [v195,v0,v1,v3,v185,v5] (.node [v883,v172,v0,v3,v4,v5] (.node [v193,v194,v1,v3,v4,v33] (.node [v193,v194,v1,v3,v4,v5] (.node [v193,v194,v1,v3,v173,v4] .nil .nil) (.node [v193,v194,v1,v3,v4,v459] .nil .nil)) (.node [v193,v1,v48,v3,v4,v5] (.node [v193,v194,v1,v3,v132,v5] .nil .nil) .nil)) (.node [v195,v0,v1,v884,v3,v4] (.node [v195,v0,v1,v150,v3,v4] (.node [v883,v0,v1,v150,v3,v4] .nil .nil) .nil) (.node [v195,v0,v1,v3,v173,v4] (.node [v195,v0,v1,v181,v4,v5] .nil .nil) .nil))) (.node [v885,v0,v1,v150,v3,v4] (.node [v195,v0,v1,v3,v4,v886] (.node [v195,v0,v1,v3,v4,v5] (.node [v195,v0,v1,v3,v4,v184] .nil .nil) .nil) (.node [v195,v0,v1,v3,v132,v5] (.node [v195,v0,v1,v3,v4,v33] .nil .nil) .nil)) (.node [v887,v0,v1,v3,v4,v5] (.node [v78,v0,v1,v2,v3,v175] (.node [v78,v0,v1,v2,v3,v173] .nil .nil) .nil) (.node [v888,v0,v1,v3,v4,v5] (.node [v887,v0,v1,v3,v132,v5] .nil .nil) .nil)))) (.node [v142,v0,v1,v3,v4,v5] (.node [v889,v0,v1,v3,v132,v5] (.node [v890,v0,v1,v3,v4,v5] (.node [v891,v0,v1,v3,v4,v5] (.node [v882,v0,v1,v3,v4,v33] .nil .nil) .nil) (.node [v889,v0,v1,v3,v4,v5] (.node [v890,v0,v1,v3,v4,v33] .nil .nil) .nil)) (.node [v142,v0,v1,v150,v3,v4] (.node [v892,v498,v1,v2,v3,v4] (.node [v892,v893,v1,v2,v3,v4] .nil .nil) .nil) (.node [v142,v0,v1,v3,v4] (.node [v142,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v894,v0,v1,v2,v3,v132] (.node [v895,v0,v1,v2,v3,v4] (.node [v896,v0,v1,v2,v3,v4] (.node [v142,v0,v1,v3,v4,v766] .nil .nil) .nil) (.node [v894,v0,v1,v2,v3,v4] (.node [v897,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v19,v0,v1,v42,v3,v5] (.node [v898,v0,v1,v2,v3,v4] (.node [v899,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v19,v0,v1,v3,v4,v5] (.node [v19,v0,v1,v2,v3,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrll : everyKey (rowOK 4 tree_4) tree_5lrrrll = true := by decide +kernel
def tree_5lrrrlr : BinaryTree (List W) := (.node [v900,v0,v1,v2,v3,v4] (.node [v226,v0,v1,v2,v3,v5] (.node [v901,v214,v0,v1,v2,v3] (.node [v21,v0,v1,v3,v4,v5] (.node [v21,v0,v1,v330,v4,v5] (.node [v19,v0,v1,v3,v5] .nil .nil) (.node [v21,v0,v1,v2,v4,v5] .nil .nil)) (.node [v21,v0,v1,v4,v5] (.node [v21,v0,v1,v331,v4,v5] .nil .nil) .nil)) (.node [v226,v0,v1,v338,v2,v3] (.node [v902,v0,v1,v2,v3,v5] (.node [v901,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v226,v0,v1,v2,v3,v4] (.node [v226,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v214,v0,v1,v2,v3,v5] (.node [v214,v0,v1,v330,v331,v5] (.node [v214,v213,v0,v1,v2,v3] (.node [v903,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v214,v0,v1,v2,v3,v173] (.node [v214,v0,v1,v150,v2,v3] .nil .nil) .nil)) (.node [v904,v0,v1,v150,v2,v3] (.node [v214,v0,v1,v2,v3,v33] (.node [v214,v0,v1,v2,v3,v219] .nil .nil) .nil) (.node [v905,v0,v1,v2,v3,v4] (.node [v904,v0,v1,v2,v3,v5] .nil .nil) .nil)))) (.node [v906,v0,v1,v2,v3,v4] (.node [v213,v0,v1,v2,v3,v220] (.node [v907,v0,v1,v2,v3,v4] (.node [v908,v0,v1,v2,v3,v5] (.node [v755,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v213,v0,v1,v2,v3,v4] (.node [v213,v0,v1,v330,v331,v4] .nil .nil) .nil)) (.node [v909,v0,v1,v2,v3,v4] (.node [v910,v0,v1,v2,v3,v4] (.node [v213,v0,v1,v2,v3,v132] .nil .nil) .nil) (.node [v911,v0,v1,v2,v3,v4] (.node [v912,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v172,v0,v913,v3,v4,v5] (.node [v172,v0,v1,v2,v3,v23] (.node [v172,v0,v31,v2,v3,v173] (.node [v172,v27,v0,v3,v4,v5] .nil .nil) .nil) (.node [v172,v0,v914,v3,v4,v5] (.node [v172,v0,v2,v34,v3,v5] .nil .nil) .nil)) (.node [v915,v0,v1,v150,v3,v4] (.node [v916,v0,v2,v3,v4,v5] (.node [v756,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v221,v232,v3,v4,v5,v231] (.node [v917,v1,v2,v3,v4,v918] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrlr : everyKey (rowOK 4 tree_4) tree_5lrrrlr = true := by decide +kernel
def tree_5lrrrl : BinaryTree (List W) := .node [v19,v0,v1,v3,v341,v5] tree_5lrrrll tree_5lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by
  change (_ && everyKey _ tree_5lrrrll && everyKey _ tree_5lrrrlr) = true
  rw [ok_tree_5lrrrll, ok_tree_5lrrrlr]
  decide +kernel
def tree_5lrrrrl : BinaryTree (List W) := (.node [v138,v0,v1,v2,v4,v129] (.node [v221,v1,v3,v132,v5,v231] (.node [v221,v1,v3,v173,v4,v231] (.node [v221,v1,v48,v3,v4,v5] (.node [v221,v0,v1,v2,v3,v23] (.node [v221,v0,v1,v318,v3,v4] .nil .nil) (.node [v221,v229,v3,v4,v5,v231] .nil .nil)) (.node [v221,v1,v227,v4,v5,v231] (.node [v221,v1,v150,v3,v4,v231] .nil .nil) .nil)) (.node [v221,v1,v3,v4,v5,v855] (.node [v221,v1,v3,v4,v458,v231] (.node [v221,v1,v3,v228,v5,v231] .nil .nil) .nil) (.node [v221,v1,v3,v4,v33,v231] (.node [v221,v1,v3,v4,v5,v231] .nil .nil) .nil))) (.node [v919,v0,v1,v2,v3,v5] (.node [v920,v0,v1,v2,v3,v4] (.node [v921,v0,v1,v2,v3,v173] (.node [v922,v0,v1,v150,v3,v4] .nil .nil) .nil) (.node [v923,v0,v1,v2,v3,v5] (.node [v924,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v925,v0,v1,v2,v3,v4] (.node [v926,v0,v1,v2,v3,v4] (.node [v927,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v138,v0,v1,v2,v3,v23] (.node [v138,v29,v0,v2,v4,v5] .nil .nil) .nil)))) (.node [v530,v0,v1,v2,v3,v23] (.node [v928,v0,v1,v2,v173,v4] (.node [v793,v0,v1,v2,v132,v5] (.node [v929,v0,v1,v2,v3,v4] (.node [v138,v0,v1,v2,v132,v33] .nil .nil) .nil) (.node [v757,v0,v1,v2,v4,v33] (.node [v930,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v530,v59,v0,v2,v3,v5] (.node [v95,v0,v1,v2,v3,v23] (.node [v928,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v530,v0,v714,v2,v3,v5] (.node [v530,v0,v8,v150,v3,v4] .nil .nil) .nil))) (.node [v200,v0,v150,v2,v3,v4] (.node [v931,v0,v1,v2,v3,v173] (.node [v530,v0,v2,v3,v932,v5] (.node [v530,v0,v66,v3,v4,v5] .nil .nil) .nil) (.node [v200,v0,v42,v3,v341,v5] (.node [v933,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v200,v0,v2,v3,v4,v202] (.node [v200,v0,v2,v3,v173,v341] (.node [v200,v0,v2,v3,v173,v4] .nil .nil) .nil) (.node [v200,v0,v2,v3,v4,v33] (.node [v200,v0,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrrl = true := by decide +kernel
def tree_5lrrrrr : BinaryTree (List W) := (.node [v934,v0,v2,v3,v132,v5] (.node [v234,v235,v2,v3,v4,v33] (.node [v234,v0,v1,v2,v3,v23] (.node [v514,v0,v1,v2,v3,v275] (.node [v514,v0,v716,v2,v3,v4] (.node [v514,v99,v0,v2,v3,v4] .nil .nil) (.node [v514,v0,v1,v2,v3,v23] .nil .nil)) (.node [v234,v0,v8,v150,v3,v4] (.node [v935,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v234,v235,v150,v2,v3,v4] (.node [v234,v936,v2,v3,v4,v5] (.node [v234,v0,v180,v3,v4,v5] .nil .nil) .nil) (.node [v234,v235,v2,v3,v4,v5] (.node [v234,v235,v2,v3,v173,v4] .nil .nil) .nil))) (.node [v232,v0,v2,v3,v228,v5] (.node [v232,v0,v150,v2,v3,v4] (.node [v234,v2,v54,v3,v4,v5] (.node [v234,v235,v2,v3,v132,v5] .nil .nil) .nil) (.node [v232,v0,v2,v3,v173,v4] (.node [v232,v0,v2,v227,v4,v5] .nil .nil) .nil)) (.node [v232,v0,v2,v3,v4,v33] (.node [v232,v0,v2,v3,v4,v5] (.node [v232,v0,v2,v3,v4,v458] .nil .nil) .nil) (.node [v934,v0,v2,v3,v4,v5] (.node [v232,v0,v2,v3,v132,v5] .nil .nil) .nil)))) (.node [v59,v0,v31,v2,v3,v5] (.node [v99,v0,v323,v2,v3,v4] (.node [v937,v0,v2,v3,v4,v5] (.node [v938,v0,v2,v3,v4,v5] (.node [v939,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v937,v0,v2,v3,v132,v5] (.node [v937,v0,v2,v3,v4,v33] .nil .nil) .nil)) (.node [v99,v0,v2,v3,v4,v5] (.node [v99,v0,v2,v3,v4] (.node [v99,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v940,v0,v1,v2,v3,v173] (.node [v99,v0,v2,v3,v4,v690] .nil .nil) .nil))) (.node [v29,v0,v1,v2,v4,v5] (.node [v59,v0,v2,v3,v536,v5] (.node [v59,v0,v2,v3,v4,v5] (.node [v59,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v29,v0,v309,v2,v4,v5] (.node [v59,v0,v2,v3,v5] .nil .nil) .nil)) (.node [v29,v0,v2,v4,v5] (.node [v29,v0,v2,v310,v4,v5] (.node [v29,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v941,v0,v1,v2,v3,v4] (.node [v942,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrrr = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := .node [v200,v0,v2,v3,v132,v5] tree_5lrrrrl tree_5lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by
  change (_ && everyKey _ tree_5lrrrrl && everyKey _ tree_5lrrrrr) = true
  rw [ok_tree_5lrrrrl, ok_tree_5lrrrrr]
  decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v221,v0,v229,v3,v4,v5] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v193,v194,v1,v455,v3,v4] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v161,v221,v1,v4,v5,v231] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v130,v943,v1,v2,v4,v5] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rllllll : BinaryTree (List W) := (.node [v758,v0,v1,v2,v3,v4] (.node [v247,v0,v1,v2,v3,v173] (.node [v247,v246,v0,v1,v2,v3] (.node [v944,v0,v1,v2,v3,v5] (.node [v945,v0,v1,v2,v3,v4] .nil .nil) (.node [v946,v0,v1,v2,v3,v5] .nil .nil)) (.node [v247,v0,v1,v150,v2,v3] (.node [v247,v0,v309,v2,v310,v5] .nil .nil) .nil)) (.node [v247,v0,v1,v2,v3,v33] (.node [v247,v0,v1,v2,v3,v286] (.node [v247,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v947,v0,v1,v2,v3,v4] (.node [v948,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v246,v0,v1,v2,v3,v132] (.node [v246,v0,v309,v2,v310,v4] (.node [v949,v0,v1,v2,v3,v4] (.node [v950,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v246,v0,v1,v2,v3,v253] (.node [v246,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v27,v0,v8,v3,v4,v5] (.node [v951,v0,v1,v2,v3,v4] (.node [v952,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v27,v0,v2,v3,v4,v5] (.node [v27,v0,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllll : everyKey (rowOK 4 tree_4) tree_5rllllll = true := by decide +kernel
def tree_5rlllllr : BinaryTree (List W) := (.node [v258,v1,v2,v953,v4,v5] (.node [v258,v50,v1,v2,v4,v5] (.node [v258,v0,v1,v2,v3,v23] (.node [v954,v0,v8,v3,v4,v5] (.node [v27,v0,v3,v4,v5] .nil .nil) (.node [v955,v0,v1,v2,v3,v4] .nil .nil)) (.node [v258,v0,v1,v2,v132,v33] (.node [v258,v0,v1,v2,v4,v129] .nil .nil) .nil)) (.node [v258,v307,v1,v2,v259,v5] (.node [v258,v305,v1,v259,v4,v5] (.node [v258,v302,v2,v259,v4,v5] .nil .nil) .nil) (.node [v258,v1,v150,v2,v259,v4] (.node [v258,v445,v1,v2,v259,v4] .nil .nil) .nil))) (.node [v258,v1,v2,v259,v446,v5] (.node [v258,v1,v2,v259,v4,v5] (.node [v258,v1,v2,v259,v173,v4] (.node [v258,v1,v2,v956,v4,v5] .nil .nil) .nil) (.node [v258,v1,v2,v259,v4,v33] (.node [v258,v1,v2,v259,v4,v444] .nil .nil) .nil)) (.node [v258,v2,v259,v51,v4,v5] (.node [v258,v1,v259,v38,v4,v5] (.node [v258,v1,v2,v259,v132,v5] .nil .nil) .nil) (.node [v794,v0,v1,v2,v132,v5] (.node [v725,v498,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllllr : everyKey (rowOK 4 tree_4) tree_5rlllllr = true := by decide +kernel
def tree_5rlllll : BinaryTree (List W) := .node [v27,v0,v288,v3,v4,v5] tree_5rllllll tree_5rlllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllll : everyKey (rowOK 4 tree_4) tree_5rlllll = true := by
  change (_ && everyKey _ tree_5rllllll && everyKey _ tree_5rlllllr) = true
  rw [ok_tree_5rllllll, ok_tree_5rlllllr]
  decide +kernel
def tree_5rllllr : BinaryTree (List W) := (.node [v264,v1,v150,v2,v3,v535] (.node [v957,v0,v1,v2,v3,v173] (.node [v958,v194,v1,v3,v4,v5] (.node [v760,v0,v1,v2,v4,v33] (.node [v261,v0,v1,v2,v3,v173] (.node [v959,v0,v1,v2,v3,v4] .nil .nil) (.node [v261,v528,v1,v2,v3,v5] .nil .nil)) (.node [v960,v0,v1,v2,v4,v5] (.node [v960,v0,v1,v2,v173,v4] .nil .nil) .nil)) (.node [v268,v1,v3,v4,v5,v231] (.node [v961,v235,v2,v3,v4,v5] (.node [v269,v2,v3,v4,v5,v183] .nil .nil) .nil) (.node [v266,v0,v1,v2,v3,v23] (.node [v962,v1,v2,v3,v4,v963] .nil .nil) .nil))) (.node [v264,v0,v1,v2,v3,v240] (.node [v264,v0,v1,v2,v3,v23] (.node [v264,v0,v1,v2,v3,v173] (.node [v264,v0,v1,v12,v2,v3] .nil .nil) .nil) (.node [v264,v0,v1,v2,v3,v204] (.node [v264,v0,v1,v2,v3,v319] .nil .nil) .nil)) (.node [v264,v0,v1,v2,v3,v129] (.node [v264,v0,v1,v2,v3,v175] (.node [v264,v0,v1,v2,v3,v449] .nil .nil) .nil) (.node [v264,v67,v1,v2,v3,v5] (.node [v264,v719,v1,v2,v3,v5] .nil .nil) .nil)))) (.node [v964,v0,v1,v2,v3,v173] (.node [v264,v1,v2,v3,v965,v5] (.node [v264,v1,v2,v3,v449,v535] (.node [v264,v1,v2,v3,v173,v535] (.node [v264,v1,v2,v3,v173,v963] .nil .nil) .nil) (.node [v264,v1,v2,v3,v966,v5] (.node [v264,v1,v2,v3,v963,v5] .nil .nil) .nil)) (.node [v967,v0,v1,v2,v3,v173] (.node [v264,v1,v2,v3,v535,v33] (.node [v264,v1,v2,v3,v535,v5] .nil .nil) .nil) (.node [v968,v0,v1,v2,v3,v173] (.node [v969,v0,v1,v2,v3,v173] .nil .nil) .nil))) (.node [v680,v0,v1,v2,v3,v23] (.node [v270,v0,v1,v2,v3,v175] (.node [v270,v0,v1,v2,v3,v173] (.node [v970,v0,v1,v2,v3,v173] .nil .nil) .nil) (.node [v270,v1,v2,v3,v5,v971] (.node [v270,v1,v2,v3,v535,v5] .nil .nil) .nil)) (.node [v680,v110,v1,v2,v3,v4] (.node [v680,v718,v1,v2,v3,v4] (.node [v680,v0,v1,v2,v3,v275] .nil .nil) .nil) (.node [v680,v1,v2,v3,v4,v963] (.node [v680,v1,v2,v3,v275,v681] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllr : everyKey (rowOK 4 tree_4) tree_5rllllr = true := by decide +kernel
def tree_5rllll : BinaryTree (List W) := .node [v972,v0,v1,v2,v3,v4] tree_5rlllll tree_5rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by
  change (_ && everyKey _ tree_5rlllll && everyKey _ tree_5rllllr) = true
  rw [ok_tree_5rlllll, ok_tree_5rllllr]
  decide +kernel
def tree_5rlllrl : BinaryTree (List W) := (.node [v0,v973,v1,v2,v3,v5] (.node [v279,v1,v2,v3,v4,v5] (.node [v505,v0,v1,v2,v3,v23] (.node [v274,v0,v1,v2,v3,v173] (.node [v680,v1,v2,v3,v4,v681] (.node [v680,v1,v2,v3,v4,v974] .nil .nil) (.node [v680,v1,v2,v3,v132,v681] .nil .nil)) (.node [v975,v1,v2,v3,v4,v681] (.node [v274,v1,v2,v3,v4,v681] .nil .nil) .nil)) (.node [v262,v1,v2,v3,v4,v976] (.node [v262,v1,v2,v3,v4,v681] (.node [v505,v1,v2,v3,v4,v681] .nil .nil) .nil) (.node [v281,v1,v2,v3,v4,v5] (.node [v977,v0,v1,v2,v3,v173] .nil .nil) .nil))) (.node [v0,v978,v1,v2,v3,v4] (.node [v277,v1,v2,v3,v132,v5] (.node [v277,v1,v2,v3,v4,v5] (.node [v279,v1,v2,v3,v4,v33] .nil .nil) .nil) (.node [v276,v1,v2,v3,v132,v5] (.node [v276,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v979,v1,v2,v3,v4] (.node [v0,v979,v443,v1,v2,v3] (.node [v0,v492,v1,v2,v3,v23] .nil .nil) .nil) (.node [v0,v795,v1,v2,v3,v5] (.node [v0,v980,v1,v2,v3,v5] .nil .nil) .nil)))) (.node [v0,v981,v1,v2,v3,v4] (.node [v0,v443,v1,v2,v3,v447] (.node [v0,v443,v1,v150,v2,v3] (.node [v0,v443,v442,v1,v2,v3] (.node [v0,v982,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v443,v1,v2,v3,v5] (.node [v0,v443,v1,v2,v3,v173] .nil .nil) .nil)) (.node [v0,v983,v1,v2,v3,v5] (.node [v0,v984,v1,v2,v3,v5] (.node [v0,v443,v1,v2,v3,v33] .nil .nil) .nil) (.node [v0,v985,v1,v2,v3,v5] (.node [v0,v986,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v0,v442,v1,v2,v3,v448] (.node [v0,v987,v1,v2,v3,v4] (.node [v0,v759,v1,v2,v3,v4] (.node [v0,v988,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v442,v1,v2,v3,v4] (.node [v0,v989,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v990,v1,v2,v3,v4] (.node [v0,v991,v1,v2,v3,v4] (.node [v0,v442,v1,v2,v3,v132] .nil .nil) .nil) (.node [v0,v992,v1,v2,v3,v4] (.node [v0,v993,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrl : everyKey (rowOK 4 tree_4) tree_5rlllrl = true := by decide +kernel
def tree_5rlllrr : BinaryTree (List W) := (.node [v0,v8,v1,v150,v3,v4] (.node [v0,v498,v1,v2,v3,v23] (.node [v0,v50,v1,v2,v4,v5] (.node [v0,v994,v1,v2,v3,v4] (.node [v0,v133,v1,v2,v3,v23] (.node [v0,v995,v1,v2,v3,v4] .nil .nil) (.node [v0,v996,v1,v2,v3,v4] .nil .nil)) (.node [v0,v997,v1,v2,v3,v4] (.node [v0,v998,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v999,v1,v2,v3,v173] (.node [v0,v528,v1,v2,v3,v23] (.node [v0,v88,v1,v2,v3,v23] .nil .nil) .nil) (.node [v0,v498,v1,v236,v3,v4] (.node [v0,v67,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v0,v1000,v1,v150,v3,v4] (.node [v0,v194,v1,v225,v3,v4] (.node [v0,v110,v1,v2,v3,v4] (.node [v0,v498,v1,v2,v3,v238] .nil .nil) .nil) (.node [v0,v235,v1,v2,v3,v23] (.node [v0,v194,v1,v2,v3,v23] .nil .nil) .nil)) (.node [v0,v8,v31,v150,v3,v4] (.node [v0,v8,v31,v42,v3,v5] (.node [v0,v1001,v2,v1002,v3,v4] .nil .nil) .nil) (.node [v0,v8,v1,v12,v3,v4] (.node [v0,v8,v31,v2,v3,v173] .nil .nil) .nil)))) (.node [v0,v8,v150,v1002,v3,v4] (.node [v0,v8,v1,v203,v3,v4] (.node [v0,v8,v1,v225,v3,v4] (.node [v0,v8,v1,v455,v3,v4] (.node [v0,v8,v1,v150,v3,v132] .nil .nil) .nil) (.node [v0,v8,v1,v2,v3,v23] (.node [v0,v8,v1,v318,v3,v4] .nil .nil) .nil)) (.node [v0,v8,v1,v3,v216,v4] (.node [v0,v8,v1,v251,v3,v4] (.node [v0,v8,v1,v34,v3,v5] .nil .nil) .nil) (.node [v0,v8,v1003,v3,v4,v5] (.node [v0,v8,v1,v3,v182,v4] .nil .nil) .nil))) (.node [v0,v8,v34,v3,v4,v5] (.node [v0,v8,v2,v34,v3,v5] (.node [v0,v8,v150,v3,v310,v4] (.node [v0,v8,v150,v288,v3,v4] .nil .nil) .nil) (.node [v0,v8,v34,v288,v3,v5] (.node [v0,v8,v1004,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v8,v298,v3,v4,v5] (.node [v0,v8,v1005,v3,v4,v5] (.node [v0,v8,v34,v3,v5] .nil .nil) .nil) (.node [v0,v8,v1002,v3,v4,v5] (.node [v0,v8,v251,v288,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrr : everyKey (rowOK 4 tree_4) tree_5rlllrr = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := .node [v0,v1006,v1,v2,v3,v4] tree_5rlllrl tree_5rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by
  change (_ && everyKey _ tree_5rlllrl && everyKey _ tree_5rlllrr) = true
  rw [ok_tree_5rlllrl, ok_tree_5rlllrr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v680,v1,v2,v3,v4,v918] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrlll : BinaryTree (List W) := (.node [v0,v1007,v2,v3,v4,v5] (.node [v0,v1008,v1,v150,v3,v4] (.node [v0,v8,v288,v3,v4,v33] (.node [v0,v8,v288,v3,v173,v4] (.node [v0,v8,v1009,v3,v4,v5] .nil .nil) (.node [v0,v8,v288,v3,v4,v5] .nil .nil)) (.node [v0,v8,v3,v4,v5,v1010] (.node [v0,v8,v288,v3,v132,v5] .nil .nil) .nil)) (.node [v0,v1011,v1,v2,v3,v173] (.node [v0,v1012,v1,v2,v3,v173] (.node [v0,v1013,v1,v150,v3,v4] .nil .nil) .nil) (.node [v0,v1014,v1,v150,v3,v4] (.node [v0,v1015,v1,v150,v3,v4] .nil .nil) .nil))) (.node [v0,v212,v2,v3,v4,v5] (.node [v0,v212,v2,v208,v3,v5] (.node [v0,v212,v150,v2,v3,v4] (.node [v0,v6,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v212,v2,v3,v173,v4] (.node [v0,v212,v2,v217,v3,v4] .nil .nil) .nil)) (.node [v0,v212,v2,v3,v218,v5] (.node [v0,v212,v2,v3,v4,v33] (.node [v0,v212,v2,v3,v4,v215] .nil .nil) .nil) (.node [v0,v212,v3,v331,v4,v5] (.node [v0,v212,v2,v3,v132,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlll : everyKey (rowOK 4 tree_4) tree_5rllrlll = true := by decide +kernel
def tree_5rllrllr : BinaryTree (List W) := (.node [v0,v1016,v2,v3,v4,v5] (.node [v0,v302,v2,v3,v4,v33] (.node [v0,v302,v2,v3,v173,v4] (.node [v0,v302,v445,v2,v3,v4] (.node [v0,v302,v307,v2,v3,v5] .nil .nil) (.node [v0,v302,v150,v2,v3,v4] .nil .nil)) (.node [v0,v302,v2,v3,v4,v444] (.node [v0,v302,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v302,v3,v38,v4,v5] (.node [v0,v302,v2,v3,v132,v5] (.node [v0,v302,v2,v3,v446,v5] .nil .nil) .nil) (.node [v0,v1017,v2,v3,v4,v5] (.node [v0,v1018,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1019,v1,v2,v3,v4] (.node [v0,v1020,v245,v1,v3,v4] (.node [v0,v1021,v1,v2,v3,v4] (.node [v0,v1022,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1019,v305,v1,v3,v4] (.node [v0,v1020,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v797,v1,v3,v4,v5] (.node [v0,v1023,v1,v3,v4,v5] (.node [v0,v1024,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v245,v1,v248,v3,v5] (.node [v0,v122,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrllr : everyKey (rowOK 4 tree_4) tree_5rllrllr = true := by decide +kernel
def tree_5rllrll : BinaryTree (List W) := .node [v0,v302,v305,v3,v4,v5] tree_5rllrlll tree_5rllrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrll : everyKey (rowOK 4 tree_4) tree_5rllrll = true := by
  change (_ && everyKey _ tree_5rllrlll && everyKey _ tree_5rllrllr) = true
  rw [ok_tree_5rllrlll, ok_tree_5rllrllr]
  decide +kernel
def tree_5rllrlr : BinaryTree (List W) := (.node [v0,v1025,v1,v2,v3,v5] (.node [v0,v305,v1,v3,v4,v5] (.node [v0,v245,v1,v3,v132,v5] (.node [v0,v245,v1,v3,v4,v249] (.node [v0,v245,v1,v3,v173,v4] (.node [v0,v245,v1,v150,v3,v4] .nil .nil) (.node [v0,v245,v1,v3,v4,v5] .nil .nil)) (.node [v0,v245,v1,v3,v254,v5] (.node [v0,v245,v1,v3,v4,v33] .nil .nil) .nil)) (.node [v0,v305,v445,v1,v3,v4] (.node [v0,v305,v307,v1,v3,v5] (.node [v0,v245,v3,v310,v4,v5] .nil .nil) .nil) (.node [v0,v305,v1,v3,v173,v4] (.node [v0,v305,v1,v150,v3,v4] .nil .nil) .nil))) (.node [v0,v1026,v1,v3,v4,v5] (.node [v0,v305,v1,v3,v446,v5] (.node [v0,v305,v1,v3,v4,v33] (.node [v0,v305,v1,v3,v4,v444] .nil .nil) .nil) (.node [v0,v305,v3,v51,v4,v5] (.node [v0,v305,v1,v3,v132,v5] .nil .nil) .nil)) (.node [v0,v1027,v1,v3,v4,v5] (.node [v0,v1028,v1,v3,v4,v5] (.node [v0,v1029,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1030,v1,v2,v3,v4] (.node [v0,v1030,v307,v1,v2,v3] .nil .nil) .nil)))) (.node [v0,v1031,v1,v2,v3,v5] (.node [v0,v307,v1,v2,v3,v173] (.node [v0,v1032,v1,v2,v3,v5] (.node [v0,v1033,v1,v2,v3,v5] (.node [v0,v1034,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v307,v1,v150,v2,v3] (.node [v0,v307,v445,v1,v2,v3] .nil .nil) .nil)) (.node [v0,v307,v1,v2,v3,v33] (.node [v0,v307,v1,v2,v3,v444] (.node [v0,v307,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v307,v2,v3,v51,v5] (.node [v0,v307,v1,v3,v38,v5] .nil .nil) .nil))) (.node [v0,v1035,v1,v2,v3,v4] (.node [v0,v1036,v1,v2,v3,v5] (.node [v0,v762,v1,v2,v3,v4] (.node [v0,v1037,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1038,v1,v2,v3,v4] (.node [v0,v1039,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v445,v1,v2,v3,v132] (.node [v0,v445,v1,v2,v3,v446] (.node [v0,v445,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v445,v2,v3,v51,v4] (.node [v0,v445,v1,v3,v38,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlr : everyKey (rowOK 4 tree_4) tree_5rllrlr = true := by decide +kernel
def tree_5rllrl : BinaryTree (List W) := .node [v0,v245,v1,v244,v3,v4] tree_5rllrll tree_5rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by
  change (_ && everyKey _ tree_5rllrll && everyKey _ tree_5rllrlr) = true
  rw [ok_tree_5rllrll, ok_tree_5rllrlr]
  decide +kernel
def tree_5rllrrl : BinaryTree (List W) := (.node [v0,v31,v1,v2,v3,v175] (.node [v0,v1040,v1,v2,v3,v4] (.node [v0,v309,v2,v310,v4,v5] (.node [v0,v309,v150,v2,v310,v4] (.node [v0,v1041,v1,v2,v3,v4] (.node [v0,v1042,v1,v2,v3,v4] .nil .nil) (.node [v0,v309,v1,v2,v3,v23] .nil .nil)) (.node [v0,v309,v2,v310,v173,v4] (.node [v0,v309,v2,v51,v4,v5] .nil .nil) .nil)) (.node [v0,v309,v2,v310,v253,v5] (.node [v0,v309,v2,v310,v4,v33] (.node [v0,v309,v2,v310,v4,v286] .nil .nil) .nil) (.node [v0,v1043,v1,v2,v3,v4] (.node [v0,v309,v2,v310,v132,v5] .nil .nil) .nil))) (.node [v0,v31,v1,v2,v3,v173] (.node [v0,v36,v1,v2,v3,v23] (.node [v0,v1044,v2,v3,v4,v1045] (.node [v0,v714,v1,v2,v3,v173] .nil .nil) .nil) (.node [v0,v31,v1,v66,v3,v5] (.node [v0,v31,v1,v12,v2,v3] .nil .nil) .nil)) (.node [v0,v31,v1,v2,v3,v204] (.node [v0,v31,v1,v2,v3,v319] (.node [v0,v31,v1,v2,v3,v23] .nil .nil) .nil) (.node [v0,v31,v1,v2,v3,v243] (.node [v0,v31,v1,v2,v3,v452] .nil .nil) .nil)))) (.node [v0,v31,v2,v3,v243,v536] (.node [v0,v31,v66,v3,v5] (.node [v0,v31,v66,v2,v3,v5] (.node [v0,v31,v722,v2,v3,v5] (.node [v0,v31,v1,v2,v3,v129] .nil .nil) .nil) (.node [v0,v31,v66,v3,v536,v5] (.node [v0,v31,v66,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v31,v2,v3,v173,v1045] (.node [v0,v31,v2,v1005,v3,v5] (.node [v0,v31,v150,v2,v3,v536] .nil .nil) .nil) (.node [v0,v31,v2,v3,v1046,v5] (.node [v0,v31,v2,v3,v173,v536] .nil .nil) .nil))) (.node [v0,v1047,v1,v2,v3,v173] (.node [v0,v31,v2,v3,v536,v5] (.node [v0,v31,v2,v3,v1048,v5] (.node [v0,v31,v2,v3,v1045,v5] .nil .nil) .nil) (.node [v0,v1049,v1,v2,v3,v173] (.node [v0,v31,v2,v3,v536,v33] .nil .nil) .nil)) (.node [v0,v40,v1,v42,v3,v5] (.node [v0,v11,v2,v3,v4,v5] (.node [v0,v1050,v1,v2,v3,v173] .nil .nil) .nil) (.node [v0,v40,v42,v2,v3,v5] (.node [v0,v40,v1,v2,v3,v173] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrl : everyKey (rowOK 4 tree_4) tree_5rllrrl = true := by decide +kernel
def tree_5rllrrr : BinaryTree (List W) := (.node [v0,v323,v2,v1002,v3,v4] (.node [v0,v1051,v2,v3,v4,v5] (.node [v0,v40,v2,v3,v173,v5] (.node [v0,v40,v2,v3,v173] (.node [v0,v40,v42,v3,v5] (.node [v0,v40,v42,v3,v341,v5] .nil .nil) (.node [v0,v40,v150,v2,v3,v4] .nil .nil)) (.node [v0,v40,v2,v3,v173,v341] (.node [v0,v40,v2,v3,v173,v4] .nil .nil) .nil)) (.node [v0,v40,v2,v3,v4,v33] (.node [v0,v40,v2,v3,v4,v5] (.node [v0,v40,v2,v3,v4,v202] .nil .nil) .nil) (.node [v0,v322,v2,v3,v4,v5] (.node [v0,v40,v2,v3,v132,v5] .nil .nil) .nil))) (.node [v0,v278,v2,v3,v5,v1052] (.node [v0,v278,v1,v2,v3,v173] (.node [v0,v1053,v2,v3,v4,v5] (.node [v0,v1054,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v278,v2,v3,v536,v5] (.node [v0,v278,v1,v2,v3,v175] .nil .nil) .nil)) (.node [v0,v323,v1,v2,v3,v238] (.node [v0,v323,v1,v2,v3,v23] (.node [v0,v323,v1,v236,v3,v4] .nil .nil) .nil) (.node [v0,v323,v236,v3,v4,v690] (.node [v0,v323,v727,v2,v3,v4] .nil .nil) .nil)))) (.node [v0,v1055,v1,v2,v3,v4] (.node [v0,v320,v1,v2,v3,v173] (.node [v0,v323,v2,v3,v4,v1056] (.node [v0,v323,v2,v3,v4,v1045] (.node [v0,v323,v2,v3,v238,v690] .nil .nil) .nil) (.node [v0,v323,v2,v3,v132,v690] (.node [v0,v323,v2,v3,v4,v690] .nil .nil) .nil)) (.node [v0,v326,v1,v2,v3,v23] (.node [v0,v326,v1,v150,v3,v4] (.node [v0,v320,v2,v3,v4,v690] .nil .nil) .nil) (.node [v0,v325,v2,v3,v4,v690] (.node [v0,v326,v2,v3,v4,v690] .nil .nil) .nil))) (.node [v0,v1057,v1,v2,v3,v173] (.node [v0,v1058,v2,v3,v4,v5] (.node [v0,v1059,v2,v3,v4,v5] (.node [v0,v1060,v1,v150,v3,v4] .nil .nil) .nil) (.node [v0,v280,v2,v3,v4,v1061] (.node [v0,v280,v2,v3,v4,v690] .nil .nil) .nil)) (.node [v0,v229,v2,v227,v4,v5] (.node [v0,v229,v150,v2,v3,v4] (.node [v0,v374,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v229,v2,v3,v228,v5] (.node [v0,v229,v2,v3,v173,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrr : everyKey (rowOK 4 tree_4) tree_5rllrrr = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := .node [v0,v40,v42,v3,v4,v5] tree_5rllrrl tree_5rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by
  change (_ && everyKey _ tree_5rllrrl && everyKey _ tree_5rllrrr) = true
  rw [ok_tree_5rllrrl, ok_tree_5rllrrr]
  decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v1062,v1,v2,v3,v4] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v8,v1063,v3,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrllll : BinaryTree (List W) := (.node [v0,v333,v2,v3,v4,v5] (.node [v0,v1064,v2,v3,v4,v5] (.node [v0,v229,v3,v331,v4,v5] (.node [v0,v229,v2,v3,v4,v33] (.node [v0,v229,v2,v3,v4,v5] .nil .nil) (.node [v0,v229,v2,v3,v132,v5] .nil .nil)) (.node [v0,v1065,v2,v3,v4,v5] (.node [v0,v1066,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v272,v2,v3,v4,v5] (.node [v0,v263,v2,v3,v4,v33] (.node [v0,v263,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1067,v2,v3,v4,v5] (.node [v0,v272,v2,v3,v132,v5] .nil .nil) .nil))) (.node [v0,v1,v1068,v2,v3,v4] (.node [v0,v1069,v2,v3,v4,v5] (.node [v0,v1070,v2,v3,v4,v5] (.node [v0,v333,v2,v3,v132,v5] .nil .nil) .nil) (.node [v0,v1,v1068,v248,v2,v3] (.node [v0,v1,v507,v2,v3,v23] .nil .nil) .nil)) (.node [v0,v1,v1071,v2,v3,v5] (.node [v0,v1,v291,v2,v3,v5] (.node [v0,v1,v1072,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v248,v244,v2,v3] (.node [v0,v1,v799,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllll : everyKey (rowOK 4 tree_4) tree_5rlrllll = true := by decide +kernel
def tree_5rlrlllr : BinaryTree (List W) := (.node [v0,v1,v244,v2,v3,v4] (.node [v0,v1,v1073,v2,v3,v5] (.node [v0,v1,v248,v2,v3,v33] (.node [v0,v1,v248,v2,v3,v5] (.node [v0,v1,v248,v2,v3,v173] .nil .nil) (.node [v0,v1,v248,v2,v3,v249] .nil .nil)) (.node [v0,v1,v1074,v2,v3,v5] (.node [v0,v1,v248,v45,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v1075,v2,v3,v4] (.node [v0,v1,v1076,v2,v3,v5] (.node [v0,v1,v1077,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v764,v2,v3,v4] (.node [v0,v1,v1078,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v1079,v2,v3,v4] (.node [v0,v1,v244,v45,v3,v4] (.node [v0,v1,v244,v2,v3,v132] (.node [v0,v1,v244,v2,v3,v254] .nil .nil) .nil) (.node [v0,v1,v1080,v2,v3,v4] (.node [v0,v1,v1081,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v48,v3,v4,v5] (.node [v0,v1,v1082,v2,v3,v173] (.node [v0,v1,v1083,v2,v3,v173] .nil .nil) .nil) (.node [v0,v1,v1084,v2,v3,v5] (.node [v0,v1,v1085,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlllr : everyKey (rowOK 4 tree_4) tree_5rlrlllr = true := by decide +kernel
def tree_5rlrlll : BinaryTree (List W) := .node [v0,v1,v248,v150,v2,v3] tree_5rlrllll tree_5rlrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlll : everyKey (rowOK 4 tree_4) tree_5rlrlll = true := by
  change (_ && everyKey _ tree_5rlrllll && everyKey _ tree_5rlrlllr) = true
  rw [ok_tree_5rlrllll, ok_tree_5rlrlllr]
  decide +kernel
def tree_5rlrllr : BinaryTree (List W) := (.node [v0,v1,v1086,v2,v3,v4] (.node [v0,v1,v330,v331,v173,v4] (.node [v0,v1,v330,v225,v3,v4] (.node [v0,v1,v1087,v2,v3,v4] (.node [v0,v1,v1088,v2,v3,v4] (.node [v0,v1,v1089,v2,v3,v4] .nil .nil) (.node [v0,v1,v1090,v2,v3,v4] .nil .nil)) (.node [v0,v1,v330,v150,v331,v4] (.node [v0,v1,v1091,v2,v182,v4] .nil .nil) .nil)) (.node [v0,v1,v330,v2,v182,v4] (.node [v0,v1,v330,v2,v160,v4] (.node [v0,v1,v330,v2,v3,v23] .nil .nil) .nil) (.node [v0,v1,v330,v38,v4,v5] (.node [v0,v1,v330,v216,v331,v4] .nil .nil) .nil))) (.node [v0,v1,v1092,v2,v3,v4] (.node [v0,v1,v330,v331,v4,v33] (.node [v0,v1,v330,v331,v4,v219] (.node [v0,v1,v330,v331,v4,v5] .nil .nil) .nil) (.node [v0,v1,v330,v331,v132,v5] (.node [v0,v1,v330,v331,v220,v5] .nil .nil) .nil)) (.node [v0,v1,v338,v2,v3,v802] (.node [v0,v1,v338,v2,v3,v4] (.node [v0,v1,v338,v150,v3,v4] .nil .nil) .nil) (.node [v0,v1,v338,v3,v331,v4] (.node [v0,v1,v338,v2,v3,v132] .nil .nil) .nil)))) (.node [v0,v1,v12,v3,v4,v871] (.node [v0,v1,v12,v2,v3,v23] (.node [v0,v1,v1093,v150,v3,v4] (.node [v0,v1,v125,v2,v3,v4] (.node [v0,v1,v128,v150,v3,v4] .nil .nil) .nil) (.node [v0,v1,v12,v42,v3,v341] (.node [v0,v1,v1094,v150,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v12,v2,v3,v341] (.node [v0,v1,v12,v2,v3,v428] (.node [v0,v1,v12,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v12,v2,v7,v4] (.node [v0,v1,v12,v2,v3,v132] .nil .nil) .nil))) (.node [v0,v1,v42,v2,v7,v4] (.node [v0,v1,v42,v150,v3,v341] (.node [v0,v1,v43,v2,v3,v4] (.node [v0,v1,v1095,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v42,v2,v3,v23] (.node [v0,v1,v42,v225,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v42,v3,v173,v341] (.node [v0,v1,v42,v298,v3,v5] (.node [v0,v1,v42,v46,v3,v5] .nil .nil) .nil) (.node [v0,v1,v42,v3,v202,v341] (.node [v0,v1,v42,v3,v1046,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllr : everyKey (rowOK 4 tree_4) tree_5rlrllr = true := by decide +kernel
def tree_5rlrll : BinaryTree (List W) := .node [v0,v1,v1096,v2,v3,v4] tree_5rlrlll tree_5rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by
  change (_ && everyKey _ tree_5rlrlll && everyKey _ tree_5rlrllr) = true
  rw [ok_tree_5rlrlll, ok_tree_5rlrllr]
  decide +kernel
def tree_5rlrlrl : BinaryTree (List W) := (.node [v0,v1,v1097,v3,v4,v5] (.node [v0,v1,v37,v3,v173,v4] (.node [v0,v1,v1098,v2,v3,v4] (.node [v0,v1,v317,v3,v341,v5] (.node [v0,v1,v42,v3,v341,v33] (.node [v0,v1,v42,v3,v341,v5] .nil .nil) (.node [v0,v1,v317,v150,v3,v4] .nil .nil)) (.node [v0,v1,v1099,v2,v3,v4] (.node [v0,v1,v1100,v2,v3,v173] .nil .nil) .nil)) (.node [v0,v1,v1101,v2,v3,v4] (.node [v0,v1,v1102,v2,v3,v4] (.node [v0,v1,v1103,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v314,v2,v3,v4] (.node [v0,v1,v314,v66,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v66,v3,v4,v5] (.node [v0,v1,v66,v150,v3,v4] (.node [v0,v1,v315,v3,v4,v5] (.node [v0,v1,v37,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v66,v3,v4,v243] (.node [v0,v1,v66,v3,v173,v4] .nil .nil) .nil)) (.node [v0,v1,v1104,v3,v4,v5] (.node [v0,v1,v66,v3,v132,v5] (.node [v0,v1,v66,v3,v4,v33] .nil .nil) .nil) (.node [v0,v1,v1105,v3,v4,v5] (.node [v0,v1,v1106,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v1,v150,v2,v1107,v3] (.node [v0,v1,v282,v3,v341,v5] (.node [v0,v1,v1108,v2,v3,v4] (.node [v0,v1,v1109,v2,v3,v132] (.node [v0,v1,v1109,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v41,v2,v3,v4] (.node [v0,v1,v1110,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v1111,v2,v3,v4] (.node [v0,v1,v1111,v180,v3,v4] (.node [v0,v1,v282,v3,v5,v1112] .nil .nil) .nil) (.node [v0,v1,v150,v180,v3,v4] (.node [v0,v1,v150,v236,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v150,v2,v181,v4] (.node [v0,v1,v150,v2,v34,v3] (.node [v0,v1,v150,v2,v290,v3] (.node [v0,v1,v150,v2,v208,v3] .nil .nil) .nil) (.node [v0,v1,v150,v2,v227,v4] (.node [v0,v1,v150,v2,v358,v132] .nil .nil) .nil)) (.node [v0,v1,v150,v2,v3,v1113] (.node [v0,v1,v150,v2,v3,v23] (.node [v0,v1,v150,v2,v3,v163] .nil .nil) .nil) (.node [v0,v1,v150,v2,v3,v238] (.node [v0,v1,v150,v2,v3,v275] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrl : everyKey (rowOK 4 tree_4) tree_5rlrlrl = true := by decide +kernel
def tree_5rlrlrr : BinaryTree (List W) := (.node [v0,v1,v150,v296,v3,v4] (.node [v0,v1,v150,v2,v3,v166] (.node [v0,v1,v150,v2,v3,v254] (.node [v0,v1,v150,v2,v3,v167] (.node [v0,v1,v150,v2,v3,v4] (.node [v0,v1,v150,v2,v3,v185] .nil .nil) (.node [v0,v1,v150,v2,v3,v199] .nil .nil)) (.node [v0,v1,v150,v2,v3,v1114] (.node [v0,v1,v150,v2,v3,v218] .nil .nil) .nil)) (.node [v0,v1,v150,v2,v3,v253] (.node [v0,v1,v150,v2,v3,v448] (.node [v0,v1,v150,v2,v3,v446] .nil .nil) .nil) (.node [v0,v1,v150,v2,v3,v220] (.node [v0,v1,v150,v2,v3,v429] .nil .nil) .nil))) (.node [v0,v1,v150,v735,v3,v4] (.node [v0,v1,v150,v2,v182,v132] (.node [v0,v1,v150,v2,v7,v4] (.node [v0,v1,v150,v2,v3,v132] .nil .nil) .nil) (.node [v0,v1,v150,v1115,v3,v4] (.node [v0,v1,v150,v1116,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v150,v1117,v3,v4] (.node [v0,v1,v150,v914,v3,v4] (.node [v0,v1,v150,v46,v3,v4] .nil .nil) .nil) (.node [v0,v1,v150,v913,v3,v4] (.node [v0,v1,v150,v45,v3,v4] .nil .nil) .nil)))) (.node [v0,v1,v1118,v2,v3,v4] (.node [v0,v1,v150,v3,v4,v257] (.node [v0,v1,v150,v3,v38,v4] (.node [v0,v1,v150,v3,v1119,v4] (.node [v0,v1,v150,v1120,v3,v4] .nil .nil) .nil) (.node [v0,v1,v150,v3,v4,v47] (.node [v0,v1,v150,v3,v4,v871] .nil .nil) .nil)) (.node [v0,v1,v150,v3,v4,v766] (.node [v0,v1,v150,v3,v4,v1121] (.node [v0,v1,v150,v3,v4,v1122] .nil .nil) .nil) (.node [v0,v1,v1123,v2,v3,v4] (.node [v0,v1,v150,v3,v132,v766] .nil .nil) .nil))) (.node [v0,v1,v1124,v2,v3,v4] (.node [v0,v1,v1125,v2,v3,v4] (.node [v0,v1,v1126,v2,v3,v132] (.node [v0,v1,v1126,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1127,v2,v3,v4] (.node [v0,v1,v884,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v455,v2,v3,v4] (.node [v0,v1,v1128,v2,v3,v4] (.node [v0,v1,v1129,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1130,v2,v3,v4] (.node [v0,v1,v455,v2,v3,v132] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrr : everyKey (rowOK 4 tree_4) tree_5rlrlrr = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := .node [v0,v1,v150,v2,v3,v228] tree_5rlrlrl tree_5rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by
  change (_ && everyKey _ tree_5rlrlrl && everyKey _ tree_5rlrlrr) = true
  rw [ok_tree_5rlrlrl, ok_tree_5rlrlrr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v1,v42,v3,v47,v5] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrll : BinaryTree (List W) := (.node [v0,v1,v1131,v3,v4,v5] (.node [v0,v1,v1132,v2,v3,v4] (.node [v0,v1,v225,v2,v3,v132] (.node [v0,v1,v1133,v2,v3,v4] (.node [v0,v1,v1134,v2,v3,v4] (.node [v0,v1,v1135,v2,v3,v4] .nil .nil) (.node [v0,v1,v1136,v2,v3,v4] .nil .nil)) (.node [v0,v1,v225,v2,v3,v4] (.node [v0,v1,v1137,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v1138,v2,v3,v4] (.node [v0,v1,v225,v3,v4,v231] (.node [v0,v1,v225,v3,v4,v766] .nil .nil) .nil) (.node [v0,v1,v1139,v2,v3,v4] (.node [v0,v1,v1140,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v236,v3,v238,v5] (.node [v0,v1,v344,v3,v4,v5] (.node [v0,v1,v1141,v2,v3,v4] (.node [v0,v1,v1142,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v236,v3,v173,v4] (.node [v0,v1,v1143,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v236,v3,v4,v33] (.node [v0,v1,v236,v3,v4,v681] (.node [v0,v1,v236,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1144,v3,v4,v5] (.node [v0,v1,v236,v3,v132,v5] .nil .nil) .nil)))) (.node [v0,v1,v17,v3,v4] (.node [v0,v1,v318,v3,v331,v4] (.node [v0,v1,v1145,v2,v3,v4] (.node [v0,v1,v588,v3,v4,v5] (.node [v0,v1,v1146,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v318,v2,v3,v132] (.node [v0,v1,v318,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v318,v3,v4,v1147] (.node [v0,v1,v318,v3,v4,v766] (.node [v0,v1,v318,v3,v4,v341] .nil .nil) .nil) (.node [v0,v1,v17,v2,v3,v4] (.node [v0,v1,v1148,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v180,v3,v173,v4] (.node [v0,v1,v1149,v3,v4,v5] (.node [v0,v1,v17,v3,v4,v33] (.node [v0,v1,v17,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v180,v181,v4,v5] (.node [v0,v1,v1150,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v180,v3,v4,v5] (.node [v0,v1,v180,v3,v4,v184] (.node [v0,v1,v180,v3,v185,v5] .nil .nil) .nil) (.node [v0,v1,v180,v3,v132,v5] (.node [v0,v1,v180,v3,v4,v33] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrll : everyKey (rowOK 4 tree_4) tree_5rlrrll = true := by decide +kernel
def tree_5rlrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v1151,v3,v4] (.node [v0,v1,v1152,v3,v4,v5] (.node [v0,v1,v1153,v3,v4,v5] (.node [v0,v1,v1154,v3,v4,v33] (.node [v0,v1,v1155,v3,v4,v5] (.node [v0,v1,v1156,v3,v4,v5] .nil .nil) (.node [v0,v1,v1154,v3,v4,v5] .nil .nil)) (.node [v0,v1,v271,v3,v132,v5] (.node [v0,v1,v271,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v321,v3,v4,v5] (.node [v0,v1,v1157,v3,v4,v33] (.node [v0,v1,v1157,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1158,v3,v4,v5] (.node [v0,v1,v321,v3,v132,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v1159,v3,v4] (.node [v0,v1,v2,v436,v3,v173] (.node [v0,v1,v2,v1160,v3,v4] (.node [v0,v1,v2,v2,v3,v23] .nil .nil) .nil) (.node [v0,v1,v2,v1161,v3,v4] (.node [v0,v1,v2,v876,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v1162,v3,v4] (.node [v0,v1,v2,v1163,v3,v4] (.node [v0,v1,v2,v97,v3,v173] .nil .nil) .nil) (.node [v0,v1,v2,v203,v3,v132] (.node [v0,v1,v2,v203,v3,v4] .nil .nil) .nil)))) (.node [v0,v1,v2,v208,v3,v5] (.node [v0,v1,v2,v1164,v3,v4] (.node [v0,v1,v2,v1165,v3,v4] (.node [v0,v1,v2,v1166,v3,v4] (.node [v0,v1,v2,v1167,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1164,v208,v3] (.node [v0,v1,v2,v75,v3,v173] .nil .nil) .nil)) (.node [v0,v1,v2,v1168,v3,v5] (.node [v0,v1,v2,v293,v3,v5] (.node [v0,v1,v2,v1107,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v208,v3,v173] (.node [v0,v1,v2,v208,v217,v3] .nil .nil) .nil))) (.node [v0,v1,v2,v1169,v3,v5] (.node [v0,v1,v2,v1170,v3,v5] (.node [v0,v1,v2,v208,v3,v33] (.node [v0,v1,v2,v208,v3,v215] .nil .nil) .nil) (.node [v0,v1,v2,v1171,v3,v4] (.node [v0,v1,v2,v1172,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v767,v3,v4] (.node [v0,v1,v2,v1173,v3,v4] (.node [v0,v1,v2,v1174,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v217,v3,v218] (.node [v0,v1,v2,v217,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrlr : everyKey (rowOK 4 tree_4) tree_5rlrrlr = true := by decide +kernel
def tree_5rlrrl : BinaryTree (List W) := .node [v0,v1,v1175,v3,v4,v5] tree_5rlrrll tree_5rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by
  change (_ && everyKey _ tree_5rlrrll && everyKey _ tree_5rlrrlr) = true
  rw [ok_tree_5rlrrll, ok_tree_5rlrrlr]
  decide +kernel
def tree_5rlrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v1176,v3,v4] (.node [v0,v1,v2,v1177,v3,v4] (.node [v0,v1,v2,v1178,v4,v5] (.node [v0,v1,v2,v1179,v3,v4] (.node [v0,v1,v2,v1180,v3,v4] (.node [v0,v1,v2,v1181,v3,v4] .nil .nil) (.node [v0,v1,v2,v46,v3,v173] .nil .nil)) (.node [v0,v1,v2,v1182,v132,v5] (.node [v0,v1,v2,v1183,v132,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1184,v3,v4] (.node [v0,v1,v2,v1185,v3,v4] (.node [v0,v1,v2,v1186,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1187,v3,v4] (.node [v0,v1,v2,v1188,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v1189,v3,v4] (.node [v0,v1,v2,v457,v3,v4] (.node [v0,v1,v2,v1190,v3,v4] (.node [v0,v1,v2,v1191,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1192,v3,v4] (.node [v0,v1,v2,v457,v3,v132] .nil .nil) .nil)) (.node [v0,v1,v2,v255,v3,v132] (.node [v0,v1,v2,v255,v3,v4] (.node [v0,v1,v2,v1193,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1194,v3,v4] (.node [v0,v1,v2,v1195,v3,v4] .nil .nil) .nil)))) (.node [v0,v1,v2,v292,v3,v4] (.node [v0,v1,v2,v1196,v3,v4] (.node [v0,v1,v2,v1197,v3,v5] (.node [v0,v1,v2,v1198,v3,v4] (.node [v0,v1,v2,v1199,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1200,v3,v4] (.node [v0,v1,v2,v1201,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1202,v3,v4] (.node [v0,v1,v2,v1203,v3,v5] (.node [v0,v1,v2,v1204,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v292,v34,v3] (.node [v0,v1,v2,v1205,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v34,v3,v5] (.node [v0,v1,v2,v289,v3,v5] (.node [v0,v1,v2,v294,v3,v5] (.node [v0,v1,v2,v290,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v34,v3,v173] (.node [v0,v1,v2,v34,v251,v3] .nil .nil) .nil)) (.node [v0,v1,v2,v1206,v3,v5] (.node [v0,v1,v2,v295,v3,v5] (.node [v0,v1,v2,v34,v3,v33] .nil .nil) .nil) (.node [v0,v1,v2,v1207,v3,v4] (.node [v0,v1,v2,v1208,v3,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrl : everyKey (rowOK 4 tree_4) tree_5rlrrrl = true := by decide +kernel
def tree_5rlrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v801,v132,v5] (.node [v0,v1,v2,v288,v3,v23] (.node [v0,v1,v2,v1209,v3,v4] (.node [v0,v1,v2,v1210,v3,v4] (.node [v0,v1,v2,v297,v3,v5] (.node [v0,v1,v2,v298,v3,v173] .nil .nil) (.node [v0,v1,v2,v1211,v3,v4] .nil .nil)) (.node [v0,v1,v2,v251,v3,v132] (.node [v0,v1,v2,v251,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v296,v3,v4] (.node [v0,v1,v2,v1212,v3,v4] (.node [v0,v1,v2,v1213,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1214,v3,v4] (.node [v0,v1,v2,v299,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v358,v173,v132] (.node [v0,v1,v2,v355,v3,v23] (.node [v0,v1,v2,v1215,v4,v129] (.node [v0,v1,v2,v1216,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v358,v151,v4] (.node [v0,v1,v2,v358,v3,v23] .nil .nil) .nil)) (.node [v0,v1,v2,v358,v132,v5] (.node [v0,v1,v2,v358,v175,v132] (.node [v0,v1,v2,v358,v4,v129] .nil .nil) .nil) (.node [v0,v1,v2,v358,v132,v33] (.node [v0,v1,v2,v358,v132,v177] .nil .nil) .nil)))) (.node [v0,v1,v2,v1217,v3,v4] (.node [v0,v1,v2,v1218,v132,v5] (.node [v0,v1,v2,v357,v3,v173] (.node [v0,v1,v2,v1219,v3,v4] (.node [v0,v1,v2,v1220,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v357,v3,v132] (.node [v0,v1,v2,v357,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v1221,v3,v4] (.node [v0,v1,v2,v1222,v132,v5] (.node [v0,v1,v2,v1223,v132,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1224,v132,v5] (.node [v0,v1,v2,v1225,v132,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v768,v4,v33] (.node [v0,v1,v2,v768,v3,v23] (.node [v0,v1,v2,v1226,v3,v4] (.node [v0,v1,v2,v1227,v132,v5] .nil .nil) .nil) (.node [v0,v1,v2,v768,v4,v129] (.node [v0,v1,v2,v768,v182,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v473,v4,v33] (.node [v0,v1,v2,v768,v132,v33] (.node [v0,v1,v2,v768,v166,v33] .nil .nil) .nil) (.node [v0,v1,v2,v349,v4,v33] (.node [v0,v1,v2,v349,v3,v23] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrr : everyKey (rowOK 4 tree_4) tree_5rlrrrr = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := .node [v0,v1,v2,v1228,v3,v4] tree_5rlrrrl tree_5rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by
  change (_ && everyKey _ tree_5rlrrrl && everyKey _ tree_5rlrrrr) = true
  rw [ok_tree_5rlrrrl, ok_tree_5rlrrrr]
  decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v2,v217,v3,v132] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v1130,v2,v3,v132] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v229,v2,v3,v4,v458] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrlllll : BinaryTree (List W) := (.node [v0,v1,v2,v227,v4,v1229] (.node [v0,v1,v2,v1230,v132,v5] (.node [v0,v1,v2,v1231,v4,v33] (.node [v0,v1,v2,v1232,v4,v33] (.node [v0,v1,v2,v1233,v4,v33] .nil .nil) (.node [v0,v1,v2,v1234,v4,v33] .nil .nil)) (.node [v0,v1,v2,v1230,v4,v33] (.node [v0,v1,v2,v1235,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v227,v228,v5] (.node [v0,v1,v2,v227,v173,v4] (.node [v0,v1,v2,v1236,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v227,v4,v5] (.node [v0,v1,v2,v227,v4,v458] .nil .nil) .nil))) (.node [v0,v1,v2,v1237,v4,v5] (.node [v0,v1,v2,v227,v132,v5] (.node [v0,v1,v2,v227,v1238,v5] (.node [v0,v1,v2,v227,v4,v33] .nil .nil) .nil) (.node [v0,v1,v2,v1239,v4,v5] (.node [v0,v1,v2,v1240,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v181,v4,v184] (.node [v0,v1,v2,v181,v185,v5] (.node [v0,v1,v2,v181,v173,v4] .nil .nil) .nil) (.node [v0,v1,v2,v181,v4,v1241] (.node [v0,v1,v2,v181,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllll : everyKey (rowOK 4 tree_4) tree_5rrlllll = true := by decide +kernel
def tree_5rrllllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v160,v4] (.node [v0,v1,v2,v1242,v4,v5] (.node [v0,v1,v2,v1243,v4,v5] (.node [v0,v1,v2,v181,v132,v5] (.node [v0,v1,v2,v181,v1244,v5] .nil .nil) (.node [v0,v1,v2,v1245,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1246,v4,v5] (.node [v0,v1,v2,v1247,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1248,v4,v5] (.node [v0,v1,v2,v1249,v4,v5] (.node [v0,v1,v2,v1250,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v160,v23] (.node [v0,v1,v2,v3,v168,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v151,v4] (.node [v0,v1,v2,v3,v160,v554] (.node [v0,v1,v2,v3,v160,v132] (.node [v0,v1,v2,v3,v160,v199] .nil .nil) .nil) (.node [v0,v1,v2,v3,v151,v173] (.node [v0,v1,v2,v3,v1251,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1252,v4] (.node [v0,v1,v2,v3,v1253,v4] (.node [v0,v1,v2,v3,v151,v132] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1254,v4] (.node [v0,v1,v2,v3,v1255,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllllr : everyKey (rowOK 4 tree_4) tree_5rrllllr = true := by decide +kernel
def tree_5rrllll : BinaryTree (List W) := .node [v0,v1,v2,v181,v4,v33] tree_5rrlllll tree_5rrllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllll : everyKey (rowOK 4 tree_4) tree_5rrllll = true := by
  change (_ && everyKey _ tree_5rrlllll && everyKey _ tree_5rrllllr) = true
  rw [ok_tree_5rrlllll, ok_tree_5rrllllr]
  decide +kernel
def tree_5rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1256,v4] (.node [v0,v1,v2,v3,v1257,v5] (.node [v0,v1,v2,v3,v1258,v5] (.node [v0,v1,v2,v3,v1259,v5] (.node [v0,v1,v2,v3,v1260,v4] (.node [v0,v1,v2,v3,v1261,v4] .nil .nil) (.node [v0,v1,v2,v3,v1262,v4] .nil .nil)) (.node [v0,v1,v2,v3,v1263,v5] (.node [v0,v1,v2,v3,v1264,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1265,v5] (.node [v0,v1,v2,v3,v419,v173] (.node [v0,v1,v2,v3,v420,v173] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1266,v5] (.node [v0,v1,v2,v3,v1267,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1268,v173] (.node [v0,v1,v2,v3,v1269,v4] (.node [v0,v1,v2,v3,v1270,v173] (.node [v0,v1,v2,v3,v1271,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v154,v4] (.node [v0,v1,v2,v3,v774,v173] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v424,v173] (.node [v0,v1,v2,v3,v259,v23] (.node [v0,v1,v2,v3,v778,v173] .nil .nil) .nil) (.node [v0,v1,v2,v3,v310,v23] (.node [v0,v1,v2,v3,v426,v173] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v1272,v4] (.node [v0,v1,v2,v3,v7,v4] (.node [v0,v1,v2,v3,v425,v4] (.node [v0,v1,v2,v3,v1273,v4] (.node [v0,v1,v2,v3,v427,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1274,v4] (.node [v0,v1,v2,v3,v1275,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v216,v4] (.node [v0,v1,v2,v3,v1276,v4] (.node [v0,v1,v2,v3,v1277,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v769,v4] (.node [v0,v1,v2,v3,v216,v132] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v182,v132] (.node [v0,v1,v2,v3,v1278,v4] (.node [v0,v1,v2,v3,v1279,v4] (.node [v0,v1,v2,v3,v1280,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v182,v4] (.node [v0,v1,v2,v3,v1281,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1282,v4] (.node [v0,v1,v2,v3,v431,v4] (.node [v0,v1,v2,v3,v432,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v331,v24] (.node [v0,v1,v2,v3,v336,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllr : everyKey (rowOK 4 tree_4) tree_5rrlllr = true := by decide +kernel
def tree_5rrlll : BinaryTree (List W) := .node [v0,v1,v2,v3,v1283,v4] tree_5rrllll tree_5rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by
  change (_ && everyKey _ tree_5rrllll && everyKey _ tree_5rrlllr) = true
  rw [ok_tree_5rrllll, ok_tree_5rrlllr]
  decide +kernel
def tree_5rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v173,v1284] (.node [v0,v1,v2,v3,v173,v167] (.node [v0,v1,v2,v3,v173,v275] (.node [v0,v1,v2,v3,v1285,v4] (.node [v0,v1,v2,v3,v1286,v4] (.node [v0,v1,v2,v3,v1286,v228] .nil .nil) (.node [v0,v1,v2,v3,v1285,v185] .nil .nil)) (.node [v0,v1,v2,v3,v173,v23] (.node [v0,v1,v2,v3,v173,v163] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v173,v185] (.node [v0,v1,v2,v3,v173,v228] (.node [v0,v1,v2,v3,v173,v238] .nil .nil) .nil) (.node [v0,v1,v2,v3,v173,v199] (.node [v0,v1,v2,v3,v173,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v173,v1287] (.node [v0,v1,v2,v3,v173,v1288] (.node [v0,v1,v2,v3,v173,v1289] (.node [v0,v1,v2,v3,v173,v746] .nil .nil) .nil) (.node [v0,v1,v2,v3,v173,v932] (.node [v0,v1,v2,v3,v173,v218] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v173,v1290] (.node [v0,v1,v2,v3,v173,v254] (.node [v0,v1,v2,v3,v173,v1291] .nil .nil) .nil) (.node [v0,v1,v2,v3,v173,v265] (.node [v0,v1,v2,v3,v173,v446] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v173,v341] (.node [v0,v1,v2,v3,v173,v253] (.node [v0,v1,v2,v3,v173,v1292] (.node [v0,v1,v2,v3,v173,v448] (.node [v0,v1,v2,v3,v173,v1293] .nil .nil) .nil) (.node [v0,v1,v2,v3,v173,v1046] (.node [v0,v1,v2,v3,v173,v1294] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v173,v220] (.node [v0,v1,v2,v3,v173,v1295] (.node [v0,v1,v2,v3,v173,v313] .nil .nil) .nil) (.node [v0,v1,v2,v3,v173,v47] (.node [v0,v1,v2,v3,v173,v428] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v173,v205] (.node [v0,v1,v2,v3,v173,v451] (.node [v0,v1,v2,v3,v173,v132] (.node [v0,v1,v2,v3,v173,v166] .nil .nil) .nil) (.node [v0,v1,v2,v3,v173,v745] (.node [v0,v1,v2,v3,v173,v242] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v173,v697] (.node [v0,v1,v2,v3,v173,v1296] (.node [v0,v1,v2,v3,v173,v1297] .nil .nil) .nil) (.node [v0,v1,v2,v3,v173,v1298] (.node [v0,v1,v2,v3,v173,v1299] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrl : everyKey (rowOK 4 tree_4) tree_5rrllrl = true := by decide +kernel
def tree_5rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v49] (.node [v0,v1,v2,v3,v163,v5] (.node [v0,v1,v2,v3,v1300,v4] (.node [v0,v1,v2,v3,v695,v4] (.node [v0,v1,v2,v3,v1301,v4] (.node [v0,v1,v2,v3,v1302,v4] .nil .nil) (.node [v0,v1,v2,v3,v699,v4] .nil .nil)) (.node [v0,v1,v2,v3,v1303,v4] (.node [v0,v1,v2,v3,v1304,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v24,v5] (.node [v0,v1,v2,v3,v24,v4] (.node [v0,v1,v2,v3,v24] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1305,v5] (.node [v0,v1,v2,v3,v1306,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v28,v257] (.node [v0,v1,v2,v3,v28] (.node [v0,v1,v2,v3,v1307,v4] (.node [v0,v1,v2,v3,v163,v33] .nil .nil) .nil) (.node [v0,v1,v2,v3,v28,v5] (.node [v0,v1,v2,v3,v28,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v56,v5] (.node [v0,v1,v2,v3,v56,v4] (.node [v0,v1,v2,v3,v56] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1308,v4] (.node [v0,v1,v2,v3,v56,v461] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v23,v341] (.node [v0,v1,v2,v3,v23,v4] (.node [v0,v1,v2,v3,v49,v459] (.node [v0,v1,v2,v3,v49,v5] (.node [v0,v1,v2,v3,v49,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v23,v23] (.node [v0,v1,v2,v3,v23] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v23,v535] (.node [v0,v1,v2,v3,v23,v267] (.node [v0,v1,v2,v3,v23,v199] .nil .nil) .nil) (.node [v0,v1,v2,v3,v23,v536] (.node [v0,v1,v2,v3,v23,v328] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v23,v690] (.node [v0,v1,v2,v3,v23,v5] (.node [v0,v1,v2,v3,v23,v132] (.node [v0,v1,v2,v3,v23,v39] .nil .nil) .nil) (.node [v0,v1,v2,v3,v23,v681] (.node [v0,v1,v2,v3,v23,v205] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v23,v697] (.node [v0,v1,v2,v3,v23,v33] (.node [v0,v1,v2,v3,v23,v766] .nil .nil) .nil) (.node [v0,v1,v2,v3,v23,v183] (.node [v0,v1,v2,v3,v23,v231] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrr : everyKey (rowOK 4 tree_4) tree_5rrllrr = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := .node [v0,v1,v2,v3,v173,v1112] tree_5rrllrl tree_5rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by
  change (_ && everyKey _ tree_5rrllrl && everyKey _ tree_5rrllrr) = true
  rw [ok_tree_5rrllrl, ok_tree_5rrllrr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v331,v23] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1309,v4] (.node [v0,v1,v2,v3,v275,v5] (.node [v0,v1,v2,v3,v348,v5] (.node [v0,v1,v2,v3,v1310,v5] (.node [v0,v1,v2,v3,v1311,v4] .nil .nil) (.node [v0,v1,v2,v3,v1312,v4] .nil .nil)) (.node [v0,v1,v2,v3,v1313,v5] (.node [v0,v1,v2,v3,v1113,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1314,v5] (.node [v0,v1,v2,v3,v275,v33] (.node [v0,v1,v2,v3,v275,v690] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1315,v5] (.node [v0,v1,v2,v3,v550,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v238,v33] (.node [v0,v1,v2,v3,v1316,v5] (.node [v0,v1,v2,v3,v1317,v4] (.node [v0,v1,v2,v3,v1318,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v238,v681] (.node [v0,v1,v2,v3,v238,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v544,v5] (.node [v0,v1,v2,v3,v1319,v5] (.node [v0,v1,v2,v3,v1320,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1321,v4] (.node [v0,v1,v2,v3,v545,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlll : everyKey (rowOK 4 tree_4) tree_5rrlrlll = true := by decide +kernel
def tree_5rrlrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1322,v5] (.node [v0,v1,v2,v3,v1323,v4] (.node [v0,v1,v2,v3,v319,v132] (.node [v0,v1,v2,v3,v319,v4] (.node [v0,v1,v2,v3,v1324,v5] .nil .nil) (.node [v0,v1,v2,v3,v319,v341] .nil .nil)) (.node [v0,v1,v2,v3,v319,v1298] (.node [v0,v1,v2,v3,v319,v697] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v25,v5] (.node [v0,v1,v2,v3,v25,v4] (.node [v0,v1,v2,v3,v25] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1325,v5] (.node [v0,v1,v2,v3,v25,v33] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1326,v5] (.node [v0,v1,v2,v3,v228,v33] (.node [v0,v1,v2,v3,v228,v5] (.node [v0,v1,v2,v3,v228,v458] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1327,v5] (.node [v0,v1,v2,v3,v1328,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v185,v33] (.node [v0,v1,v2,v3,v185,v5] (.node [v0,v1,v2,v3,v185,v184] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1329,v5] (.node [v0,v1,v2,v3,v1330,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrllr : everyKey (rowOK 4 tree_4) tree_5rrlrllr = true := by decide +kernel
def tree_5rrlrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v1331,v5] tree_5rrlrlll tree_5rrlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrll : everyKey (rowOK 4 tree_4) tree_5rrlrll = true := by
  change (_ && everyKey _ tree_5rrlrlll && everyKey _ tree_5rrlrllr) = true
  rw [ok_tree_5rrlrlll, ok_tree_5rrlrllr]
  decide +kernel
def tree_5rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1332] (.node [v0,v1,v2,v3,v4,v1333] (.node [v0,v1,v2,v3,v1334,v5] (.node [v0,v1,v2,v3,v1335,v33] (.node [v0,v1,v2,v3,v1336,v5] (.node [v0,v1,v2,v3,v301,v5] .nil .nil) (.node [v0,v1,v2,v3,v1335,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1337,v5] (.node [v0,v1,v2,v3,v1338,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1339,v5] (.node [v0,v1,v2,v3,v1340,v5] (.node [v0,v1,v2,v3,v1334,v33] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1341] (.node [v0,v1,v2,v3,v4,v1342] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1343] (.node [v0,v1,v2,v3,v4,v675] (.node [v0,v1,v2,v3,v4,v1344] (.node [v0,v1,v2,v3,v4,v176] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v190] (.node [v0,v1,v2,v3,v4,v1345] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1346] (.node [v0,v1,v2,v3,v4,v1347] (.node [v0,v1,v2,v3,v4,v1348] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1349] (.node [v0,v1,v2,v3,v4,v204] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v1350] (.node [v0,v1,v2,v3,v4,v1351] (.node [v0,v1,v2,v3,v4,v1352] (.node [v0,v1,v2,v3,v4,v1353] (.node [v0,v1,v2,v3,v4,v1354] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1355] (.node [v0,v1,v2,v3,v4,v1356] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1357] (.node [v0,v1,v2,v3,v4,v1358] (.node [v0,v1,v2,v3,v4,v240] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1359] (.node [v0,v1,v2,v3,v4,v1360] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1361] (.node [v0,v1,v2,v3,v4,v1362] (.node [v0,v1,v2,v3,v4,v1363] (.node [v0,v1,v2,v3,v4,v1364] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1365] (.node [v0,v1,v2,v3,v4,v449] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1366] (.node [v0,v1,v2,v3,v4,v265] (.node [v0,v1,v2,v3,v4,v1367] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1368] (.node [v0,v1,v2,v3,v4,v1369] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlr : everyKey (rowOK 4 tree_4) tree_5rrlrlr = true := by decide +kernel
def tree_5rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v1370,v5] tree_5rrlrll tree_5rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by
  change (_ && everyKey _ tree_5rrlrll && everyKey _ tree_5rrlrlr) = true
  rw [ok_tree_5rrlrll, ok_tree_5rrlrlr]
  decide +kernel
def tree_5rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1371] (.node [v0,v1,v2,v3,v4,v313] (.node [v0,v1,v2,v3,v4,v1372] (.node [v0,v1,v2,v3,v4,v1373] (.node [v0,v1,v2,v3,v4,v452] (.node [v0,v1,v2,v3,v4,v1374] .nil .nil) (.node [v0,v1,v2,v3,v4,v1375] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1376] (.node [v0,v1,v2,v3,v4,v1377] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v243] (.node [v0,v1,v2,v3,v4,v1378] (.node [v0,v1,v2,v3,v4,v1379] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1380] (.node [v0,v1,v2,v3,v4,v1381] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1382] (.node [v0,v1,v2,v3,v4,v1383] (.node [v0,v1,v2,v3,v4,v1384] (.node [v0,v1,v2,v3,v4,v1385] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1386] (.node [v0,v1,v2,v3,v4,v1387] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1388] (.node [v0,v1,v2,v3,v4,v202] (.node [v0,v1,v2,v3,v4,v1389] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1390] (.node [v0,v1,v2,v3,v4,v1391] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v129] (.node [v0,v1,v2,v3,v4,v1392] (.node [v0,v1,v2,v3,v4,v1393] (.node [v0,v1,v2,v3,v4,v1394] (.node [v0,v1,v2,v3,v4,v1395] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v175] (.node [v0,v1,v2,v3,v4,v1396] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1397] (.node [v0,v1,v2,v3,v4,v1398] (.node [v0,v1,v2,v3,v4,v1399] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v416] (.node [v0,v1,v2,v3,v4,v155] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v458] (.node [v0,v1,v2,v3,v4,v1400] (.node [v0,v1,v2,v3,v4,v1401] (.node [v0,v1,v2,v3,v4,v1402] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1403] (.node [v0,v1,v2,v3,v4,v39] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1404] (.node [v0,v1,v2,v3,v4,v1405] (.node [v0,v1,v2,v3,v4,v1406] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1407] (.node [v0,v1,v2,v3,v4,v184] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrl : everyKey (rowOK 4 tree_4) tree_5rrlrrl = true := by decide +kernel
def tree_5rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1408] (.node [v0,v1,v2,v3,v4,v1409] (.node [v0,v1,v2,v3,v4,v1410] (.node [v0,v1,v2,v3,v4,v1411] (.node [v0,v1,v2,v3,v4,v1412] (.node [v0,v1,v2,v3,v4,v1413] .nil .nil) (.node [v0,v1,v2,v3,v4,v1414] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1415] (.node [v0,v1,v2,v3,v4,v1416] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1417] (.node [v0,v1,v2,v3,v4,v1418] (.node [v0,v1,v2,v3,v4,v1419] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1420] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1421] (.node [v0,v1,v2,v3,v4,v1422] (.node [v0,v1,v2,v3,v4,v1423] (.node [v0,v1,v2,v3,v4,v1424] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1425] (.node [v0,v1,v2,v3,v4,v1426] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1427] (.node [v0,v1,v2,v3,v4,v1428] (.node [v0,v1,v2,v3,v4,v1429] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1430] (.node [v0,v1,v2,v3,v4,v1431] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v1432] (.node [v0,v1,v2,v3,v4,v1433] (.node [v0,v1,v2,v3,v4,v1434] (.node [v0,v1,v2,v3,v4,v1435] (.node [v0,v1,v2,v3,v4,v1436] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v451] (.node [v0,v1,v2,v3,v4,v1437] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1438] (.node [v0,v1,v2,v3,v4,v1439] (.node [v0,v1,v2,v3,v4,v1440] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v242] (.node [v0,v1,v2,v3,v4,v1441] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1442] (.node [v0,v1,v2,v3,v4,v178] (.node [v0,v1,v2,v3,v4,v676] (.node [v0,v1,v2,v3,v4,v206] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1443] (.node [v0,v1,v2,v3,v4,v1444] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v701] (.node [v0,v1,v2,v3,v4,v696] (.node [v0,v1,v2,v3,v4,v1445] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1446] (.node [v0,v1,v2,v3,v4,v1447] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrr : everyKey (rowOK 4 tree_4) tree_5rrlrrr = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1448] tree_5rrlrrl tree_5rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by
  change (_ && everyKey _ tree_5rrlrrl && everyKey _ tree_5rrlrrr) = true
  rw [ok_tree_5rrlrrl, ok_tree_5rrlrrr]
  decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1449] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v542,v5] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrllll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1450] (.node [v0,v1,v2,v3,v4,v1451] (.node [v0,v1,v2,v3,v4,v1452] (.node [v0,v1,v2,v3,v4,v1453] (.node [v0,v1,v2,v3,v4,v1454] .nil .nil) (.node [v0,v1,v2,v3,v4,v1455] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1456] (.node [v0,v1,v2,v3,v4,v1457] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1458] (.node [v0,v1,v2,v3,v4,v1459] (.node [v0,v1,v2,v3,v4,v1460] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1461] (.node [v0,v1,v2,v3,v4,v257] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1462] (.node [v0,v1,v2,v3,v4,v1463] (.node [v0,v1,v2,v3,v4,v1464] (.node [v0,v1,v2,v3,v4,v461] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1465] (.node [v0,v1,v2,v3,v4,v1466] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1467] (.node [v0,v1,v2,v3,v4,v1468] (.node [v0,v1,v2,v3,v4,v215] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v877] (.node [v0,v1,v2,v3,v4,v205] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllll : everyKey (rowOK 4 tree_4) tree_5rrrllll = true := by decide +kernel
def tree_5rrrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1469] (.node [v0,v1,v2,v3,v4,v1470] (.node [v0,v1,v2,v3,v4,v886] (.node [v0,v1,v2,v3,v4,v459] (.node [v0,v1,v2,v3,v4,v1471] .nil .nil) (.node [v0,v1,v2,v3,v4,v1472] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1473] (.node [v0,v1,v2,v3,v4,v1474] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1475] (.node [v0,v1,v2,v3,v4,v1476] (.node [v0,v1,v2,v3,v4,v1477] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1478] (.node [v0,v1,v2,v3,v4,v1479] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1480] (.node [v0,v1,v2,v3,v4,v1481] (.node [v0,v1,v2,v3,v4,v1482] (.node [v0,v1,v2,v3,v4,v249] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1483] (.node [v0,v1,v2,v3,v4,v444] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1484] (.node [v0,v1,v2,v3,v4,v770] (.node [v0,v1,v2,v3,v4,v1485] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1486] (.node [v0,v1,v2,v3,v4,v1487] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlllr : everyKey (rowOK 4 tree_4) tree_5rrrlllr = true := by decide +kernel
def tree_5rrrlll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1488] tree_5rrrllll tree_5rrrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlll : everyKey (rowOK 4 tree_4) tree_5rrrlll = true := by
  change (_ && everyKey _ tree_5rrrllll && everyKey _ tree_5rrrlllr) = true
  rw [ok_tree_5rrrllll, ok_tree_5rrrlllr]
  decide +kernel
def tree_5rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1489] (.node [v0,v1,v2,v3,v4,v1490] (.node [v0,v1,v2,v3,v4,v286] (.node [v0,v1,v2,v3,v4,v447] (.node [v0,v1,v2,v3,v4,v1491] (.node [v0,v1,v2,v3,v4,v1492] .nil .nil) (.node [v0,v1,v2,v3,v4,v1493] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1494] (.node [v0,v1,v2,v3,v4,v1495] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1496] (.node [v0,v1,v2,v3,v4,v772] (.node [v0,v1,v2,v3,v4,v1497] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1498] (.node [v0,v1,v2,v3,v4,v1499] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1500] (.node [v0,v1,v2,v3,v4,v219] (.node [v0,v1,v2,v3,v4,v1501] (.node [v0,v1,v2,v3,v4,v1502] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v773] (.node [v0,v1,v2,v3,v4,v1503] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1504] (.node [v0,v1,v2,v3,v4,v1505] (.node [v0,v1,v2,v3,v4,v1506] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1507] (.node [v0,v1,v2,v3,v4,v177] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v1508] (.node [v0,v1,v2,v3,v4,v171] (.node [v0,v1,v2,v3,v4,v1509] (.node [v0,v1,v2,v3,v4,v1510] (.node [v0,v1,v2,v3,v4,v1511] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1512] (.node [v0,v1,v2,v3,v4,v1513] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1514] (.node [v0,v1,v2,v3,v4,v1515] (.node [v0,v1,v2,v3,v4,v435] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1516] (.node [v0,v1,v2,v3,v4,v1517] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1518] (.node [v0,v1,v2,v3,v4,v33] (.node [v0,v1,v2,v3,v4,v1241] (.node [v0,v1,v2,v3,v4,v1229] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1519] (.node [v0,v1,v2,v3,v4,v1520] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1521] (.node [v0,v1,v2,v3,v4,v1522] (.node [v0,v1,v2,v3,v4,v1523] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1524] (.node [v0,v1,v2,v3,v4,v1525] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllr : everyKey (rowOK 4 tree_4) tree_5rrrllr = true := by decide +kernel
def tree_5rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1526] tree_5rrrlll tree_5rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by
  change (_ && everyKey _ tree_5rrrlll && everyKey _ tree_5rrrllr) = true
  rw [ok_tree_5rrrlll, ok_tree_5rrrllr]
  decide +kernel
def tree_5rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v176,v132] (.node [v0,v1,v2,v3,v1527,v5] (.node [v0,v1,v2,v3,v347,v33] (.node [v0,v1,v2,v3,v1528,v5] (.node [v0,v1,v2,v3,v1529,v5] (.node [v0,v1,v2,v3,v1530,v5] .nil .nil) (.node [v0,v1,v2,v3,v1531,v5] .nil .nil)) (.node [v0,v1,v2,v3,v347,v5] (.node [v0,v1,v2,v3,v1532,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v546,v5] (.node [v0,v1,v2,v3,v547,v5] (.node [v0,v1,v2,v3,v1533,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1534,v5] (.node [v0,v1,v2,v3,v1535,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v543,v5] (.node [v0,v1,v2,v3,v1536,v5] (.node [v0,v1,v2,v3,v549,v5] (.node [v0,v1,v2,v3,v1537,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1538,v5] (.node [v0,v1,v2,v3,v548,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v167,v5] (.node [v0,v1,v2,v3,v199,v33] (.node [v0,v1,v2,v3,v199,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v579,v5] (.node [v0,v1,v2,v3,v167,v33] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v218,v5] (.node [v0,v1,v2,v3,v1539,v5] (.node [v0,v1,v2,v3,v1540,v5] (.node [v0,v1,v2,v3,v1541,v5] (.node [v0,v1,v2,v3,v1542,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1543,v5] (.node [v0,v1,v2,v3,v1544,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v204,v132] (.node [v0,v1,v2,v3,v204,v341] (.node [v0,v1,v2,v3,v1347,v218] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1545,v5] (.node [v0,v1,v2,v3,v1546,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1355,v254] (.node [v0,v1,v2,v3,v1114,v5] (.node [v0,v1,v2,v3,v218,v33] (.node [v0,v1,v2,v3,v218,v215] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1547,v5] (.node [v0,v1,v2,v3,v1548,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1549,v5] (.node [v0,v1,v2,v3,v1550,v5] (.node [v0,v1,v2,v3,v240,v132] .nil .nil) .nil) (.node [v0,v1,v2,v3,v254,v249] (.node [v0,v1,v2,v3,v254,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrl : everyKey (rowOK 4 tree_4) tree_5rrrlrl = true := by decide +kernel
def tree_5rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v253,v286] (.node [v0,v1,v2,v3,v452,v132] (.node [v0,v1,v2,v3,v1551,v5] (.node [v0,v1,v2,v3,v446,v5] (.node [v0,v1,v2,v3,v1359,v446] (.node [v0,v1,v2,v3,v1552,v5] .nil .nil) (.node [v0,v1,v2,v3,v1553,v5] .nil .nil)) (.node [v0,v1,v2,v3,v446,v33] (.node [v0,v1,v2,v3,v446,v444] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1554,v5] (.node [v0,v1,v2,v3,v1555,v5] (.node [v0,v1,v2,v3,v1556,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1368,v448] (.node [v0,v1,v2,v3,v449,v132] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v448,v447] (.node [v0,v1,v2,v3,v1557,v5] (.node [v0,v1,v2,v3,v1558,v5] (.node [v0,v1,v2,v3,v1559,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v448,v5] (.node [v0,v1,v2,v3,v1560,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1372,v253] (.node [v0,v1,v2,v3,v1561,v5] (.node [v0,v1,v2,v3,v448,v33] .nil .nil) .nil) (.node [v0,v1,v2,v3,v253,v5] (.node [v0,v1,v2,v3,v1562,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v1563,v5] (.node [v0,v1,v2,v3,v1564,v5] (.node [v0,v1,v2,v3,v1565,v5] (.node [v0,v1,v2,v3,v1566,v5] (.node [v0,v1,v2,v3,v253,v33] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1567,v5] (.node [v0,v1,v2,v3,v243,v132] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v220,v5] (.node [v0,v1,v2,v3,v429,v5] (.node [v0,v1,v2,v3,v1386,v220] .nil .nil) .nil) (.node [v0,v1,v2,v3,v220,v33] (.node [v0,v1,v2,v3,v220,v219] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1568,v5] (.node [v0,v1,v2,v3,v202,v132] (.node [v0,v1,v2,v3,v1569,v5] (.node [v0,v1,v2,v3,v802,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v341,v129] (.node [v0,v1,v2,v3,v341,v175] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v175,v166] (.node [v0,v1,v2,v3,v1570,v5] (.node [v0,v1,v2,v3,v1571,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v175,v697] (.node [v0,v1,v2,v3,v175,v132] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrr : everyKey (rowOK 4 tree_4) tree_5rrrlrr = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v254,v33] tree_5rrrlrl tree_5rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by
  change (_ && everyKey _ tree_5rrrlrl && everyKey _ tree_5rrrlrr) = true
  rw [ok_tree_5rrrlrl, ok_tree_5rrrlrr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v1572,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v188,v5] (.node [v0,v1,v2,v3,v129,v697] (.node [v0,v1,v2,v3,v416] (.node [v0,v1,v2,v3,v1398,v132] (.node [v0,v1,v2,v3,v1392,v132] (.node [v0,v1,v2,v3,v175,v1112] .nil .nil) (.node [v0,v1,v2,v3,v1399,v132] .nil .nil)) (.node [v0,v1,v2,v3,v1573,v5] (.node [v0,v1,v2,v3,v155,v132] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1574,v5] (.node [v0,v1,v2,v3,v416,v5] (.node [v0,v1,v2,v3,v416,v132] .nil .nil) .nil) (.node [v0,v1,v2,v3,v129,v132] (.node [v0,v1,v2,v3,v1575,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1576,v5] (.node [v0,v1,v2,v3,v166,v5] (.node [v0,v1,v2,v3,v39,v5] (.node [v0,v1,v2,v3,v39] .nil .nil) .nil) (.node [v0,v1,v2,v3,v578,v5] (.node [v0,v1,v2,v3,v166,v33] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1577,v5] (.node [v0,v1,v2,v3,v1578,v5] (.node [v0,v1,v2,v3,v1579,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v222,v5] (.node [v0,v1,v2,v3,v1580,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v132,v1419] (.node [v0,v1,v2,v3,v1238,v5] (.node [v0,v1,v2,v3,v1581,v5] (.node [v0,v1,v2,v3,v1582,v5] (.node [v0,v1,v2,v3,v32,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1583,v5] (.node [v0,v1,v2,v3,v1584,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v132,v184] (.node [v0,v1,v2,v3,v132,v458] (.node [v0,v1,v2,v3,v1244,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v132,v1410] (.node [v0,v1,v2,v3,v132,v1411] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v132,v242] (.node [v0,v1,v2,v3,v132,v1421] (.node [v0,v1,v2,v3,v132,v1425] (.node [v0,v1,v2,v3,v132,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v132,v451] (.node [v0,v1,v2,v3,v132,v1429] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v132,v257] (.node [v0,v1,v2,v3,v132,v178] (.node [v0,v1,v2,v3,v132,v206] .nil .nil) .nil) (.node [v0,v1,v2,v3,v132,v215] (.node [v0,v1,v2,v3,v132,v461] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrll : everyKey (rowOK 4 tree_4) tree_5rrrrll = true := by decide +kernel
def tree_5rrrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v422,v4,v5] (.node [v0,v1,v2,v1585,v4,v5] (.node [v0,v1,v2,v3,v132,v219] (.node [v0,v1,v2,v3,v132,v444] (.node [v0,v1,v2,v3,v132,v1474] (.node [v0,v1,v2,v3,v132,v459] .nil .nil) (.node [v0,v1,v2,v3,v132,v249] .nil .nil)) (.node [v0,v1,v2,v3,v132,v286] (.node [v0,v1,v2,v3,v132,v447] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v554,v5] (.node [v0,v1,v2,v3,v132,v33] (.node [v0,v1,v2,v3,v132,v177] .nil .nil) .nil) (.node [v0,v1,v2,v1586,v4,v5] (.node [v0,v1,v2,v1587,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v420,v132,v5] (.node [v0,v1,v2,v1588,v4,v33] (.node [v0,v1,v2,v151,v4,v33] (.node [v0,v1,v2,v160,v4,v33] .nil .nil) .nil) (.node [v0,v1,v2,v410,v132,v5] (.node [v0,v1,v2,v1589,v4,v33] .nil .nil) .nil)) (.node [v0,v1,v2,v1590,v4,v5] (.node [v0,v1,v2,v1591,v132,v5] (.node [v0,v1,v2,v419,v132,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1592,v132,v5] (.node [v0,v1,v2,v423,v4,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v7,v173,v4] (.node [v0,v1,v2,v1593,v173,v4] (.node [v0,v1,v2,v1594,v4,v5] (.node [v0,v1,v2,v1594,v173,v4] (.node [v0,v1,v2,v1595,v132,v5] .nil .nil) .nil) (.node [v0,v1,v2,v777,v4,v33] (.node [v0,v1,v2,v807,v132,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v806,v132,v5] (.node [v0,v1,v2,v426,v4,v33] (.node [v0,v1,v2,v1593,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v310,v132,v33] (.node [v0,v1,v2,v310,v4,v129] .nil .nil) .nil))) (.node [v0,v1,v2,v182,v132,v5] (.node [v0,v1,v2,v776,v4,v33] (.node [v0,v1,v2,v7,v4,v5] (.node [v0,v1,v2,v7,v4] .nil .nil) .nil) (.node [v0,v1,v2,v182,v132] (.node [v0,v1,v2,v182,v4,v132] .nil .nil) .nil)) (.node [v0,v1,v1596,v3,v4,v5] (.node [v0,v1,v2,v331,v132,v33] (.node [v0,v1,v2,v331,v4,v129] .nil .nil) .nil) (.node [v0,v1,v1597,v3,v4,v5] (.node [v0,v1,v1598,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrlr : everyKey (rowOK 4 tree_4) tree_5rrrrlr = true := by decide +kernel
def tree_5rrrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v132,v205] tree_5rrrrll tree_5rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by
  change (_ && everyKey _ tree_5rrrrll && everyKey _ tree_5rrrrlr) = true
  rw [ok_tree_5rrrrll, ok_tree_5rrrrlr]
  decide +kernel
def tree_5rrrrrl : BinaryTree (List W) := (.node [v0,v1,v227,v331,v4,v5] (.node [v0,v1,v1189,v45,v3,v4] (.node [v0,v1,v1599,v3,v4,v5] (.node [v0,v1,v1600,v3,v4,v5] (.node [v0,v1,v593,v3,v4,v5] (.node [v0,v1,v144,v3,v4,v33] .nil .nil) (.node [v0,v1,v1601,v3,v4,v5] .nil .nil)) (.node [v0,v1,v434,v3,v4,v5] (.node [v0,v1,v1602,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1603,v3,v4,v5] (.node [v0,v1,v1604,v3,v4,v5] (.node [v0,v1,v1605,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1606,v3,v4,v5] (.node [v0,v1,v1183,v331,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v45,v3,v4,v33] (.node [v0,v1,v45,v3,v173,v4] (.node [v0,v1,v1607,v3,v4,v5] (.node [v0,v1,v1608,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v45,v3,v4,v249] (.node [v0,v1,v45,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1609,v3,v4,v5] (.node [v0,v1,v45,v3,v132,v5] (.node [v0,v1,v45,v3,v254,v5] .nil .nil) .nil) (.node [v0,v1,v227,v38,v4,v5] (.node [v0,v1,v437,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v1610,v2,v3,v4,v5] (.node [v0,v1,v3,v38,v4,v444] (.node [v0,v1,v3,v1611,v4,v5] (.node [v0,v1,v3,v1276,v38,v4] (.node [v0,v1,v3,v1612,v4,v5] .nil .nil) .nil) (.node [v0,v1,v3,v38,v4,v5] (.node [v0,v1,v3,v38,v173,v4] .nil .nil) .nil)) (.node [v0,v1,v3,v38,v132,v5] (.node [v0,v1,v3,v38,v446,v5] (.node [v0,v1,v3,v38,v4,v33] .nil .nil) .nil) (.node [v0,v1613,v2,v3,v4,v5] (.node [v0,v1,v3,v1614,v4,v5] .nil .nil) .nil))) (.node [v0,v1615,v2,v3,v4,v5] (.node [v0,v1616,v2,v3,v4,v5] (.node [v0,v1617,v2,v3,v4,v5] (.node [v0,v1618,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1619,v2,v3,v4,v5] (.node [v0,v1620,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1621,v2,v3,v4,v5] (.node [v0,v1622,v2,v310,v4,v5] (.node [v0,v1623,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1624,v2,v3,v4,v5] (.node [v0,v1625,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrrl = true := by decide +kernel
def tree_5rrrrrr : BinaryTree (List W) := (.node [v133,v50,v1,v2,v4,v5] (.node [v0,v2,v181,v51,v4,v5] (.node [v0,v52,v2,v3,v218,v5] (.node [v0,v52,v2,v3,v4,v5] (.node [v0,v52,v2,v217,v3,v4] (.node [v0,v52,v2,v208,v3,v5] .nil .nil) (.node [v0,v52,v2,v3,v173,v4] .nil .nil)) (.node [v0,v52,v2,v3,v4,v33] (.node [v0,v52,v2,v3,v4,v215] .nil .nil) .nil)) (.node [v0,v180,v3,v310,v4,v5] (.node [v0,v150,v2,v3,v51,v4] (.node [v0,v52,v2,v3,v132,v5] .nil .nil) .nil) (.node [v0,v2,v1626,v3,v4,v5] (.node [v0,v2,v54,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v2,v3,v51,v4,v444] (.node [v0,v2,v3,v1627,v4,v5] (.node [v0,v2,v3,v1628,v4,v5] (.node [v0,v2,v181,v310,v4,v5] .nil .nil) .nil) (.node [v0,v2,v3,v51,v4,v5] (.node [v0,v2,v3,v51,v173,v4] .nil .nil) .nil)) (.node [v0,v2,v3,v51,v132,v5] (.node [v0,v2,v3,v51,v446,v5] (.node [v0,v2,v3,v51,v4,v33] .nil .nil) .nil) (.node [v0,v3,v51,v38,v4,v5] (.node [v0,v2,v3,v1629,v4,v5] .nil .nil) .nil)))) (.node [v194,v1,v48,v3,v4,v5] (.node [v67,v1,v2,v3,v535,v5] (.node [v50,v1,v2,v4,v5] (.node [v50,v1,v2,v259,v4,v5] (.node [v50,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v67,v1,v2,v3,v4,v5] (.node [v528,v67,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v110,v1,v2,v3,v4] (.node [v498,v110,v1,v2,v3,v4] (.node [v67,v1,v2,v3,v5] .nil .nil) .nil) (.node [v110,v1,v2,v3,v4,v681] (.node [v110,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1,v48,v3,v4,v5] (.node [v1630,v1,v2,v3,v4,v33] (.node [v1630,v1,v2,v3,v4,v5] (.node [v235,v2,v54,v3,v4,v5] .nil .nil) .nil) (.node [v1,v48,v2,v3,v4,v5] (.node [v1630,v1,v2,v3,v132,v5] .nil .nil) .nil)) (.node [v1,v2,v3,v1631,v4,v5] (.node [v1,v2,v54,v3,v4,v5] (.node [v1,v48,v3,v4,v5,v231] .nil .nil) .nil) (.node [v2,v54,v3,v4,v5,v183] (.node [v2,v54,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrrr = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := .node [v0,v52,v150,v2,v3,v4] tree_5rrrrrl tree_5rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by
  change (_ && everyKey _ tree_5rrrrrl && everyKey _ tree_5rrrrrr) = true
  rw [ok_tree_5rrrrrl, ok_tree_5rrrrrr]
  decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v0,v1,v144,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v175,v1298] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v771] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v1632,v4,v33] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v945,v247,v0,v1,v2,v3] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6llllll : BinaryTree (List W) := (.node [v1633,v0,v1,v2,v3,v4,v5] (.node [v465,v0,v1,v2,v3,v4,v5] (.node [v465,v153,v0,v1,v2,v3,v4] (.node [v465,v68,v0,v1,v2,v3,v4] (.node [v465,v58,v0,v1,v2,v3,v4] .nil .nil) (.node [v465,v101,v0,v1,v2,v3,v5] .nil .nil)) (.node [v465,v0,v1,v2,v3,v173,v4] (.node [v465,v0,v1,v150,v2,v3,v4] .nil .nil) .nil)) (.node [v1634,v0,v1,v2,v3,v4,v5] (.node [v465,v0,v1,v2,v3,v132,v5] (.node [v465,v0,v1,v2,v3,v4,v33] .nil .nil) (.node [v1635,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1636,v0,v1,v2,v3,v4,v5] (.node [v1637,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v463,v0,v1,v2,v3,v4,v5] (.node [v464,v0,v1,v2,v3,v4,v5] (.node [v1638,v0,v1,v2,v3,v4,v5] (.node [v1639,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1640,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v463,v58,v0,v1,v2,v3,v4] (.node [v466,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v63,v0,v1,v2,v3,v4] (.node [v63,v58,v0,v1,v2,v3,v4] (.node [v1641,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v63,v134,v0,v1,v2,v3,v4] .nil .nil)) (.node [v63,v0,v1,v2,v3,v4,v33] (.node [v63,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllll : everyKey (rowOK 5 tree_5) tree_6llllll = true := by decide +kernel
def tree_6lllllr : BinaryTree (List W) := (.node [v489,v68,v0,v1,v2,v3,v4] (.node [v477,v0,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v2,v3,v4] (.node [v62,v101,v0,v1,v2,v3,v4] (.node [v62,v101,v0,v1,v2,v3] .nil .nil) (.node [v62,v101,v0,v1,v2,v3,v5] .nil .nil)) (.node [v62,v0,v1,v2,v3,v4,v33] (.node [v62,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v511,v0,v1,v2,v3,v4,v5] (.node [v475,v0,v1,v2,v3,v4,v5] (.node [v477,v0,v1,v2,v3,v4,v33] .nil .nil) (.node [v475,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v1642,v0,v1,v2,v3,v4,v5] (.node [v1643,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v493,v68,v0,v1,v2,v3,v4] (.node [v487,v0,v1,v2,v3,v4,v5] (.node [v1644,v0,v1,v2,v3,v4,v5] (.node [v489,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v487,v58,v0,v1,v2,v3,v4] .nil .nil)) (.node [v491,v0,v1,v2,v3,v4,v5] (.node [v491,v58,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v1645,v0,v1,v2,v3,v4,v5] (.node [v1646,v0,v1,v2,v3,v4,v5] (.node [v493,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1647,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v496,v0,v1,v2,v3,v4,v5] (.node [v496,v68,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllllr : everyKey (rowOK 5 tree_5) tree_6lllllr = true := by decide +kernel
def tree_6lllll : BinaryTree (List W) := .node [v62,v68,v0,v1,v2,v3,v4] tree_6llllll tree_6lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by
  change (_ && everyKey _ tree_6llllll && everyKey _ tree_6lllllr) = true
  rw [ok_tree_6llllll, ok_tree_6lllllr]
  decide +kernel
def tree_6llllrl : BinaryTree (List W) := (.node [v484,v498,v1,v2,v3,v4] (.node [v484,v0,v323,v1,v2,v3,v4] (.node [v484,v153,v0,v1,v2,v3,v4] (.node [v484,v68,v0,v1,v2,v3,v4] (.node [v484,v58,v0,v1,v2,v3,v4] .nil .nil) (.node [v484,v101,v0,v1,v2,v3,v5] .nil .nil)) (.node [v484,v0,v498,v1,v2,v3,v4] (.node [v484,v680,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v484,v0,v1,v2,v3,v4,v681] (.node [v484,v0,v1,v2,v3,v173,v4] (.node [v484,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v484,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v484,v0,v1,v2,v3,v132,v5] (.node [v484,v0,v1,v2,v3,v4,v33] .nil .nil) .nil))) (.node [v1648,v0,v1,v2,v3,v4,v5] (.node [v1649,v0,v1,v2,v3,v4,v5] (.node [v502,v68,v0,v1,v2,v3,v4] (.node [v484,v498,v1,v2,v3,v4,v5] .nil .nil) (.node [v502,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v504,v0,v1,v2,v3,v4,v5] (.node [v504,v58,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v510,v68,v0,v1,v2,v3,v4] (.node [v499,v0,v1,v2,v3,v4,v5] (.node [v499,v58,v0,v1,v2,v3,v4] .nil .nil) (.node [v1650,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v512,v58,v0,v1,v2,v3,v4] (.node [v510,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllrl : everyKey (rowOK 5 tree_5) tree_6llllrl = true := by decide +kernel
def tree_6llllrr : BinaryTree (List W) := (.node [v517,v58,v0,v1,v2,v3,v4] (.node [v512,v0,v323,v2,v3,v4,v5] (.node [v512,v514,v0,v2,v3,v4] (.node [v512,v153,v0,v1,v2,v3,v4] (.node [v512,v101,v0,v1,v2,v3,v5] .nil .nil) (.node [v512,v514,v0,v1,v2,v3,v4] .nil .nil)) (.node [v512,v680,v0,v1,v2,v3,v4] (.node [v512,v514,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v512,v0,v1,v2,v3,v4,v690] (.node [v512,v0,v1,v2,v3,v173,v4] (.node [v512,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v512,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v512,v0,v1,v2,v3,v132,v5] (.node [v512,v0,v1,v2,v3,v4,v33] .nil .nil) .nil))) (.node [v58,v58,v0,v1,v2,v3,v4] (.node [v60,v0,v1,v42,v2,v3,v4] (.node [v60,v58,v0,v1,v2,v3,v4] (.node [v517,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v60,v68,v0,v1,v2,v3,v4] .nil .nil)) (.node [v60,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v58,v76,v0,v1,v2,v3,v4] (.node [v58,v68,v0,v1,v2,v3,v4] (.node [v58,v577,v0,v1,v2,v3,v4] .nil .nil) (.node [v58,v84,v0,v1,v2,v3,v4] .nil .nil)) (.node [v58,v100,v0,v1,v2,v3,v4] (.node [v58,v92,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllrr : everyKey (rowOK 5 tree_5) tree_6llllrr = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := .node [v512,v68,v0,v1,v2,v3,v4] tree_6llllrl tree_6llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by
  change (_ && everyKey _ tree_6llllrl && everyKey _ tree_6llllrr) = true
  rw [ok_tree_6llllrl, ok_tree_6llllrr]
  decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v484,v512,v0,v1,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrll : BinaryTree (List W) := (.node [v58,v531,v0,v1,v3,v4,v5] (.node [v58,v153,v0,v1,v2,v3,v4] (.node [v58,v101,v0,v1,v2,v3] (.node [v58,v137,v0,v1,v2,v3,v4] (.node [v58,v130,v0,v1,v2,v3,v4] .nil .nil) (.node [v58,v134,v0,v1,v2,v3,v4] .nil .nil)) (.node [v58,v101,v0,v1,v2,v3,v5] (.node [v58,v101,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v58,v91,v0,v1,v2,v3,v4] (.node [v58,v170,v0,v1,v2,v3,v4] (.node [v58,v20,v0,v1,v2,v3,v4] .nil .nil) (.node [v58,v135,v0,v1,v2,v3,v4] .nil .nil)) (.node [v58,v531,v0,v1,v3,v4] (.node [v58,v531,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v58,v234,v0,v1,v2,v3,v4] (.node [v58,v138,v0,v1,v2,v3,v4] (.node [v58,v172,v0,v1,v2,v3,v4] (.node [v58,v193,v0,v1,v2,v3,v4] .nil .nil) (.node [v58,v221,v0,v1,v2,v3,v4] .nil .nil)) (.node [v58,v514,v0,v1,v2,v3,v4] (.node [v58,v530,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v58,v505,v0,v1,v2,v3,v4] (.node [v58,v264,v0,v1,v2,v3,v4] (.node [v58,v258,v0,v1,v2,v3,v4] .nil .nil) (.node [v58,v680,v0,v1,v2,v3,v4] .nil .nil)) (.node [v58,v0,v133,v1,v2,v3,v4] (.node [v58,v0,v492,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrll : everyKey (rowOK 5 tree_5) tree_6lllrll = true := by decide +kernel
def tree_6lllrlr : BinaryTree (List W) := (.node [v58,v0,v1,v150,v3,v4,v5] (.node [v58,v0,v323,v1,v2,v3,v4] (.node [v58,v0,v8,v1,v2,v3,v4] (.node [v58,v0,v194,v1,v2,v3,v4] (.node [v58,v0,v498,v1,v2,v3,v4] .nil .nil) (.node [v58,v0,v235,v1,v2,v3,v4] .nil .nil)) (.node [v58,v0,v31,v1,v2,v3,v4] (.node [v58,v0,v309,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v58,v0,v1,v42,v2,v3,v4] (.node [v58,v0,v1,v507,v2,v3,v4] (.node [v58,v0,v326,v1,v2,v3,v4] .nil .nil) (.node [v58,v0,v1,v330,v2,v3,v4] .nil .nil)) (.node [v58,v0,v1,v150,v3,v4] (.node [v58,v0,v1,v150,v2,v3,v4] .nil .nil) .nil))) (.node [v58,v0,v1,v2,v3,v259,v4] (.node [v58,v0,v1,v2,v768,v3,v4] (.node [v58,v0,v1,v2,v288,v3,v4] (.node [v58,v0,v1,v2,v2,v3,v4] .nil .nil) (.node [v58,v0,v1,v2,v358,v3,v4] .nil .nil)) (.node [v58,v0,v1,v2,v3,v160,v4] (.node [v58,v0,v1,v2,v349,v3,v4] .nil .nil) .nil)) (.node [v58,v0,v1,v2,v3,v23] (.node [v58,v0,v1,v2,v3,v331,v4] (.node [v58,v0,v1,v2,v3,v310,v4] .nil .nil) (.node [v58,v0,v1,v2,v3,v173,v4] .nil .nil)) (.node [v58,v0,v1,v2,v3,v23,v5] (.node [v58,v0,v1,v2,v3,v23,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrlr : everyKey (rowOK 5 tree_5) tree_6lllrlr = true := by decide +kernel
def tree_6lllrl : BinaryTree (List W) := .node [v58,v0,v528,v1,v2,v3,v4] tree_6lllrll tree_6lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by
  change (_ && everyKey _ tree_6lllrll && everyKey _ tree_6lllrlr) = true
  rw [ok_tree_6lllrll, ok_tree_6lllrlr]
  decide +kernel
def tree_6lllrrl : BinaryTree (List W) := (.node [v58,v0,v1,v2,v3,v199] (.node [v58,v0,v1,v2,v3,v4,v681] (.node [v58,v0,v1,v2,v3,v4,v341] (.node [v58,v0,v1,v2,v3,v4,v535] (.node [v58,v0,v1,v2,v3,v4,v199] .nil .nil) (.node [v58,v0,v1,v2,v3,v4,v536] .nil .nil)) (.node [v58,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v1,v2,v3,v4,v132] .nil .nil) .nil)) (.node [v58,v0,v1,v2,v3,v4,v697] (.node [v58,v0,v1,v2,v3,v4,v766] (.node [v58,v0,v1,v2,v3,v4,v690] .nil .nil) (.node [v58,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v58,v0,v1,v2,v3,v4,v183] (.node [v58,v0,v1,v2,v3,v4,v231] .nil .nil) .nil))) (.node [v576,v68,v0,v1,v2,v3,v4] (.node [v69,v0,v1,v2,v288,v3,v4] (.node [v58,v0,v1,v2,v3,v132] (.node [v58,v0,v1,v2,v3,v199,v5] .nil .nil) (.node [v58,v0,v1,v2,v3,v132,v5] .nil .nil)) (.node [v69,v0,v1,v2,v3,v4,v5] (.node [v69,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v577,v153,v0,v1,v2,v3,v4] (.node [v577,v68,v0,v1,v2,v3,v4] (.node [v576,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v577,v101,v0,v1,v2,v3,v5] .nil .nil)) (.node [v577,v153,v0,v1,v2,v4,v5] (.node [v577,v153,v0,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrrl : everyKey (rowOK 5 tree_5) tree_6lllrrl = true := by decide +kernel
def tree_6lllrrr : BinaryTree (List W) := (.node [v68,v92,v0,v1,v2,v3,v4] (.node [v577,v0,v1,v2,v3,v132,v5] (.node [v577,v0,v1,v2,v3,v4,v5] (.node [v577,v0,v1,v2,v3,v173,v4] (.node [v577,v0,v1,v2,v768,v4,v5] .nil .nil) (.node [v577,v0,v1,v2,v3,v163,v5] .nil .nil)) (.node [v577,v0,v1,v2,v3,v167,v5] (.node [v577,v0,v1,v2,v3,v4,v33] .nil .nil) .nil)) (.node [v68,v68,v0,v1,v2,v3,v4] (.node [v71,v0,v1,v2,v3,v4] (.node [v71,v0,v1,v2,v3,v331,v4] .nil .nil) (.node [v71,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v68,v76,v0,v1,v2,v3,v4] (.node [v68,v84,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v68,v134,v0,v1,v2,v3,v4] (.node [v68,v471,v0,v1,v2,v3,v5] (.node [v68,v471,v0,v1,v2,v3] (.node [v68,v100,v0,v1,v2,v3,v4] .nil .nil) (.node [v68,v471,v0,v1,v2,v3,v4] .nil .nil)) (.node [v68,v137,v0,v1,v2,v3,v4] (.node [v68,v130,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v68,v101,v0,v1,v2,v3,v5] (.node [v68,v101,v0,v1,v2,v3,v4] (.node [v68,v101,v0,v1,v2,v3] .nil .nil) .nil) (.node [v68,v20,v0,v1,v2,v3,v4] (.node [v68,v153,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrrr : everyKey (rowOK 5 tree_5) tree_6lllrrr = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := .node [v577,v0,v1,v150,v2,v3,v4] tree_6lllrrl tree_6lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by
  change (_ && everyKey _ tree_6lllrrl && everyKey _ tree_6lllrrr) = true
  rw [ok_tree_6lllrrl, ok_tree_6lllrrr]
  decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v58,v0,v1,v2,v3,v4] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v58,v471,v0,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrlll : BinaryTree (List W) := (.node [v68,v274,v0,v1,v2,v3,v4] (.node [v68,v138,v0,v1,v2,v3,v4] (.node [v68,v193,v0,v1,v2,v3,v4] (.node [v68,v91,v0,v1,v2,v3,v4] (.node [v68,v135,v0,v1,v2,v3,v4] .nil .nil) (.node [v68,v531,v0,v1,v2,v3,v4] .nil .nil)) (.node [v68,v221,v0,v1,v2,v3,v4] (.node [v68,v172,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v68,v258,v0,v1,v2,v3,v4] (.node [v68,v514,v0,v1,v2,v3,v4] (.node [v68,v530,v0,v1,v2,v3,v4] .nil .nil) (.node [v68,v234,v0,v1,v2,v3,v4] .nil .nil)) (.node [v68,v680,v0,v1,v2,v3,v4] (.node [v68,v264,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v68,v0,v8,v1,v2,v3,v4] (.node [v68,v0,v498,v1,v2,v3,v4] (.node [v68,v0,v133,v1,v2,v3,v4] (.node [v68,v0,v497,v1,v2,v3,v4] .nil .nil) (.node [v68,v0,v528,v1,v2,v3,v4] .nil .nil)) (.node [v68,v0,v235,v1,v2,v3,v4] (.node [v68,v0,v194,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v68,v0,v320,v1,v2,v3,v4] (.node [v68,v0,v31,v1,v2,v3,v4] (.node [v68,v0,v309,v1,v2,v3,v4] .nil .nil) (.node [v68,v0,v323,v1,v2,v3,v4] .nil .nil)) (.node [v68,v0,v1,v330,v2,v3,v4] (.node [v68,v0,v1,v516,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlll : everyKey (rowOK 5 tree_5) tree_6llrlll = true := by decide +kernel
def tree_6llrllr : BinaryTree (List W) := (.node [v68,v0,v1,v2,v3,v173,v5] (.node [v68,v0,v1,v2,v473,v3,v4] (.node [v68,v0,v1,v2,v288,v3,v4] (.node [v68,v0,v1,v225,v2,v3,v4] (.node [v68,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v68,v0,v1,v2,v436,v3,v4] .nil .nil)) (.node [v68,v0,v1,v2,v768,v3,v4] (.node [v68,v0,v1,v2,v358,v3,v4] .nil .nil) .nil)) (.node [v68,v0,v1,v2,v3,v331,v4] (.node [v68,v0,v1,v2,v3,v259,v4] (.node [v68,v0,v1,v2,v3,v151,v4] .nil .nil) (.node [v68,v0,v1,v2,v3,v310,v4] .nil .nil)) (.node [v68,v0,v1,v2,v3,v173,v4] (.node [v68,v0,v1,v2,v3,v173] .nil .nil) .nil))) (.node [v68,v0,v1,v2,v3,v4,v5] (.node [v68,v0,v1,v2,v3,v4,v536] (.node [v68,v0,v1,v2,v3,v4,v4] (.node [v68,v0,v1,v2,v3,v4] .nil .nil) (.node [v68,v0,v1,v2,v3,v4,v535] .nil .nil)) (.node [v68,v0,v1,v2,v3,v4,v132] (.node [v68,v0,v1,v2,v3,v4,v341] .nil .nil) .nil)) (.node [v68,v0,v1,v2,v3,v4,v33] (.node [v68,v0,v1,v2,v3,v4,v690] (.node [v68,v0,v1,v2,v3,v4,v681] .nil .nil) (.node [v68,v0,v1,v2,v3,v4,v766] .nil .nil)) (.node [v68,v0,v1,v2,v3,v4,v231] (.node [v68,v0,v1,v2,v3,v4,v697] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrllr : everyKey (rowOK 5 tree_5) tree_6llrllr = true := by decide +kernel
def tree_6llrll : BinaryTree (List W) := .node [v68,v0,v1,v42,v2,v3,v4] tree_6llrlll tree_6llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by
  change (_ && everyKey _ tree_6llrlll && everyKey _ tree_6llrllr) = true
  rw [ok_tree_6llrlll, ok_tree_6llrllr]
  decide +kernel
def tree_6llrlrl : BinaryTree (List W) := (.node [v80,v0,v1,v2,v3,v4,v5] (.node [v72,v0,v1,v2,v3,v4,v536] (.node [v73,v0,v1,v2,v3,v4,v535] (.node [v68,v0,v1,v2,v3,v132,v5] (.node [v68,v0,v1,v2,v3,v132] .nil .nil) (.node [v73,v0,v1,v2,v3,v4] .nil .nil)) (.node [v72,v0,v1,v2,v3,v4] (.node [v73,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v81,v0,v1,v2,v3,v4,v5] (.node [v81,v0,v1,v2,v3,v4] (.node [v72,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v81,v0,v1,v2,v3,v4,v341] .nil .nil)) (.node [v80,v0,v1,v2,v3,v4,v132] (.node [v80,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v79,v0,v1,v2,v3,v4,v231] (.node [v1651,v0,v1,v2,v3,v4,v5] (.node [v80,v0,v1,v2,v3,v132,v5] (.node [v80,v0,v1,v2,v3,v132] .nil .nil) (.node [v1652,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v79,v0,v1,v2,v3,v4,v5] (.node [v79,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v584,v153,v0,v1,v2,v3,v4] (.node [v83,v0,v1,v2,v3,v4,v5] (.node [v83,v0,v1,v2,v3,v4] .nil .nil) (.node [v83,v0,v1,v2,v3,v4,v183] .nil .nil)) (.node [v584,v0,v1,v2,v3,v132,v5] (.node [v584,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlrl : everyKey (rowOK 5 tree_5) tree_6llrlrl = true := by decide +kernel
def tree_6llrlrr : BinaryTree (List W) := (.node [v1653,v0,v1,v2,v3,v4,v5] (.node [v641,v0,v1,v2,v3,v4,v5] (.node [v634,v0,v1,v2,v3,v4,v5] (.node [v629,v0,v1,v2,v3,v4,v5] (.node [v631,v0,v1,v2,v3,v132,v5] .nil .nil) (.node [v629,v0,v1,v2,v3,v132,v5] .nil .nil)) (.node [v1654,v0,v1,v2,v3,v4,v5] (.node [v634,v0,v1,v2,v3,v132,v5] .nil .nil) .nil)) (.node [v642,v0,v1,v2,v3,v4,v5] (.node [v1655,v0,v1,v2,v3,v4,v5] (.node [v643,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1656,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1657,v0,v1,v2,v3,v4,v5] (.node [v637,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v84,v471,v0,v1,v2,v3,v5] (.node [v1658,v0,v1,v2,v3,v4,v5] (.node [v1659,v0,v1,v2,v3,v4,v5] (.node [v1660,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1661,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v84,v92,v0,v1,v2,v3,v5] (.node [v84,v76,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v84,v0,v528,v1,v2,v3,v5] (.node [v84,v153,v0,v1,v2,v3,v4] (.node [v84,v101,v0,v1,v2,v3,v5] .nil .nil) (.node [v84,v264,v1,v2,v3,v4,v5] .nil .nil)) (.node [v84,v0,v1,v42,v2,v3,v5] (.node [v84,v0,v31,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlrr : everyKey (rowOK 5 tree_5) tree_6llrlrr = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := .node [v631,v0,v1,v2,v3,v4,v5] tree_6llrlrl tree_6llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by
  change (_ && everyKey _ tree_6llrlrl && everyKey _ tree_6llrlrr) = true
  rw [ok_tree_6llrlrl, ok_tree_6llrlrr]
  decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v68,v0,v1,v2,v3,v4,v183] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrll : BinaryTree (List W) := (.node [v1662,v0,v1,v2,v3,v4,v5] (.node [v84,v0,v1,v2,v3,v4,v33] (.node [v84,v0,v1,v2,v3,v4,v452] (.node [v84,v0,v1,v2,v3,v173,v4] (.node [v84,v0,v1,v2,v3,v173] .nil .nil) (.node [v84,v0,v1,v2,v3,v173,v5] .nil .nil)) (.node [v84,v0,v1,v2,v3,v4,v451] (.node [v84,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v84,v528,v1,v2,v3,v5] (.node [v84,v0,v1,v2,v3,v132,v5] (.node [v84,v0,v1,v2,v3,v535,v5] .nil .nil) (.node [v84,v528,v1,v2,v3,v4,v5] .nil .nil)) (.node [v652,v0,v1,v2,v3,v4,v5] (.node [v652,v0,v1,v2,v3,v173,v4] .nil .nil) .nil))) (.node [v76,v92,v0,v1,v2,v3,v5] (.node [v1663,v0,v1,v2,v3,v4,v5] (.node [v1664,v0,v1,v2,v3,v4,v5] (.node [v1665,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1666,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1667,v0,v1,v2,v3,v4,v5] (.node [v1668,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v76,v530,v0,v1,v2,v3,v5] (.node [v76,v101,v0,v1,v2,v3,v5] (.node [v76,v471,v0,v1,v2,v3,v5] .nil .nil) (.node [v76,v153,v0,v1,v2,v3,v4] .nil .nil)) (.node [v76,v530,v0,v2,v3,v5] (.node [v76,v530,v0,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrll : everyKey (rowOK 5 tree_5) tree_6llrrll = true := by decide +kernel
def tree_6llrrlr : BinaryTree (List W) := (.node [v664,v0,v1,v2,v3,v4,v5] (.node [v76,v0,v1,v2,v3,v4,v240] (.node [v76,v0,v1,v2,v3,v173] (.node [v76,v0,v1,v42,v2,v3,v5] (.node [v76,v0,v31,v2,v3,v4,v5] .nil .nil) (.node [v76,v0,v1,v150,v2,v3,v4] .nil .nil)) (.node [v76,v0,v1,v2,v3,v173,v5] (.node [v76,v0,v1,v2,v3,v173,v4] .nil .nil) .nil)) (.node [v76,v0,v1,v2,v3,v536,v5] (.node [v76,v0,v1,v2,v3,v4,v242] (.node [v76,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v76,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v664,v0,v1,v2,v3,v173,v4] (.node [v76,v0,v1,v2,v3,v132,v5] .nil .nil) .nil))) (.node [v92,v91,v0,v1,v3,v4,v5] (.node [v92,v101,v0,v1,v2,v3,v5] (.node [v667,v0,v1,v150,v2,v3,v4] (.node [v1669,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v667,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v92,v91,v0,v1,v2,v3,v5] (.node [v92,v153,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v92,v0,v1,v42,v3,v4,v5] (.node [v92,v264,v0,v1,v2,v3,v5] (.node [v92,v91,v0,v1,v3,v5] .nil .nil) (.node [v92,v0,v31,v1,v2,v3,v5] .nil .nil)) (.node [v92,v0,v1,v2,v3,v173,v4] (.node [v92,v0,v1,v150,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrlr : everyKey (rowOK 5 tree_5) tree_6llrrlr = true := by decide +kernel
def tree_6llrrl : BinaryTree (List W) := .node [v76,v264,v0,v1,v2,v3,v5] tree_6llrrll tree_6llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by
  change (_ && everyKey _ tree_6llrrll && everyKey _ tree_6llrrlr) = true
  rw [ok_tree_6llrrll, ok_tree_6llrrlr]
  decide +kernel
def tree_6llrrrl : BinaryTree (List W) := (.node [v100,v101,v0,v1,v2,v4,v5] (.node [v74,v0,v1,v2,v3,v4] (.node [v92,v0,v1,v2,v3,v341,v5] (.node [v92,v0,v1,v2,v3,v4,v206] (.node [v92,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v92,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v74,v0,v1,v2,v3,v173,v4] (.node [v92,v0,v1,v2,v3,v132,v5] .nil .nil) .nil)) (.node [v102,v0,v1,v2,v3,v5] (.node [v102,v0,v1,v2,v288,v3,v5] (.node [v74,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v102,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v100,v101,v0,v1,v2,v3,v5] (.node [v1670,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v100,v0,v1,v2,v3,v4,v5] (.node [v100,v0,v1,v2,v358,v4,v5] (.node [v100,v153,v0,v1,v2,v3,v4] (.node [v100,v101,v0,v1,v2,v5] .nil .nil) (.node [v100,v0,v1,v150,v2,v3,v4] .nil .nil)) (.node [v100,v0,v1,v2,v3,v4,v176] (.node [v100,v0,v1,v2,v3,v173,v4] .nil .nil) .nil)) (.node [v678,v0,v1,v2,v3,v173,v4] (.node [v100,v0,v1,v2,v3,v4,v33] (.node [v100,v0,v1,v2,v3,v4,v178] .nil .nil) (.node [v100,v0,v1,v2,v3,v132,v5] .nil .nil)) (.node [v471,v101,v0,v1,v2,v3,v5] (.node [v678,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrrl : everyKey (rowOK 5 tree_5) tree_6llrrrl = true := by decide +kernel
def tree_6llrrrr : BinaryTree (List W) := (.node [v98,v0,v1,v2,v3,v4,v5] (.node [v471,v0,v1,v2,v3,v4,v33] (.node [v471,v0,v1,v150,v2,v3,v4] (.node [v471,v264,v0,v1,v2,v3,v5] (.node [v471,v91,v0,v1,v2,v3,v5] .nil .nil) (.node [v471,v0,v31,v1,v2,v3,v5] .nil .nil)) (.node [v471,v0,v1,v2,v3,v4,v5] (.node [v471,v0,v1,v2,v3,v173,v4] .nil .nil) .nil)) (.node [v109,v0,v1,v2,v3,v4,v5] (.node [v471,v0,v1,v2,v3,v132,v5] (.node [v471,v0,v1,v2,v3,v341,v5] .nil .nil) (.node [v471,v0,v1,v2,v3,v5,v697] .nil .nil)) (.node [v109,v0,v1,v2,v3,v5,v681] (.node [v109,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v691,v0,v1,v2,v3,v4,v5] (.node [v470,v0,v1,v2,v3,v4,v5] (.node [v98,v0,v1,v2,v3,v5,v690] (.node [v98,v0,v1,v2,v3,v5] .nil .nil) (.node [v587,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v692,v0,v1,v2,v3,v4,v5] (.node [v470,v0,v1,v2,v3,v4,v33] .nil .nil) .nil)) (.node [v114,v0,v1,v2,v3,v5] (.node [v114,v0,v1,v2,v3,v4,v5] (.node [v1671,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v113,v0,v1,v2,v3,v4,v5] (.node [v114,v0,v1,v2,v3,v5,v231] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrrr : everyKey (rowOK 5 tree_5) tree_6llrrrr = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := .node [v471,v153,v0,v1,v2,v3,v4] tree_6llrrrl tree_6llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by
  change (_ && everyKey _ tree_6llrrrl && everyKey _ tree_6llrrrr) = true
  rw [ok_tree_6llrrrl, ok_tree_6llrrrr]
  decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v92,v0,v1,v2,v3,v4,v204] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v84,v0,v1,v150,v2,v3,v4] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v68,v170,v0,v1,v2,v3,v4] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrllll : BinaryTree (List W) := (.node [v713,v0,v1,v2,v3,v4,v5] (.node [v124,v0,v1,v2,v3,v4,v5] (.node [v1672,v0,v1,v2,v3,v4,v5] (.node [v709,v153,v0,v1,v2,v3,v4] (.node [v113,v0,v1,v2,v3,v5,v183] .nil .nil) (.node [v709,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v124,v101,v0,v1,v2,v3,v5] (.node [v1673,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v715,v153,v0,v1,v2,v3,v4] (.node [v1674,v0,v1,v2,v3,v4,v5] (.node [v1675,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1676,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v713,v101,v0,v1,v2,v3,v5] (.node [v715,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v130,v134,v0,v1,v2,v4,v5] (.node [v717,v153,v0,v1,v2,v3,v4] (.node [v131,v101,v0,v1,v2,v3,v5] (.node [v1677,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v131,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v130,v137,v0,v1,v2,v4,v5] (.node [v717,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v130,v0,v133,v1,v2,v4,v5] (.node [v130,v153,v0,v1,v2,v3,v4] (.node [v130,v101,v0,v1,v2,v3,v5] .nil .nil) (.node [v130,v258,v1,v2,v3,v4,v5] .nil .nil)) (.node [v130,v0,v1,v330,v2,v4,v5] (.node [v130,v0,v309,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllll : everyKey (rowOK 5 tree_5) tree_6lrllll = true := by decide +kernel
def tree_6lrlllr : BinaryTree (List W) := (.node [v1678,v0,v1,v2,v3,v4,v5] (.node [v130,v133,v1,v2,v4,v5] (.node [v130,v0,v1,v2,v3,v132,v5] (.node [v130,v0,v1,v2,v3,v4,v5] (.node [v130,v0,v1,v2,v3,v173,v4] .nil .nil) (.node [v130,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v130,v133,v1,v2,v3,v4,v5] (.node [v130,v0,v1,v2,v259,v4,v5] .nil .nil) .nil)) (.node [v724,v0,v1,v2,v3,v4,v5] (.node [v1679,v0,v1,v2,v3,v4,v5] (.node [v1680,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v724,v153,v0,v1,v2,v3,v4] .nil .nil)) (.node [v723,v0,v1,v2,v3,v4,v5] (.node [v723,v101,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v137,v101,v0,v1,v2,v3,v5] (.node [v121,v0,v1,v2,v3,v4,v5] (.node [v1681,v0,v1,v2,v3,v4,v5] (.node [v1682,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v121,v101,v0,v1,v2,v3,v5] .nil .nil)) (.node [v726,v0,v1,v2,v3,v4,v5] (.node [v726,v153,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v137,v138,v0,v2,v3,v4,v5] (.node [v137,v172,v0,v2,v3,v4,v5] (.node [v137,v153,v0,v1,v2,v3,v4] .nil .nil) (.node [v137,v138,v0,v1,v2,v4,v5] .nil .nil)) (.node [v137,v258,v0,v1,v2,v4,v5] (.node [v137,v138,v0,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlllr : everyKey (rowOK 5 tree_5) tree_6lrlllr = true := by decide +kernel
def tree_6lrlll : BinaryTree (List W) := .node [v130,v0,v1,v150,v2,v3,v4] tree_6lrllll tree_6lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by
  change (_ && everyKey _ tree_6lrllll && everyKey _ tree_6lrlllr) = true
  rw [ok_tree_6lrllll, ok_tree_6lrlllr]
  decide +kernel
def tree_6lrllrl : BinaryTree (List W) := (.node [v139,v134,v0,v1,v2,v3,v4] (.node [v137,v0,v1,v2,v3,v132,v5] (.node [v137,v0,v1,v2,v3,v173,v4] (.node [v137,v0,v309,v2,v3,v4,v5] (.node [v137,v0,v8,v2,v3,v4,v5] .nil .nil) (.node [v137,v0,v1,v150,v2,v3,v4] .nil .nil)) (.node [v137,v0,v1,v2,v3,v4,v33] (.node [v137,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1683,v0,v1,v2,v3,v4,v5] (.node [v137,v0,v2,v3,v4,v5,v183] (.node [v137,v0,v1,v2,v310,v4,v5] .nil .nil) (.node [v1684,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v136,v0,v1,v2,v3,v4,v5] (.node [v136,v101,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v134,v20,v0,v1,v3,v4,v5] (.node [v139,v0,v1,v2,v3,v4,v5] (.node [v139,v0,v1,v150,v2,v3,v4] (.node [v139,v153,v0,v1,v2,v3,v4] .nil .nil) (.node [v139,v0,v1,v2,v3,v4] .nil .nil)) (.node [v134,v153,v0,v1,v2,v3,v4] (.node [v134,v101,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v134,v258,v0,v1,v2,v4,v5] (.node [v134,v135,v0,v1,v3,v4,v5] (.node [v134,v135,v0,v1,v2,v4,v5] .nil .nil) (.node [v134,v135,v0,v1,v4,v5] .nil .nil)) (.node [v134,v0,v8,v1,v3,v4,v5] (.node [v134,v0,v194,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllrl : everyKey (rowOK 5 tree_5) tree_6lrllrl = true := by decide +kernel
def tree_6lrllrr : BinaryTree (List W) := (.node [v120,v0,v1,v2,v3,v173,v4] (.node [v134,v0,v1,v3,v4,v5,v231] (.node [v134,v0,v1,v2,v3,v4,v33] (.node [v134,v0,v1,v2,v3,v173,v4] (.node [v134,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v134,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v134,v0,v1,v2,v331,v4,v5] (.node [v134,v0,v1,v2,v3,v132,v5] .nil .nil) .nil)) (.node [v120,v101,v0,v1,v2,v3,v4] (.node [v1685,v0,v1,v2,v3,v4,v5] (.node [v741,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v120,v101,v0,v1,v2,v3] .nil .nil)) (.node [v120,v153,v0,v1,v2,v3,v4] (.node [v120,v101,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v101,v20,v0,v1,v2,v3,v5] (.node [v101,v153,v0,v1,v2,v3] (.node [v120,v0,v1,v2,v3,v4,v5] (.node [v120,v0,v1,v2,v3,v4] .nil .nil) (.node [v101,v101,v0,v1,v2,v3,v5] .nil .nil)) (.node [v101,v153,v0,v1,v2,v3,v5] (.node [v101,v153,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v101,v531,v0,v1,v2,v3,v5] (.node [v101,v135,v0,v1,v2,v3,v5] (.node [v101,v170,v0,v1,v2,v3,v5] .nil .nil) (.node [v101,v91,v0,v1,v2,v3,v5] .nil .nil)) (.node [v101,v172,v0,v1,v2,v3,v5] (.node [v101,v193,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllrr : everyKey (rowOK 5 tree_5) tree_6lrllrr = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := .node [v134,v0,v1,v330,v3,v4,v5] tree_6lrllrl tree_6lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by
  change (_ && everyKey _ tree_6lrllrl && everyKey _ tree_6lrllrr) = true
  rw [ok_tree_6lrllrl, ok_tree_6lrllrr]
  decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v137,v0,v235,v2,v3,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrll : BinaryTree (List W) := (.node [v101,v0,v235,v1,v2,v3,v5] (.node [v101,v264,v0,v1,v2,v3,v5] (.node [v101,v234,v0,v1,v2,v3,v5] (.node [v101,v530,v0,v1,v2,v3,v5] (.node [v101,v138,v0,v1,v2,v3,v5] .nil .nil) (.node [v101,v514,v0,v1,v2,v3,v5] .nil .nil)) (.node [v101,v261,v0,v1,v2,v3,v5] (.node [v101,v258,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v101,v0,v528,v1,v2,v3,v5] (.node [v101,v0,v719,v1,v2,v3,v5] (.node [v101,v680,v0,v1,v2,v3,v5] .nil .nil) (.node [v101,v0,v133,v1,v2,v3,v5] .nil .nil)) (.node [v101,v0,v194,v1,v2,v3,v5] (.node [v101,v0,v498,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v101,v0,v1,v330,v2,v3,v5] (.node [v101,v0,v31,v1,v2,v3,v5] (.node [v101,v0,v309,v1,v2,v3,v5] (.node [v101,v0,v8,v1,v2,v3,v5] .nil .nil) (.node [v101,v0,v714,v1,v2,v3,v5] .nil .nil)) (.node [v101,v0,v1,v722,v2,v3,v5] (.node [v101,v0,v323,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v101,v0,v1,v150,v2,v3,v4] (.node [v101,v0,v1,v42,v2,v3,v5] (.node [v101,v0,v1,v128,v2,v3,v5] .nil .nil) (.node [v101,v0,v1,v150,v2,v3] .nil .nil)) (.node [v101,v0,v1,v2,v46,v3,v5] (.node [v101,v0,v1,v150,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrll : everyKey (rowOK 5 tree_5) tree_6lrlrll = true := by decide +kernel
def tree_6lrlrlr : BinaryTree (List W) := (.node [v101,v0,v1,v2,v3,v536,v5] (.node [v101,v0,v1,v2,v3,v331,v5] (.node [v101,v0,v1,v2,v3,v472,v5] (.node [v101,v0,v1,v2,v768,v3,v5] (.node [v101,v0,v1,v2,v358,v3,v5] .nil .nil) (.node [v101,v0,v1,v2,v3,v3,v5] .nil .nil)) (.node [v101,v0,v1,v2,v3,v310,v5] (.node [v101,v0,v1,v2,v3,v259,v5] .nil .nil) .nil)) (.node [v101,v0,v1,v2,v3,v4,v5] (.node [v101,v0,v1,v2,v3,v173,v4] (.node [v101,v0,v1,v2,v3,v173] .nil .nil) (.node [v101,v0,v1,v2,v3,v173,v5] .nil .nil)) (.node [v101,v0,v1,v2,v3,v535,v5] (.node [v101,v0,v1,v2,v3,v4,v33] .nil .nil) .nil))) (.node [v101,v0,v1,v2,v3,v5,v766] (.node [v101,v0,v1,v2,v3,v5,v745] (.node [v101,v0,v1,v2,v3,v132,v5] (.node [v101,v0,v1,v2,v3,v341,v5] .nil .nil) (.node [v101,v0,v1,v2,v3,v5] .nil .nil)) (.node [v101,v0,v1,v2,v3,v5,v690] (.node [v101,v0,v1,v2,v3,v5,v681] .nil .nil) .nil)) (.node [v101,v0,v1,v2,v3,v5,v183] (.node [v101,v0,v1,v2,v3,v5,v697] (.node [v101,v0,v1,v2,v3,v5,v33] .nil .nil) (.node [v101,v0,v1,v2,v3,v5,v231] .nil .nil)) (.node [v101,v0,v1,v2,v4,v132,v5] (.node [v101,v0,v1,v2,v3,v33] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrlr : everyKey (rowOK 5 tree_5) tree_6lrlrlr = true := by decide +kernel
def tree_6lrlrl : BinaryTree (List W) := .node [v101,v0,v1,v2,v288,v3,v5] tree_6lrlrll tree_6lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by
  change (_ && everyKey _ tree_6lrlrll && everyKey _ tree_6lrlrlr) = true
  rw [ok_tree_6lrlrll, ok_tree_6lrlrlr]
  decide +kernel
def tree_6lrlrrl : BinaryTree (List W) := (.node [v153,v530,v0,v1,v2,v3,v4] (.node [v153,v135,v0,v1,v2,v3,v4] (.node [v153,v153,v0,v1,v2,v3,v4] (.node [v156,v0,v1,v2,v3,v4,v5] (.node [v156,v0,v1,v2,v768,v3,v5] .nil .nil) (.node [v156,v0,v1,v2,v3,v5] .nil .nil)) (.node [v153,v170,v0,v1,v2,v3,v4] (.node [v153,v20,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v153,v172,v0,v1,v2,v3,v4] (.node [v153,v531,v0,v1,v2,v3,v4] (.node [v153,v91,v0,v1,v2,v3,v4] .nil .nil) (.node [v153,v193,v0,v1,v2,v3,v4] .nil .nil)) (.node [v153,v138,v0,v1,v2,v3,v4] (.node [v153,v221,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v153,v0,v718,v1,v2,v3,v4] (.node [v153,v725,v0,v1,v2,v3,v4] (.node [v153,v234,v0,v1,v2,v3,v4] (.node [v153,v514,v0,v1,v2,v3,v4] .nil .nil) (.node [v153,v258,v0,v1,v2,v3,v4] .nil .nil)) (.node [v153,v680,v0,v1,v2,v3,v4] (.node [v153,v264,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v153,v0,v194,v1,v2,v3,v4] (.node [v153,v0,v528,v1,v2,v3,v4] (.node [v153,v0,v133,v1,v2,v3,v4] .nil .nil) (.node [v153,v0,v498,v1,v2,v3,v4] .nil .nil)) (.node [v153,v0,v8,v1,v2,v3,v4] (.node [v153,v0,v235,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrrl : everyKey (rowOK 5 tree_5) tree_6lrlrrl = true := by decide +kernel
def tree_6lrlrrr : BinaryTree (List W) := (.node [v153,v0,v1,v2,v3,v3,v4] (.node [v153,v0,v1,v42,v2,v3,v4] (.node [v153,v0,v1,v727,v2,v3,v4] (.node [v153,v0,v31,v1,v2,v3,v4] (.node [v153,v0,v716,v1,v2,v3,v4] .nil .nil) (.node [v153,v0,v323,v1,v2,v3,v4] .nil .nil)) (.node [v153,v0,v1,v338,v2,v3,v4] (.node [v153,v0,v1,v330,v2,v3,v4] .nil .nil) .nil)) (.node [v153,v0,v1,v2,v358,v3,v4] (.node [v153,v0,v1,v2,v735,v3,v4] (.node [v153,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v153,v0,v1,v2,v288,v3,v4] .nil .nil)) (.node [v153,v0,v1,v2,v768,v3,v4] (.node [v153,v0,v1,v2,v357,v3,v4] .nil .nil) .nil))) (.node [v153,v0,v1,v2,v3,v4,v535] (.node [v153,v0,v1,v2,v3,v173,v4] (.node [v153,v0,v1,v2,v3,v310,v4] (.node [v153,v0,v1,v2,v3,v259,v4] .nil .nil) (.node [v153,v0,v1,v2,v3,v331,v4] .nil .nil)) (.node [v153,v0,v1,v2,v3,v4,v746] (.node [v153,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v153,v0,v1,v2,v3,v4,v132] (.node [v153,v0,v1,v2,v3,v4,v341] (.node [v153,v0,v1,v2,v3,v4,v536] .nil .nil) .nil) (.node [v153,v0,v1,v2,v3,v4,v681] (.node [v153,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrrr : everyKey (rowOK 5 tree_5) tree_6lrlrrr = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := .node [v153,v0,v309,v1,v2,v3,v4] tree_6lrlrrl tree_6lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by
  change (_ && everyKey _ tree_6lrlrrl && everyKey _ tree_6lrlrrr) = true
  rw [ok_tree_6lrlrrl, ok_tree_6lrlrrr]
  decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v101,v0,v1,v2,v132,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v101,v221,v0,v1,v2,v3,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrlll : BinaryTree (List W) := (.node [v821,v0,v1,v2,v3,v4,v5] (.node [v153,v0,v1,v2,v3,v132,v5] (.node [v153,v0,v1,v2,v3,v4,v231] (.node [v153,v0,v1,v2,v3,v4,v33] (.node [v153,v0,v1,v2,v3,v4,v766] .nil .nil) (.node [v153,v0,v1,v2,v3,v4,v697] .nil .nil)) (.node [v153,v0,v1,v2,v3,v132] (.node [v153,v0,v1,v2,v3,v4,v183] .nil .nil) .nil)) (.node [v162,v0,v1,v2,v3,v4,v5] (.node [v153,v0,v1,v2,v4,v33] (.node [v153,v0,v1,v2,v4,v5,v33] .nil .nil) (.node [v814,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v817,v0,v1,v2,v3,v4,v5] (.node [v819,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v824,v0,v1,v2,v3,v4,v5] (.node [v164,v0,v1,v2,v3,v4,v5] (.node [v161,v0,v1,v2,v4,v5] (.node [v161,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v161,v0,v1,v2,v4,v5,v231] .nil .nil)) (.node [v164,v0,v1,v2,v4,v5,v183] (.node [v164,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v174,v0,v1,v2,v3,v4] (.node [v165,v0,v1,v2,v3,v4,v5] (.node [v823,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v174,v0,v1,v2,v358,v3,v4] .nil .nil)) (.node [v835,v0,v1,v2,v3,v4,v5] (.node [v174,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlll : everyKey (rowOK 5 tree_5) tree_6lrrlll = true := by decide +kernel
def tree_6lrrllr : BinaryTree (List W) := (.node [v20,v172,v0,v3,v4,v5] (.node [v1686,v0,v1,v2,v3,v4,v5] (.node [v1687,v0,v1,v2,v3,v4,v5] (.node [v841,v0,v1,v2,v3,v4,v5] (.node [v1688,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1689,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v844,v0,v1,v2,v3,v4,v5] (.node [v839,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v20,v193,v0,v1,v3,v4,v5] (.node [v20,v91,v0,v1,v3,v4,v5] (.node [v1690,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v20,v531,v0,v1,v3,v4,v5] .nil .nil)) (.node [v20,v172,v0,v2,v3,v4,v5] (.node [v20,v172,v0,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v20,v0,v1,v2,v255,v3,v4] (.node [v20,v0,v1,v150,v2,v3,v4] (.node [v20,v0,v8,v2,v3,v4,v5] (.node [v20,v221,v0,v1,v3,v4,v5] .nil .nil) (.node [v20,v0,v1,v42,v3,v4,v5] .nil .nil)) (.node [v20,v0,v1,v150,v3,v4,v5] (.node [v20,v0,v1,v150,v3,v4] .nil .nil) .nil)) (.node [v20,v0,v1,v2,v3,v4,v33] (.node [v20,v0,v1,v2,v3,v4,v5] (.node [v20,v0,v1,v2,v3,v173,v4] .nil .nil) (.node [v20,v0,v1,v2,v3,v4,v257] .nil .nil)) (.node [v20,v0,v1,v288,v3,v4,v5] (.node [v20,v0,v1,v2,v3,v132,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrllr : everyKey (rowOK 5 tree_5) tree_6lrrllr = true := by decide +kernel
def tree_6lrrll : BinaryTree (List W) := .node [v1691,v0,v1,v2,v3,v4,v5] tree_6lrrlll tree_6lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by
  change (_ && everyKey _ tree_6lrrlll && everyKey _ tree_6lrrllr) = true
  rw [ok_tree_6lrrlll, ok_tree_6lrrllr]
  decide +kernel
def tree_6lrrlrl : BinaryTree (List W) := (.node [v170,v0,v1,v2,v3,v132,v5] (.node [v170,v0,v8,v2,v3,v4,v5] (.node [v170,v172,v0,v2,v3,v4,v5] (.node [v850,v0,v1,v2,v3,v4,v5] (.node [v850,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v1692,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v170,v0,v235,v2,v3,v4,v5] (.node [v170,v234,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v170,v0,v1,v2,v3,v4,v5] (.node [v170,v0,v1,v2,v457,v3,v4] (.node [v170,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v170,v0,v1,v2,v3,v173,v4] .nil .nil)) (.node [v170,v0,v1,v2,v3,v4,v33] (.node [v170,v0,v1,v2,v3,v4,v461] .nil .nil) .nil))) (.node [v1693,v0,v1,v2,v3,v4,v5] (.node [v1694,v0,v1,v2,v3,v4,v5] (.node [v170,v1,v2,v3,v4,v5,v183] (.node [v170,v0,v2,v3,v4,v5,v183] .nil .nil) (.node [v170,v2,v3,v4,v5,v183] .nil .nil)) (.node [v858,v0,v1,v2,v3,v4,v5] (.node [v859,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1695,v0,v1,v2,v3,v4,v5] (.node [v1696,v0,v1,v2,v3,v4,v5] (.node [v1697,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1698,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1699,v0,v1,v2,v3,v4,v5] (.node [v1700,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlrl : everyKey (rowOK 5 tree_5) tree_6lrrlrl = true := by decide +kernel
def tree_6lrrlrr : BinaryTree (List W) := (.node [v135,v0,v52,v2,v3,v4,v5] (.node [v135,v0,v1,v2,v3,v173,v4] (.node [v135,v0,v1,v150,v2,v3,v4] (.node [v135,v0,v212,v2,v3,v4,v5] (.node [v1701,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v135,v0,v1,v330,v2,v4,v5] .nil .nil)) (.node [v135,v0,v1,v2,v217,v3,v4] (.node [v135,v0,v1,v2,v208,v3,v5] .nil .nil) .nil)) (.node [v135,v0,v1,v2,v3,v218,v5] (.node [v135,v0,v1,v2,v3,v4,v215] (.node [v135,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v135,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v135,v0,v1,v3,v331,v4,v5] (.node [v135,v0,v1,v2,v3,v132,v5] .nil .nil) .nil))) (.node [v91,v0,v8,v1,v3,v4,v5] (.node [v669,v0,v1,v2,v3,v173,v4] (.node [v732,v0,v1,v2,v3,v4,v5] (.node [v732,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v753,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v869,v0,v1,v2,v3,v4,v5] (.node [v669,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v91,v0,v1,v2,v203,v3,v4] (.node [v91,v0,v1,v150,v2,v3,v4] (.node [v91,v0,v1,v42,v2,v3,v5] .nil .nil) .nil) (.node [v91,v0,v1,v2,v3,v173,v4] (.node [v91,v0,v1,v2,v3,v173] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlrr : everyKey (rowOK 5 tree_5) tree_6lrrlrr = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := .node [v1702,v0,v1,v2,v3,v4,v5] tree_6lrrlrl tree_6lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by
  change (_ && everyKey _ tree_6lrrlrl && everyKey _ tree_6lrrlrr) = true
  rw [ok_tree_6lrrlrl, ok_tree_6lrrlrr]
  decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v20,v0,v1,v3,v331,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrll : BinaryTree (List W) := (.node [v531,v0,v1,v150,v2,v3,v4] (.node [v89,v0,v1,v2,v3,v4] (.node [v91,v0,v1,v2,v3,v132,v5] (.node [v91,v0,v1,v2,v3,v4,v205] (.node [v91,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v91,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v89,v0,v1,v150,v2,v3,v4] (.node [v91,v0,v1,v3,v4,v341,v5] .nil .nil) .nil)) (.node [v192,v0,v1,v3,v4,v5] (.node [v192,v0,v1,v2,v3,v4,v5] (.node [v89,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v192,v0,v1,v3,v4,v536,v5] .nil .nil)) (.node [v531,v0,v8,v1,v3,v4,v5] (.node [v1703,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v191,v0,v1,v3,v4,v5] (.node [v531,v0,v1,v2,v3,v132,v5] (.node [v531,v0,v1,v2,v3,v4,v5] (.node [v531,v0,v1,v2,v3,v173,v4] .nil .nil) (.node [v531,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v191,v0,v1,v2,v3,v4,v5] (.node [v531,v0,v1,v3,v4,v5,v766] .nil .nil) .nil)) (.node [v533,v0,v1,v2,v3,v4,v5] (.node [v468,v0,v1,v2,v3,v4,v5] (.node [v191,v0,v1,v3,v4,v5,v690] .nil .nil) (.node [v468,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v193,v0,v194,v1,v3,v4,v5] (.node [v193,v221,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrll : everyKey (rowOK 5 tree_5) tree_6lrrrll = true := by decide +kernel
def tree_6lrrrlr : BinaryTree (List W) := (.node [v195,v0,v1,v3,v4,v5,v183] (.node [v193,v0,v1,v2,v3,v132,v5] (.node [v193,v0,v1,v2,v3,v4,v5] (.node [v193,v0,v1,v455,v2,v3,v4] (.node [v193,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v193,v0,v1,v2,v3,v173,v4] .nil .nil)) (.node [v193,v0,v1,v2,v3,v4,v33] (.node [v193,v0,v1,v2,v3,v4,v459] .nil .nil) .nil)) (.node [v883,v0,v1,v2,v3,v4,v5] (.node [v193,v194,v1,v2,v3,v4,v5] (.node [v193,v0,v1,v3,v4,v5,v231] .nil .nil) (.node [v193,v194,v1,v3,v4,v5] .nil .nil)) (.node [v195,v0,v1,v3,v4,v5] (.node [v195,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v892,v0,v1,v2,v3,v4,v5] (.node [v1704,v0,v1,v2,v3,v4,v5] (.node [v78,v0,v1,v2,v3,v4,v5] (.node [v885,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v78,v0,v1,v2,v3,v132,v5] .nil .nil)) (.node [v892,v0,v1,v150,v2,v3,v4] (.node [v534,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1705,v0,v1,v2,v3,v4,v5] (.node [v1706,v0,v1,v2,v3,v4,v5] (.node [v1707,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1708,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v214,v0,v1,v2,v3,v4,v5] (.node [v214,v0,v1,v330,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrlr : everyKey (rowOK 5 tree_5) tree_6lrrrlr = true := by decide +kernel
def tree_6lrrrl : BinaryTree (List W) := .node [v193,v0,v8,v1,v3,v4,v5] tree_6lrrrll tree_6lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by
  change (_ && everyKey _ tree_6lrrrll && everyKey _ tree_6lrrrlr) = true
  rw [ok_tree_6lrrrll, ok_tree_6lrrrlr]
  decide +kernel
def tree_6lrrrrl : BinaryTree (List W) := (.node [v172,v0,v31,v2,v3,v4,v5] (.node [v1709,v0,v1,v2,v3,v4,v5] (.node [v1710,v0,v1,v2,v3,v4,v5] (.node [v213,v0,v1,v2,v3,v4] (.node [v213,v0,v1,v330,v2,v3,v4] .nil .nil) (.node [v213,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1711,v0,v1,v2,v3,v4,v5] (.node [v1712,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v172,v530,v0,v2,v3,v4,v5] (.node [v851,v0,v1,v2,v3,v4,v5] (.node [v851,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v1713,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v172,v0,v8,v1,v3,v4,v5] (.node [v172,v234,v0,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v172,v0,v2,v3,v310,v4,v5] (.node [v172,v0,v1,v2,v3,v4,v33] (.node [v172,v0,v1,v2,v3,v173,v4] (.node [v172,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v172,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v172,v0,v2,v288,v3,v4,v5] (.node [v172,v0,v1,v2,v3,v132,v5] .nil .nil) .nil)) (.node [v221,v0,v194,v1,v3,v4,v5] (.node [v917,v0,v1,v150,v2,v3,v4] (.node [v915,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v917,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v221,v0,v1,v150,v2,v3,v4] (.node [v221,v0,v8,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrrl = true := by decide +kernel
def tree_6lrrrrr : BinaryTree (List W) := (.node [v1714,v0,v1,v2,v3,v4,v5] (.node [v1715,v0,v1,v2,v3,v4,v5] (.node [v221,v0,v1,v3,v4,v5,v231] (.node [v221,v0,v1,v2,v3,v4,v33] (.node [v221,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v221,v0,v1,v2,v3,v132,v5] .nil .nil)) (.node [v221,v1,v3,v4,v5,v231] (.node [v221,v1,v2,v3,v4,v5,v231] .nil .nil) .nil)) (.node [v1716,v0,v1,v2,v3,v4,v5] (.node [v922,v0,v1,v2,v3,v4,v5] (.node [v1717,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v921,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1718,v0,v1,v2,v3,v4,v5] (.node [v1719,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v138,v0,v1,v248,v2,v3,v5] (.node [v1720,v0,v1,v2,v3,v4,v5] (.node [v1721,v0,v1,v2,v3,v4,v5] (.node [v1722,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1723,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v138,v0,v309,v1,v2,v4,v5] (.node [v138,v0,v245,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v138,v0,v1,v2,v3,v173,v4] (.node [v138,v0,v1,v150,v2,v3,v4] (.node [v138,v0,v1,v244,v2,v3,v4] .nil .nil) .nil) (.node [v138,v0,v1,v2,v3,v4,v249] (.node [v138,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrrr = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := .node [v221,v0,v1,v2,v3,v173,v4] tree_6lrrrrl tree_6lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by
  change (_ && everyKey _ tree_6lrrrrl && everyKey _ tree_6lrrrrr) = true
  rw [ok_tree_6lrrrrl, ok_tree_6lrrrrr]
  decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v214,v0,v1,v2,v3,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v91,v0,v1,v2,v3,v173,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v153,v0,v1,v2,v3,v4,v690] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v113,v0,v1,v2,v3,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rlllll : BinaryTree (List W) := (.node [v530,v0,v1,v2,v3,v4,v5] (.node [v665,v0,v1,v2,v3,v173,v4] (.node [v138,v0,v2,v3,v310,v4,v5] (.node [v138,v0,v1,v2,v3,v132,v5] (.node [v138,v0,v1,v2,v3,v254,v5] .nil .nil) (.node [v138,v0,v1,v45,v3,v4,v5] .nil .nil)) (.node [v757,v0,v1,v2,v3,v4,v5] (.node [v793,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v530,v0,v31,v1,v2,v3,v5] (.node [v1724,v0,v1,v2,v3,v4,v5] (.node [v665,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v530,v0,v8,v2,v3,v4,v5] .nil .nil)) (.node [v530,v0,v1,v2,v3,v173,v4] (.node [v530,v0,v1,v150,v2,v3,v4] .nil .nil) .nil))) (.node [v200,v0,v2,v3,v4,v5] (.node [v931,v0,v1,v2,v3,v4,v5] (.node [v530,v0,v1,v2,v3,v132,v5] (.node [v530,v0,v1,v2,v3,v4,v33] .nil .nil) (.node [v530,v0,v2,v3,v4,v536,v5] .nil .nil)) (.node [v200,v0,v2,v3,v4,v341,v5] (.node [v200,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v514,v0,v1,v150,v2,v3,v4] (.node [v514,v0,v498,v1,v2,v3,v4] (.node [v1725,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v514,v0,v323,v1,v2,v3,v4] .nil .nil)) (.node [v514,v0,v1,v2,v3,v4,v5] (.node [v514,v0,v1,v2,v3,v173,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllll : everyKey (rowOK 5 tree_5) tree_6rlllll = true := by decide +kernel
def tree_6rllllr : BinaryTree (List W) := (.node [v234,v235,v1,v2,v3,v4,v5] (.node [v234,v0,v8,v2,v3,v4,v5] (.node [v1726,v0,v1,v2,v3,v4,v5] (.node [v514,v0,v1,v2,v3,v132,v5] (.node [v514,v0,v1,v2,v3,v4,v33] .nil .nil) (.node [v514,v0,v2,v3,v4,v5,v690] .nil .nil)) (.node [v234,v0,v235,v2,v3,v4,v5] (.node [v1727,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v234,v0,v1,v2,v3,v4,v33] (.node [v234,v0,v1,v2,v3,v173,v4] (.node [v234,v0,v1,v150,v2,v3,v4] .nil .nil) (.node [v234,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v234,v0,v2,v3,v4,v5,v183] (.node [v234,v0,v1,v2,v3,v132,v5] .nil .nil) .nil))) (.node [v476,v0,v1,v2,v3,v4,v5] (.node [v232,v0,v2,v3,v4,v5] (.node [v845,v0,v1,v2,v3,v4,v5] (.node [v234,v235,v2,v3,v4,v5] .nil .nil) (.node [v232,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1728,v0,v1,v2,v3,v4,v5] (.node [v232,v0,v2,v3,v4,v5,v231] .nil .nil) .nil)) (.node [v1729,v0,v1,v2,v3,v4,v5] (.node [v630,v0,v1,v2,v3,v4,v5] (.node [v476,v0,v1,v2,v3,v4,v33] .nil .nil) (.node [v630,v0,v1,v2,v3,v132,v5] .nil .nil)) (.node [v1730,v0,v1,v2,v3,v4,v5] (.node [v1731,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllllr : everyKey (rowOK 5 tree_5) tree_6rllllr = true := by decide +kernel
def tree_6rllll : BinaryTree (List W) := .node [v514,v0,v1,v2,v3,v4,v681] tree_6rlllll tree_6rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by
  change (_ && everyKey _ tree_6rlllll && everyKey _ tree_6rllllr) = true
  rw [ok_tree_6rlllll, ok_tree_6rllllr]
  decide +kernel
def tree_6rlllrl : BinaryTree (List W) := (.node [v258,v0,v302,v2,v3,v4,v5] (.node [v246,v0,v309,v1,v2,v3,v4] (.node [v247,v0,v309,v1,v2,v3,v5] (.node [v1732,v0,v1,v2,v3,v4,v5] (.node [v940,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1733,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v247,v0,v1,v2,v3,v5] (.node [v247,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1734,v0,v1,v2,v3,v4,v5] (.node [v246,v0,v1,v2,v3,v4,v5] (.node [v246,v0,v1,v2,v3,v4] .nil .nil) (.node [v954,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v258,v0,v133,v1,v2,v4,v5] (.node [v1735,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v258,v0,v1,v2,v3,v173,v4] (.node [v258,v0,v309,v1,v2,v4,v5] (.node [v258,v0,v307,v1,v2,v3,v5] (.node [v258,v0,v305,v1,v3,v4,v5] .nil .nil) (.node [v258,v0,v445,v1,v2,v3,v4] .nil .nil)) (.node [v258,v0,v1,v150,v2,v3,v4] (.node [v258,v0,v1,v330,v2,v4,v5] .nil .nil) .nil)) (.node [v258,v0,v1,v2,v3,v446,v5] (.node [v258,v0,v1,v2,v3,v4,v444] (.node [v258,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v258,v0,v1,v2,v3,v4,v33] .nil .nil)) (.node [v258,v0,v1,v2,v259,v4,v5] (.node [v258,v0,v1,v2,v3,v132,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllrl : everyKey (rowOK 5 tree_5) tree_6rlllrl = true := by decide +kernel
def tree_6rlllrr : BinaryTree (List W) := (.node [v268,v0,v1,v2,v3,v4,v5] (.node [v725,v0,v1,v2,v3,v4,v5] (.node [v728,v0,v1,v2,v3,v4,v5] (.node [v258,v1,v2,v3,v259,v4,v5] (.node [v258,v0,v2,v3,v51,v4,v5] .nil .nil) (.node [v258,v1,v2,v259,v4,v5] .nil .nil)) (.node [v729,v0,v1,v2,v3,v4,v5] (.node [v738,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v958,v0,v1,v2,v3,v4,v5] (.node [v261,v0,v1,v2,v3,v4,v5] (.node [v794,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v760,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v961,v0,v1,v2,v3,v4,v5] (.node [v269,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v264,v0,v1,v150,v2,v3,v4] (.node [v264,v0,v528,v1,v2,v3,v5] (.node [v962,v0,v1,v2,v3,v4,v5] (.node [v962,v0,v1,v2,v3,v173,v4] .nil .nil) (.node [v957,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v264,v0,v1,v42,v2,v3,v5] (.node [v264,v0,v31,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v264,v0,v1,v2,v3,v4,v5] (.node [v264,v0,v1,v2,v3,v173,v4] (.node [v264,v0,v1,v2,v3,v173] .nil .nil) (.node [v264,v0,v1,v2,v3,v173,v5] .nil .nil)) (.node [v264,v0,v1,v2,v3,v535,v5] (.node [v264,v0,v1,v2,v3,v4,v33] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllrr : everyKey (rowOK 5 tree_5) tree_6rlllrr = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := .node [v258,v0,v1,v3,v38,v4,v5] tree_6rlllrl tree_6rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by
  change (_ && everyKey _ tree_6rlllrl && everyKey _ tree_6rlllrr) = true
  rw [ok_tree_6rlllrl, ok_tree_6rlllrr]
  decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v1736,v0,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrll : BinaryTree (List W) := (.node [v270,v0,v1,v2,v3,v4,v5] (.node [v1737,v0,v1,v2,v3,v4,v5] (.node [v969,v0,v1,v2,v3,v4,v5] (.node [v264,v1,v2,v3,v535,v5] (.node [v264,v1,v2,v3,v4,v535,v5] .nil .nil) (.node [v967,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v968,v0,v1,v2,v3,v4,v5] (.node [v1738,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v970,v0,v1,v2,v3,v4,v5] (.node [v1739,v0,v1,v2,v3,v4,v5] (.node [v1740,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v964,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1741,v0,v1,v2,v3,v4,v5] (.node [v1742,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v680,v0,v1,v2,v3,v4,v681] (.node [v680,v0,v1,v150,v2,v3,v4] (.node [v680,v0,v498,v1,v2,v3,v4] (.node [v270,v0,v1,v2,v3,v132,v5] .nil .nil) (.node [v680,v0,v323,v1,v2,v3,v4] .nil .nil)) (.node [v680,v0,v1,v2,v3,v4,v5] (.node [v680,v0,v1,v2,v3,v173,v4] .nil .nil) .nil)) (.node [v680,v1,v2,v3,v4,v681] (.node [v680,v0,v1,v2,v3,v132,v5] (.node [v680,v0,v1,v2,v3,v4,v33] .nil .nil) (.node [v680,v1,v2,v3,v4,v5,v681] .nil .nil)) (.node [v1743,v0,v1,v2,v3,v4,v5] (.node [v1744,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrll : everyKey (rowOK 5 tree_5) tree_6rllrll = true := by decide +kernel
def tree_6rllrlr : BinaryTree (List W) := (.node [v0,v881,v1,v2,v3,v4,v5] (.node [v262,v0,v1,v2,v3,v4,v33] (.node [v1745,v0,v1,v2,v3,v4,v5] (.node [v975,v0,v1,v2,v3,v4,v5] (.node [v1746,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v505,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v262,v0,v1,v2,v3,v4,v5] (.node [v1747,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1748,v1,v2,v3,v4,v5] (.node [v0,v0,v1,v2,v3,v4,v5] (.node [v977,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v936,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1749,v1,v2,v3,v4,v5] (.node [v0,v1750,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v485,v1,v2,v3,v4,v5] (.node [v0,v497,v1,v2,v3,v4,v5] (.node [v0,v1751,v1,v2,v3,v4,v5] (.node [v0,v1752,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1753,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v492,v1,v2,v3,v4,v5] (.node [v0,v1754,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v648,v1,v2,v3,v4,v5] (.node [v0,v649,v1,v2,v3,v4,v5] (.node [v0,v1755,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1756,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v443,v133,v1,v2,v3,v5] (.node [v0,v647,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrlr : everyKey (rowOK 5 tree_5) tree_6rllrlr = true := by decide +kernel
def tree_6rllrl : BinaryTree (List W) := .node [v274,v0,v1,v2,v3,v4,v5] tree_6rllrll tree_6rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by
  change (_ && everyKey _ tree_6rllrll && everyKey _ tree_6rllrlr) = true
  rw [ok_tree_6rllrll, ok_tree_6rllrlr]
  decide +kernel
def tree_6rllrrl : BinaryTree (List W) := (.node [v0,v133,v1,v150,v2,v3,v4] (.node [v0,v720,v1,v2,v3,v4,v5] (.node [v0,v442,v1,v2,v3,v4,v5] (.node [v0,v442,v133,v1,v2,v3,v4] (.node [v0,v443,v1,v2,v3,v5] .nil .nil) (.node [v0,v442,v1,v2,v3,v4] .nil .nil)) (.node [v0,v719,v1,v2,v3,v4,v5] (.node [v0,v718,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1757,v1,v2,v3,v4,v5] (.node [v0,v1758,v1,v2,v3,v4,v5] (.node [v0,v943,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1759,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1760,v1,v2,v3,v4,v5] (.node [v0,v1761,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v796,v1,v2,v3,v4,v5] (.node [v0,v133,v1,v2,v3,v4,v33] (.node [v0,v133,v1,v2,v3,v4,v5] (.node [v0,v133,v1,v2,v3,v173,v4] .nil .nil) (.node [v0,v133,v1,v2,v3,v4,v447] .nil .nil)) (.node [v0,v133,v1,v2,v3,v132,v5] (.node [v0,v133,v1,v2,v3,v448,v5] .nil .nil) .nil)) (.node [v0,v1762,v1,v2,v3,v4,v5] (.node [v0,v653,v1,v2,v3,v173,v4] (.node [v0,v761,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v653,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v528,v1,v150,v2,v3,v4] (.node [v0,v1763,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrrl : everyKey (rowOK 5 tree_5) tree_6rllrrl = true := by decide +kernel
def tree_6rllrrr : BinaryTree (List W) := (.node [v0,v498,v1,v2,v3,v132,v5] (.node [v0,v893,v1,v2,v3,v4,v5] (.node [v0,v1764,v1,v2,v3,v4,v5] (.node [v0,v528,v1,v2,v3,v4,v33] (.node [v0,v528,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v528,v1,v2,v3,v132,v5] .nil .nil)) (.node [v0,v893,v1,v150,v2,v3,v4] (.node [v0,v999,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v498,v1,v2,v3,v4,v5] (.node [v0,v498,v1,v150,v2,v3,v4] (.node [v0,v1765,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v498,v1,v2,v3,v173,v4] .nil .nil)) (.node [v0,v498,v1,v2,v3,v4,v33] (.node [v0,v498,v1,v2,v3,v4,v690] .nil .nil) .nil))) (.node [v0,v194,v1,v2,v3,v132,v5] (.node [v0,v194,v1,v2,v3,v173,v4] (.node [v0,v1766,v1,v2,v3,v4,v5] (.node [v0,v1767,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v194,v1,v150,v2,v3,v4] .nil .nil)) (.node [v0,v194,v1,v2,v3,v4,v33] (.node [v0,v194,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v235,v1,v2,v3,v173,v4] (.node [v0,v235,v1,v150,v2,v3,v4] (.node [v0,v194,v1,v3,v331,v4,v5] .nil .nil) .nil) (.node [v0,v235,v1,v2,v3,v4,v33] (.node [v0,v235,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrrr : everyKey (rowOK 5 tree_5) tree_6rllrrr = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := .node [v0,v528,v1,v2,v3,v173,v4] tree_6rllrrl tree_6rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by
  change (_ && everyKey _ tree_6rllrrl && everyKey _ tree_6rllrrr) = true
  rw [ok_tree_6rllrrl, ok_tree_6rllrrr]
  decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v443,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v264,v0,v1,v2,v3,v132,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrlll : BinaryTree (List W) := (.node [v0,v1000,v1,v2,v3,v4,v5] (.node [v0,v1768,v1,v2,v3,v4,v5] (.node [v0,v478,v1,v2,v3,v4,v33] (.node [v0,v1769,v1,v2,v3,v4,v5] (.node [v0,v235,v2,v3,v310,v4,v5] .nil .nil) (.node [v0,v478,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v633,v1,v2,v3,v132,v5] (.node [v0,v633,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1770,v1,v2,v3,v4,v5] (.node [v0,v1771,v1,v2,v3,v4,v5] (.node [v0,v1772,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1773,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1774,v1,v2,v3,v4,v5] (.node [v0,v1775,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v8,v1,v150,v3,v4,v5] (.node [v0,v8,v1,v42,v3,v4,v5] (.node [v0,v1001,v1,v2,v3,v4,v5] (.node [v0,v1001,v1,v150,v2,v3,v4] .nil .nil) (.node [v0,v8,v31,v2,v3,v4,v5] .nil .nil)) (.node [v0,v8,v1,v150,v3,v4] (.node [v0,v8,v1,v150,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v8,v1,v2,v3,v132,v5] (.node [v0,v8,v1,v2,v3,v4,v5] (.node [v0,v8,v1,v2,v3,v173,v4] .nil .nil) (.node [v0,v8,v1,v2,v3,v4,v33] .nil .nil)) (.node [v0,v8,v1,v3,v331,v4,v5] (.node [v0,v8,v1,v288,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlll : everyKey (rowOK 5 tree_5) tree_6rlrlll = true := by decide +kernel
def tree_6rlrllr : BinaryTree (List W) := (.node [v0,v302,v1,v2,v3,v4,v5] (.node [v0,v1012,v1,v2,v3,v4,v5] (.node [v0,v1776,v1,v2,v3,v4,v5] (.node [v0,v8,v288,v3,v4,v5] (.node [v0,v8,v2,v3,v310,v4,v5] .nil .nil) (.node [v0,v1008,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1013,v1,v2,v3,v4,v5] (.node [v0,v1777,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1778,v1,v2,v3,v4,v5] (.node [v0,v1015,v1,v2,v3,v4,v5] (.node [v0,v1011,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1014,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v212,v2,v3,v4,v5] (.node [v0,v212,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v307,v1,v2,v3,v5] (.node [v0,v305,v1,v2,v3,v4,v5] (.node [v0,v245,v1,v2,v3,v4,v5] (.node [v0,v302,v2,v3,v4,v5] .nil .nil) (.node [v0,v245,v1,v3,v4,v5] .nil .nil)) (.node [v0,v307,v1,v2,v3,v4,v5] (.node [v0,v305,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1779,v1,v2,v3,v4,v5] (.node [v0,v445,v1,v2,v3,v4,v5] (.node [v0,v445,v1,v2,v3,v4] .nil .nil) (.node [v0,v1780,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v309,v1,v2,v3,v173,v4] (.node [v0,v309,v1,v150,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrllr : everyKey (rowOK 5 tree_5) tree_6rlrllr = true := by decide +kernel
def tree_6rlrll : BinaryTree (List W) := .node [v0,v8,v2,v288,v3,v4,v5] tree_6rlrlll tree_6rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by
  change (_ && everyKey _ tree_6rlrlll && everyKey _ tree_6rlrllr) = true
  rw [ok_tree_6rlrlll, ok_tree_6rlrllr]
  decide +kernel
def tree_6rlrlrl : BinaryTree (List W) := (.node [v0,v1781,v1,v2,v3,v4,v5] (.node [v0,v309,v2,v310,v4,v5] (.node [v0,v309,v1,v2,v3,v132,v5] (.node [v0,v309,v1,v2,v3,v4,v33] (.node [v0,v309,v1,v2,v3,v4,v286] .nil .nil) (.node [v0,v309,v1,v2,v3,v253,v5] .nil .nil)) (.node [v0,v309,v2,v3,v310,v4,v5] (.node [v0,v309,v1,v2,v310,v4,v5] .nil .nil) .nil)) (.node [v0,v714,v1,v2,v3,v4,v5] (.node [v0,v716,v1,v2,v3,v4,v5] (.node [v0,v1782,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v798,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1783,v1,v2,v3,v4,v5] (.node [v0,v763,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v31,v1,v2,v3,v173] (.node [v0,v1044,v1,v2,v3,v4,v5] (.node [v0,v1784,v1,v2,v3,v4,v5] (.node [v0,v1785,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1044,v1,v2,v3,v173,v4] .nil .nil)) (.node [v0,v31,v1,v150,v2,v3,v4] (.node [v0,v31,v1,v42,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v31,v1,v2,v3,v4,v33] (.node [v0,v31,v1,v2,v3,v173,v5] (.node [v0,v31,v1,v2,v3,v173,v4] .nil .nil) (.node [v0,v31,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v31,v1,v2,v3,v132,v5] (.node [v0,v31,v1,v2,v3,v536,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlrl : everyKey (rowOK 5 tree_5) tree_6rlrlrl = true := by decide +kernel
def tree_6rlrlrr : BinaryTree (List W) := (.node [v0,v278,v1,v2,v3,v132,v5] (.node [v0,v1786,v1,v2,v3,v4,v5] (.node [v0,v1047,v1,v2,v3,v4,v5] (.node [v0,v1049,v1,v2,v3,v4,v5] (.node [v0,v31,v2,v3,v536,v5] .nil .nil) (.node [v0,v1787,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1788,v1,v2,v3,v4,v5] (.node [v0,v1789,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v40,v2,v3,v4,v5] (.node [v0,v40,v1,v2,v3,v4,v5] (.node [v0,v1050,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v40,v2,v3,v4,v341,v5] .nil .nil)) (.node [v0,v278,v1,v2,v3,v4,v5] (.node [v0,v1790,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v323,v2,v3,v4,v5,v690] (.node [v0,v323,v1,v2,v3,v4,v690] (.node [v0,v323,v1,v2,v3,v173,v4] (.node [v0,v323,v1,v150,v2,v3,v4] .nil .nil) (.node [v0,v323,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v323,v1,v2,v3,v132,v5] (.node [v0,v323,v1,v2,v3,v4,v33] .nil .nil) .nil)) (.node [v0,v1791,v1,v2,v3,v4,v5] (.node [v0,v1792,v1,v2,v3,v4,v5] (.node [v0,v323,v2,v3,v4,v690] .nil .nil) (.node [v0,v320,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v325,v1,v2,v3,v4,v5] (.node [v0,v326,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlrr : everyKey (rowOK 5 tree_5) tree_6rlrlrr = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := .node [v0,v31,v2,v3,v4,v536,v5] tree_6rlrlrl tree_6rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by
  change (_ && everyKey _ tree_6rlrlrl && everyKey _ tree_6rlrlrr) = true
  rw [ok_tree_6rlrlrl, ok_tree_6rlrlrr]
  decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v309,v1,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrll : BinaryTree (List W) := (.node [v0,v1,v516,v2,v3,v4,v5] (.node [v0,v229,v2,v3,v4,v5,v231] (.node [v0,v1057,v1,v2,v3,v4,v5] (.node [v0,v280,v1,v2,v3,v4,v5] (.node [v0,v1060,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v280,v1,v2,v3,v4,v33] .nil .nil)) (.node [v0,v229,v2,v3,v4,v5] (.node [v0,v229,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1793,v2,v3,v4,v5] (.node [v0,v1,v1794,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1795,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v507,v2,v3,v4,v5] (.node [v0,v1,v1796,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v662,v2,v3,v4,v5] (.node [v0,v1,v1797,v2,v3,v4,v5] (.node [v0,v1,v513,v2,v3,v4,v5] (.node [v0,v1,v1798,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v661,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1799,v2,v3,v4,v5] (.node [v0,v1,v660,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v244,v2,v3,v4,v5] (.node [v0,v1,v248,v2,v3,v5] (.node [v0,v1,v248,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v244,v2,v3,v4] .nil .nil)) (.node [v0,v1,v730,v2,v3,v4,v5] (.node [v0,v1,v1003,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrll : everyKey (rowOK 5 tree_5) tree_6rlrrll = true := by decide +kernel
def tree_6rlrrlr : BinaryTree (List W) := (.node [v0,v1,v1091,v2,v3,v4,v5] (.node [v0,v1,v1800,v2,v3,v4,v5] (.node [v0,v1,v1083,v2,v3,v4,v5] (.node [v0,v1,v1622,v2,v3,v4,v5] (.node [v0,v1,v722,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1801,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v846,v2,v3,v4,v5] (.node [v0,v1,v1082,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v847,v2,v3,v4,v5] (.node [v0,v1,v848,v2,v3,v4,v5] (.node [v0,v1,v1802,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v52,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1091,v150,v2,v3,v4] (.node [v0,v1,v1803,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v330,v2,v3,v132,v5] (.node [v0,v1,v330,v2,v3,v4,v219] (.node [v0,v1,v330,v2,v3,v173,v4] (.node [v0,v1,v330,v150,v2,v3,v4] .nil .nil) (.node [v0,v1,v330,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v330,v2,v3,v220,v5] (.node [v0,v1,v330,v2,v3,v4,v33] .nil .nil) .nil)) (.node [v0,v1,v1804,v2,v3,v4,v5] (.node [v0,v1,v330,v3,v331,v4,v5] (.node [v0,v1,v330,v2,v331,v4,v5] .nil .nil) (.node [v0,v1,v330,v331,v4,v5] .nil .nil)) (.node [v0,v1,v338,v2,v3,v4,v5] (.node [v0,v1,v338,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrlr : everyKey (rowOK 5 tree_5) tree_6rlrrlr = true := by decide +kernel
def tree_6rlrrl : BinaryTree (List W) := .node [v0,v1,v727,v2,v3,v4,v5] tree_6rlrrll tree_6rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by
  change (_ && everyKey _ tree_6rlrrll && everyKey _ tree_6rlrrlr) = true
  rw [ok_tree_6rlrrll, ok_tree_6rlrrlr]
  decide +kernel
def tree_6rlrrrl : BinaryTree (List W) := (.node [v0,v1,v42,v2,v3,v4,v5] (.node [v0,v1,v12,v42,v2,v3,v4] (.node [v0,v1,v1093,v2,v3,v4,v5] (.node [v0,v1,v765,v2,v3,v4,v5] (.node [v0,v1,v128,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1805,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1094,v2,v3,v4,v5] (.node [v0,v1,v1806,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v12,v2,v3,v4,v5] (.node [v0,v1,v12,v2,v3,v173,v4] (.node [v0,v1,v12,v150,v2,v3,v4] .nil .nil) (.node [v0,v1,v12,v2,v3,v4] .nil .nil)) (.node [v0,v1,v42,v2,v3,v173,v4] (.node [v0,v1,v42,v150,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v317,v2,v3,v4,v5] (.node [v0,v1,v42,v3,v4,v341,v5] (.node [v0,v1,v42,v2,v3,v341,v5] (.node [v0,v1,v42,v2,v3,v4,v33] .nil .nil) (.node [v0,v1,v42,v2,v3,v132,v5] .nil .nil)) (.node [v0,v1,v1807,v2,v3,v4,v5] (.node [v0,v1,v42,v3,v341,v5] .nil .nil) .nil)) (.node [v0,v1,v1808,v2,v3,v4,v5] (.node [v0,v1,v1809,v2,v3,v4,v5] (.node [v0,v1,v1100,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1810,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v66,v2,v3,v4,v5] (.node [v0,v1,v1811,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrrl : everyKey (rowOK 5 tree_5) tree_6rlrrrl = true := by decide +kernel
def tree_6rlrrrr : BinaryTree (List W) := (.node [v0,v1,v150,v2,v3,v331,v4] (.node [v0,v1,v150,v2,v1002,v3,v4] (.node [v0,v1,v282,v2,v3,v132,v5] (.node [v0,v1,v1812,v2,v3,v4,v5] (.node [v0,v1,v66,v3,v4,v5] .nil .nil) (.node [v0,v1,v282,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v150,v2,v2,v3,v4] (.node [v0,v1,v150,v150,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v150,v2,v3,v259,v4] (.node [v0,v1,v150,v2,v358,v3,v4] (.node [v0,v1,v150,v2,v288,v3,v4] .nil .nil) (.node [v0,v1,v150,v2,v768,v3,v4] .nil .nil)) (.node [v0,v1,v150,v2,v3,v182,v4] (.node [v0,v1,v150,v2,v3,v310,v4] .nil .nil) .nil))) (.node [v0,v1,v150,v2,v3,v4,v132] (.node [v0,v1,v150,v2,v3,v4,v536] (.node [v0,v1,v150,v2,v3,v4] (.node [v0,v1,v150,v2,v3,v173,v4] .nil .nil) (.node [v0,v1,v150,v2,v3,v4,v535] .nil .nil)) (.node [v0,v1,v150,v2,v3,v4,v341] (.node [v0,v1,v150,v2,v3,v4,v428] .nil .nil) .nil)) (.node [v0,v1,v150,v2,v3,v4,v681] (.node [v0,v1,v150,v2,v3,v4,v918] (.node [v0,v1,v150,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v150,v2,v3,v4,v766] (.node [v0,v1,v150,v2,v3,v4,v690] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrrr : everyKey (rowOK 5 tree_5) tree_6rlrrrr = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := .node [v0,v1,v66,v3,v4,v536,v5] tree_6rlrrrl tree_6rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by
  change (_ && everyKey _ tree_6rlrrrl && everyKey _ tree_6rlrrrr) = true
  rw [ok_tree_6rlrrrl, ok_tree_6rlrrrr]
  decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v800,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1813,v1,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v235,v1,v2,v3,v132,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrllll : BinaryTree (List W) := (.node [v0,v1,v540,v2,v3,v4,v5] (.node [v0,v1,v150,v3,v4,v766] (.node [v0,v1,v150,v2,v3,v132] (.node [v0,v1,v150,v2,v3,v4,v231] (.node [v0,v1,v150,v2,v3,v4,v697] .nil .nil) (.node [v0,v1,v150,v2,v3,v4,v183] .nil .nil)) (.node [v0,v1,v150,v3,v4,v5,v766] (.node [v0,v1,v150,v2,v3,v132,v5] .nil .nil) .nil)) (.node [v0,v1,v225,v2,v3,v4,v5] (.node [v0,v1,v455,v2,v3,v4,v5] (.node [v0,v1,v455,v2,v3,v4] .nil .nil) (.node [v0,v1,v225,v2,v3,v4] .nil .nil)) (.node [v0,v1,v541,v2,v3,v4,v5] (.node [v0,v1,v538,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v318,v2,v3,v4,v33] (.node [v0,v1,v236,v3,v4,v5,v690] (.node [v0,v1,v236,v2,v3,v4,v5] (.node [v0,v1,v539,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v236,v3,v4,v5] .nil .nil)) (.node [v0,v1,v318,v2,v3,v4,v5] (.node [v0,v1,v318,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v180,v3,v4,v5,v183] (.node [v0,v1,v180,v2,v3,v4,v5] (.node [v0,v1,v537,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v180,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1814,v3,v4,v5] (.node [v0,v1,v2,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllll : everyKey (rowOK 5 tree_5) tree_6rrllll = true := by decide +kernel
def tree_6rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v208,v3,v5] (.node [v0,v1,v2,v97,v3,v4,v5] (.node [v0,v1,v2,v553,v3,v4,v5] (.node [v0,v1,v2,v1116,v3,v4,v5] (.node [v0,v1,v2,v1815,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v555,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v556,v3,v4,v5] (.node [v0,v1,v2,v436,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1816,v3,v4,v5] (.node [v0,v1,v2,v203,v3,v4,v5] (.node [v0,v1,v2,v203,v3,v4] .nil .nil) (.node [v0,v1,v2,v1115,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v208,v3,v4,v5] (.node [v0,v1,v2,v75,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v1183,v3,v4,v5] (.node [v0,v1,v2,v1004,v3,v4,v5] (.node [v0,v1,v2,v217,v3,v4,v5] (.node [v0,v1,v2,v217,v3,v4] .nil .nil) (.node [v0,v1,v2,v735,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v46,v3,v4,v5] (.node [v0,v1,v2,v739,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v914,v3,v4,v5] (.node [v0,v1,v2,v1817,v3,v4,v5] (.node [v0,v1,v2,v1182,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1818,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v457,v3,v4,v5] (.node [v0,v1,v2,v457,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlllr : everyKey (rowOK 5 tree_5) tree_6rrlllr = true := by decide +kernel
def tree_6rrlll : BinaryTree (List W) := .node [v0,v1,v2,v1819,v3,v4,v5] tree_6rrllll tree_6rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by
  change (_ && everyKey _ tree_6rrllll && everyKey _ tree_6rrlllr) = true
  rw [ok_tree_6rrllll, ok_tree_6rrlllr]
  decide +kernel
def tree_6rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v251,v3,v4] (.node [v0,v1,v2,v1820,v3,v4,v5] (.node [v0,v1,v2,v913,v3,v4,v5] (.node [v0,v1,v2,v1117,v3,v4,v5] (.node [v0,v1,v2,v255,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v45,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1821,v3,v4,v5] (.node [v0,v1,v2,v1822,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1005,v3,v4,v5] (.node [v0,v1,v2,v34,v3,v4,v5] (.node [v0,v1,v2,v34,v288,v3,v5] .nil .nil) (.node [v0,v1,v2,v34,v3,v5] .nil .nil)) (.node [v0,v1,v2,v251,v288,v3,v4] (.node [v0,v1,v2,v298,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v288,v3,v4,v5] (.node [v0,v1,v2,v1063,v3,v4,v5] (.node [v0,v1,v2,v1002,v3,v4,v5] (.node [v0,v1,v2,v251,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1120,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v288,v3,v173,v4] (.node [v0,v1,v2,v1009,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1215,v3,v4,v5] (.node [v0,v1,v2,v288,v3,v132,v5] (.node [v0,v1,v2,v288,v3,v4,v33] .nil .nil) (.node [v0,v1,v2,v1215,v3,v173,v4] .nil .nil)) (.node [v0,v1,v2,v358,v3,v4,v5] (.node [v0,v1,v2,v358,v3,v173,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllrl : everyKey (rowOK 5 tree_5) tree_6rrllrl = true := by decide +kernel
def tree_6rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v768,v3,v173,v4] (.node [v0,v1,v2,v357,v3,v4,v5] (.node [v0,v1,v2,v358,v132,v5] (.node [v0,v1,v2,v358,v3,v132,v5] (.node [v0,v1,v2,v358,v3,v4,v33] .nil .nil) (.node [v0,v1,v2,v358,v4,v132,v5] .nil .nil)) (.node [v0,v1,v2,v357,v3,v4] (.node [v0,v1,v2,v801,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1225,v3,v4,v5] (.node [v0,v1,v2,v1223,v3,v4,v5] (.node [v0,v1,v2,v1218,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1222,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1227,v3,v4,v5] (.node [v0,v1,v2,v1224,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v473,v3,v4,v5] (.node [v0,v1,v2,v768,v3,v132,v5] (.node [v0,v1,v2,v768,v3,v4,v33] (.node [v0,v1,v2,v768,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v768,v3,v166,v5] .nil .nil)) (.node [v0,v1,v2,v768,v4,v33] (.node [v0,v1,v2,v768,v4,v5,v33] .nil .nil) .nil)) (.node [v0,v1,v2,v1232,v3,v4,v5] (.node [v0,v1,v2,v1632,v3,v4,v5] (.node [v0,v1,v2,v349,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1233,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1231,v3,v4,v5] (.node [v0,v1,v2,v1234,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllrr : everyKey (rowOK 5 tree_5) tree_6rrllrr = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := .node [v0,v1,v2,v358,v3,v4,v177] tree_6rrllrl tree_6rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by
  change (_ && everyKey _ tree_6rrllrl && everyKey _ tree_6rrllrr) = true
  rw [ok_tree_6rrllrl, ok_tree_6rrllrr]
  decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v255,v3,v4] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1588,v4,v5] (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v181,v3,v4,v5] (.node [v0,v1,v2,v227,v4,v5] (.node [v0,v1,v2,v227,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v227,v4,v5,v231] .nil .nil)) (.node [v0,v1,v2,v181,v4,v5,v183] (.node [v0,v1,v2,v181,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v160,v4,v5] (.node [v0,v1,v2,v3,v3,v132,v5] (.node [v0,v1,v2,v3,v3,v4,v33] .nil .nil) (.node [v0,v1,v2,v3,v160,v4] .nil .nil)) (.node [v0,v1,v2,v3,v151,v4,v5] (.node [v0,v1,v2,v3,v151,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1270,v4,v5] (.node [v0,v1,v2,v3,v420,v4,v5] (.node [v0,v1,v2,v3,v472,v4,v5] (.node [v0,v1,v2,v3,v1589,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v410,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1591,v4,v5] (.node [v0,v1,v2,v3,v419,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1823,v4,v5] (.node [v0,v1,v2,v3,v805,v4,v5] (.node [v0,v1,v2,v3,v1824,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1592,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1595,v4,v5] (.node [v0,v1,v2,v3,v774,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrll : everyKey (rowOK 5 tree_5) tree_6rrlrll = true := by decide +kernel
def tree_6rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v956,v4,v5] (.node [v0,v1,v2,v3,v1268,v4,v5] (.node [v0,v1,v2,v3,v804,v4,v5] (.node [v0,v1,v2,v3,v1825,v4,v5] (.node [v0,v1,v2,v3,v1826,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1827,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1828,v4,v5] (.node [v0,v1,v2,v3,v792,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1829,v4,v5] (.node [v0,v1,v2,v3,v778,v4,v5] (.node [v0,v1,v2,v3,v1830,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1831,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v953,v4,v5] (.node [v0,v1,v2,v3,v803,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v807,v4,v5] (.node [v0,v1,v2,v3,v259,v132,v5] (.node [v0,v1,v2,v3,v259,v4,v5] (.node [v0,v1,v2,v3,v259,v173,v4] .nil .nil) (.node [v0,v1,v2,v3,v259,v4,v33] .nil .nil)) (.node [v0,v1,v2,v3,v1832,v4,v5] (.node [v0,v1,v2,v3,v1833,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1834,v4,v5] (.node [v0,v1,v2,v3,v1835,v4,v5] (.node [v0,v1,v2,v3,v777,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1836,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1837,v4,v5] (.node [v0,v1,v2,v3,v424,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrlr : everyKey (rowOK 5 tree_5) tree_6rrlrlr = true := by decide +kernel
def tree_6rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v1838,v4,v5] tree_6rrlrll tree_6rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by
  change (_ && everyKey _ tree_6rrlrll && everyKey _ tree_6rrlrlr) = true
  rw [ok_tree_6rrlrll, ok_tree_6rrlrlr]
  decide +kernel
def tree_6rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v216,v4,v5] (.node [v0,v1,v2,v3,v310,v4,v33] (.node [v0,v1,v2,v3,v51,v4,v5] (.node [v0,v1,v2,v3,v1839,v4,v5] (.node [v0,v1,v2,v3,v1840,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v806,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v310,v4,v5] (.node [v0,v1,v2,v3,v310,v173,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v776,v4,v5] (.node [v0,v1,v2,v3,v1841,v4,v5] (.node [v0,v1,v2,v3,v310,v132,v5] .nil .nil) (.node [v0,v1,v2,v3,v1842,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v216,v4] (.node [v0,v1,v2,v3,v216,v331,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v331,v4,v33] (.node [v0,v1,v2,v3,v38,v4,v5] (.node [v0,v1,v2,v3,v182,v4] (.node [v0,v1,v2,v3,v1119,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v182,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v331,v4,v5] (.node [v0,v1,v2,v3,v331,v173,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v173,v4,v4] (.node [v0,v1,v2,v3,v173,v173,v4] (.node [v0,v1,v2,v3,v331,v132,v5] .nil .nil) (.node [v0,v1,v2,v3,v173,v4] .nil .nil)) (.node [v0,v1,v2,v3,v173,v4,v535] (.node [v0,v1,v2,v3,v173,v4,v963] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrrl : everyKey (rowOK 5 tree_5) tree_6rrlrrl = true := by decide +kernel
def tree_6rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v173,v341] (.node [v0,v1,v2,v3,v173,v4,v681] (.node [v0,v1,v2,v3,v173,v4,v129] (.node [v0,v1,v2,v3,v173,v4,v871] (.node [v0,v1,v2,v3,v173,v4,v536] .nil .nil) (.node [v0,v1,v2,v3,v173,v4,v341] .nil .nil)) (.node [v0,v1,v2,v3,v173,v4,v5] (.node [v0,v1,v2,v3,v173,v4,v132] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v173,v4,v697] (.node [v0,v1,v2,v3,v173,v4,v766] (.node [v0,v1,v2,v3,v173,v4,v690] .nil .nil) (.node [v0,v1,v2,v3,v173,v4,v33] .nil .nil)) (.node [v0,v1,v2,v3,v173,v4,v183] (.node [v0,v1,v2,v3,v173,v4,v231] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v163,v5] (.node [v0,v1,v2,v3,v173,v5,v697] (.node [v0,v1,v2,v3,v173,v132] (.node [v0,v1,v2,v3,v173,v341,v5] .nil .nil) (.node [v0,v1,v2,v3,v173,v132,v5] .nil .nil)) (.node [v0,v1,v2,v3,v163,v4,v5] (.node [v0,v1,v2,v3,v173,v697] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v23,v4,v5] (.node [v0,v1,v2,v3,v23,v4] (.node [v0,v1,v2,v3,v23] .nil .nil) .nil) (.node [v0,v1,v2,v3,v590,v4,v5] (.node [v0,v1,v2,v3,v23,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrrr : everyKey (rowOK 5 tree_5) tree_6rrlrrr = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v173,v4,v1045] tree_6rrlrrl tree_6rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by
  change (_ && everyKey _ tree_6rrlrrl && everyKey _ tree_6rrlrrr) = true
  rw [ok_tree_6rrlrrl, ok_tree_6rrlrrr]
  decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v426,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v1230,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v185,v4,v5] (.node [v0,v1,v2,v3,v589,v4,v5] (.node [v0,v1,v2,v3,v238,v4,v5] (.node [v0,v1,v2,v3,v275,v5,v681] (.node [v0,v1,v2,v3,v275,v5] .nil .nil) (.node [v0,v1,v2,v3,v591,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v238,v5,v690] (.node [v0,v1,v2,v3,v238,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v228,v4,v5] (.node [v0,v1,v2,v3,v319,v4,v5] (.node [v0,v1,v2,v3,v319,v4] .nil .nil) (.node [v0,v1,v2,v3,v319,v4,v33] .nil .nil)) (.node [v0,v1,v2,v3,v228,v5,v231] (.node [v0,v1,v2,v3,v228,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v167,v5] (.node [v0,v1,v2,v3,v4,v592,v5] (.node [v0,v1,v2,v3,v185,v5,v183] (.node [v0,v1,v2,v3,v185,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v199,v5] (.node [v0,v1,v2,v3,v4,v721,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1843,v5] (.node [v0,v1,v2,v3,v4,v176,v5] (.node [v0,v1,v2,v3,v4,v176] .nil .nil) (.node [v0,v1,v2,v3,v4,v746,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1289,v5] (.node [v0,v1,v2,v3,v4,v1844,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlll : everyKey (rowOK 5 tree_5) tree_6rrrlll = true := by decide +kernel
def tree_6rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v446,v5] (.node [v0,v1,v2,v3,v4,v932,v5] (.node [v0,v1,v2,v3,v4,v1288,v5] (.node [v0,v1,v2,v3,v4,v204] (.node [v0,v1,v2,v3,v4,v1845,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v204,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1846,v5] (.node [v0,v1,v2,v3,v4,v218,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1291,v5] (.node [v0,v1,v2,v3,v4,v240] (.node [v0,v1,v2,v3,v4,v1287,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v240,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1290,v5] (.node [v0,v1,v2,v3,v4,v254,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v965,v5] (.node [v0,v1,v2,v3,v4,v963,v5] (.node [v0,v1,v2,v3,v4,v449,v535] (.node [v0,v1,v2,v3,v4,v449] .nil .nil) (.node [v0,v1,v2,v3,v4,v449,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v966,v5] (.node [v0,v1,v2,v3,v4,v1284,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v452,v5] (.node [v0,v1,v2,v3,v4,v535,v33] (.node [v0,v1,v2,v3,v4,v535,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v452] .nil .nil)) (.node [v0,v1,v2,v3,v4,v448,v5] (.node [v0,v1,v2,v3,v4,v1293,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrllr : everyKey (rowOK 5 tree_5) tree_6rrrllr = true := by decide +kernel
def tree_6rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v872,v5] tree_6rrrlll tree_6rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by
  change (_ && everyKey _ tree_6rrrlll && everyKey _ tree_6rrrllr) = true
  rw [ok_tree_6rrrlll, ok_tree_6rrrllr]
  decide +kernel
def tree_6rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v202,v341] (.node [v0,v1,v2,v3,v4,v1045,v5] (.node [v0,v1,v2,v3,v4,v243] (.node [v0,v1,v2,v3,v4,v1046,v5] (.node [v0,v1,v2,v3,v4,v1294,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v253,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v243,v5] (.node [v0,v1,v2,v3,v4,v243,v536] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v536,v33] (.node [v0,v1,v2,v3,v4,v1048,v5] (.node [v0,v1,v2,v3,v4,v1295,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v536,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v202] (.node [v0,v1,v2,v3,v4,v220,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1847,v5] (.node [v0,v1,v2,v3,v4,v47,v5] (.node [v0,v1,v2,v3,v4,v871,v5] (.node [v0,v1,v2,v3,v4,v202,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v428,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v341,v33] (.node [v0,v1,v2,v3,v4,v341,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v129] (.node [v0,v1,v2,v3,v4,v175,v132] (.node [v0,v1,v2,v3,v4,v175] .nil .nil) (.node [v0,v1,v2,v3,v4,v175,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v166,v5] (.node [v0,v1,v2,v3,v4,v129,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlrl : everyKey (rowOK 5 tree_5) tree_6rrrlrl = true := by decide +kernel
def tree_6rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1848] (.node [v0,v1,v2,v3,v4,v184,v183] (.node [v0,v1,v2,v3,v4,v458,v231] (.node [v0,v1,v2,v3,v4,v458] (.node [v0,v1,v2,v3,v4,v132,v33] .nil .nil) (.node [v0,v1,v2,v3,v4,v458,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v184,v5] (.node [v0,v1,v2,v3,v4,v184] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v242] (.node [v0,v1,v2,v3,v4,v5,v5] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v451] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v178] (.node [v0,v1,v2,v3,v4,v5,v206] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v205] (.node [v0,v1,v2,v3,v4,v5,v257] (.node [v0,v1,v2,v3,v4,v5,v1849] (.node [v0,v1,v2,v3,v4,v5,v745] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1850] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v215] (.node [v0,v1,v2,v3,v4,v5,v461] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1851] (.node [v0,v1,v2,v3,v4,v5,v1852] (.node [v0,v1,v2,v3,v4,v5,v459] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v249] (.node [v0,v1,v2,v3,v4,v5,v1853] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlrr : everyKey (rowOK 5 tree_5) tree_6rrrlrr = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v132,v5] tree_6rrrlrl tree_6rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by
  change (_ && everyKey _ tree_6rrrlrl && everyKey _ tree_6rrrlrr) = true
  rw [ok_tree_6rrrlrl, ok_tree_6rrrlrr]
  decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1292,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v690] (.node [v0,v1,v2,v3,v4,v5,v447] (.node [v0,v1,v2,v3,v4,v5,v974] (.node [v0,v1,v2,v3,v4,v5,v1297] (.node [v0,v1,v2,v3,v4,v5,v444] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v918] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1854] (.node [v0,v1,v2,v3,v4,v5,v681] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v286] (.node [v0,v1,v2,v3,v4,v5,v1855] (.node [v0,v1,v2,v3,v4,v5,v1856] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1122] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1056] (.node [v0,v1,v2,v3,v4,v5,v1296] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v33] (.node [v0,v1,v2,v3,v4,v5,v766] (.node [v0,v1,v2,v3,v4,v5,v1857] (.node [v0,v1,v2,v3,v4,v5,v219] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1121] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v177] (.node [v0,v1,v2,v3,v4,v5,v1858] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1859] (.node [v0,v1,v2,v3,v4,v5,v697] (.node [v0,v1,v2,v3,v4,v5,v1147] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1860] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1298] (.node [v0,v1,v2,v3,v4,v5,v1299] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrll : everyKey (rowOK 5 tree_5) tree_6rrrrll = true := by decide +kernel
def tree_6rrrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1861] (.node [v0,v1,v2,v3,v4,v5,v1862] (.node [v0,v1,v2,v3,v4,v5,v1863] (.node [v0,v1,v2,v3,v4,v5,v183] (.node [v0,v1,v2,v3,v4,v5,v231] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1010] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v971] (.node [v0,v1,v2,v3,v4,v5,v976] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1112] (.node [v0,v1,v2,v3,v4,v5,v1061] (.node [v0,v1,v2,v3,v4,v5,v1864] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1052] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1865] (.node [v0,v1,v2,v3,v4,v5,v1866] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v461] (.node [v0,v1,v2,v3,v4,v206] (.node [v0,v1,v2,v3,v4,v451] (.node [v0,v1,v2,v3,v4,v5,v1867] .nil .nil) (.node [v0,v1,v2,v3,v4,v242] .nil .nil)) (.node [v0,v1,v2,v3,v4,v257] (.node [v0,v1,v2,v3,v4,v178] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v249] (.node [v0,v1,v2,v3,v4,v205] (.node [v0,v1,v2,v3,v4,v215] .nil .nil) (.node [v0,v1,v2,v3,v4,v459] .nil .nil)) (.node [v0,v1,v2,v3,v4,v681,v690] (.node [v0,v1,v2,v3,v4,v444] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrlr : everyKey (rowOK 5 tree_5) tree_6rrrrlr = true := by decide +kernel
def tree_6rrrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v855] tree_6rrrrll tree_6rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by
  change (_ && everyKey _ tree_6rrrrll && everyKey _ tree_6rrrrlr) = true
  rw [ok_tree_6rrrrll, ok_tree_6rrrrlr]
  decide +kernel
def tree_6rrrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v33,v976] (.node [v0,v1,v2,v3,v4,v33] (.node [v0,v1,v2,v3,v4,v219] (.node [v0,v1,v2,v3,v4,v286] (.node [v0,v1,v2,v3,v4,v447] .nil .nil) (.node [v0,v1,v2,v3,v4,v690,v33] .nil .nil)) (.node [v0,v1,v2,v3,v4,v177] (.node [v0,v1,v2,v3,v4,v766,v33] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v33,v1298] (.node [v0,v1,v2,v3,v4,v33,v1147] (.node [v0,v1,v2,v3,v4,v33,v33] .nil .nil) (.node [v0,v1,v2,v3,v4,v33,v697] .nil .nil)) (.node [v0,v1,v2,v3,v4,v33,v183] (.node [v0,v1,v2,v3,v4,v33,v231] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v535,v132,v5] (.node [v0,v1,v2,v3,v218,v5] (.node [v0,v1,v2,v3,v199,v5] (.node [v0,v1,v2,v3,v4,v33,v1061] .nil .nil) (.node [v0,v1,v2,v3,v167,v5] .nil .nil)) (.node [v0,v1,v2,v3,v446,v5] (.node [v0,v1,v2,v3,v254,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v220,v5] (.node [v0,v1,v2,v3,v253,v5] (.node [v0,v1,v2,v3,v448,v5] .nil .nil) (.node [v0,v1,v2,v3,v536,v132,v5] .nil .nil)) (.node [v0,v1,v2,v3,v175,v132] (.node [v0,v1,v2,v3,v341,v132,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrrl = true := by decide +kernel
def tree_6rrrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v132,v5,v1112] (.node [v0,v1,v2,v3,v132,v5,v33] (.node [v0,v1,v2,v3,v132,v5,v681] (.node [v0,v1,v2,v3,v132,v132,v5] (.node [v0,v1,v2,v3,v166,v5] .nil .nil) (.node [v0,v1,v2,v3,v132,v5] .nil .nil)) (.node [v0,v1,v2,v3,v132,v5,v766] (.node [v0,v1,v2,v3,v132,v5,v690] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v132,v5,v183] (.node [v0,v1,v2,v3,v132,v5,v1298] (.node [v0,v1,v2,v3,v132,v5,v697] .nil .nil) (.node [v0,v1,v2,v3,v132,v5,v231] .nil .nil)) (.node [v0,v1,v2,v3,v132,v5,v1052] (.node [v0,v1,v2,v3,v132,v5,v971] .nil .nil) .nil))) (.node [v0,v2,v3,v310,v4,v5,v183] (.node [v0,v1,v3,v331,v4,v5,v231] (.node [v0,v1,v45,v3,v4,v5] (.node [v0,v1,v2,v3,v132,v33] .nil .nil) (.node [v0,v1,v3,v38,v4,v5] .nil .nil)) (.node [v0,v2,v3,v51,v4,v5] (.node [v0,v52,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v498,v1,v2,v3,v4,v5,v681] (.node [v528,v1,v2,v3,v4,v535,v5] (.node [v133,v1,v2,v3,v259,v4,v5] .nil .nil) .nil) (.node [v235,v1,v2,v3,v4,v5,v183] (.node [v194,v1,v2,v3,v4,v5,v231] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrrr = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v175,v132,v5] tree_6rrrrrl tree_6rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by
  change (_ && everyKey _ tree_6rrrrrl && everyKey _ tree_6rrrrrr) = true
  rw [ok_tree_6rrrrrl, ok_tree_6rrrrrr]
  decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v681,v33] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1868] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v275,v4,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v150,v2,v3,v4,v33] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v138,v0,v1,v2,v3,v4,v33] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v153,v0,v1,v2,v3,v4] (.node [v76,v0,v1,v2,v3,v4,v5] (.node [v577,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v1,v2,v3,v4] (.node [v512,v0,v1,v2,v3,v4,v5] (.node [v484,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v58,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v68,v0,v1,v2,v3,v4,v5] (.node [v68,v0,v1,v2,v3,v4] .nil .nil) (.node [v84,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v137,v0,v1,v2,v3,v4,v5] (.node [v471,v0,v1,v2,v3,v4,v5] (.node [v100,v0,v1,v2,v3,v4,v5] (.node [v92,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v130,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v101,v0,v1,v2,v3,v4,v5] (.node [v134,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v101,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v221,v0,v1,v2,v3,v4,v5] (.node [v91,v0,v1,v2,v3,v4,v5] (.node [v170,v0,v1,v2,v3,v4,v5] (.node [v20,v0,v1,v2,v3,v4,v5] (.node [v153,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v135,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v193,v0,v1,v2,v3,v4,v5] (.node [v531,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v172,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v234,v0,v1,v2,v3,v4,v5] (.node [v530,v0,v1,v2,v3,v4,v5] (.node [v138,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v514,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v264,v0,v1,v2,v3,v4,v5] (.node [v258,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v680,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v310,v4,v5] (.node [v0,v1,v330,v2,v3,v4,v5] (.node [v0,v8,v1,v2,v3,v4,v5] (.node [v0,v194,v1,v2,v3,v4,v5] (.node [v0,v498,v1,v2,v3,v4,v5] (.node [v0,v528,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v235,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v31,v1,v2,v3,v4,v5] (.node [v0,v309,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v323,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v288,v3,v4,v5] (.node [v0,v1,v150,v2,v3,v4] (.node [v0,v1,v42,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v150,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v768,v3,v4,v5] (.node [v0,v1,v2,v358,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v259,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v690] (.node [v0,v1,v2,v3,v4,v536,v5] (.node [v0,v1,v2,v3,v173,v4,v5] (.node [v0,v1,v2,v3,v173,v4] (.node [v0,v1,v2,v3,v331,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v535,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v132,v5] (.node [v0,v1,v2,v3,v4,v341,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v681] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v231] (.node [v0,v1,v2,v3,v4,v5,v33] (.node [v0,v1,v2,v3,v4,v5,v766] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v697] .nil .nil)) (.node [v0,v1,v2,v3,v4,v33] (.node [v0,v1,v2,v3,v4,v5,v183] .nil .nil) (.node [v0,v1,v2,v3,v132,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v133,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [10, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3941132928 * 2 ^ 32 + 3934841472) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123098

open PEqualNP.Outside.L_meta_123098 in
theorem PEqualNP.Outside.L_meta_123098 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132928 * 2 ^ 32 + 3934841472) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132928 * 2 ^ 32 + 3934841472) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3941132928 * 2 ^ 32 + 3934841472) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

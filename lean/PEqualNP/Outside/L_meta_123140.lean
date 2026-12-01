import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123140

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

def v0 : W := 0x3cff3ff0ffc9f023b8d6c35b26c
def v1 : W := 0xd30fc63f18fffe483618a86295a
def v2 : W := 0xe3f0f83fe0fe3d8741e05781685
def v3 : W := 0xfc00ffc3ff0fc3d003ad0eb43b0
def v4 : W := 0xffff0003fff003feec000defc00
def v5 : W := 0xfffffffc000003fddf7bf000000
def v6 : W := 0x3c003fc0ff09c00000840210220
def v7 : W := 0xdf0fc7cfe0fe3da6d9b29781685
def v8 : W := 0x30ff3e00f801c3cf77f8ffe3fdf
def v9 : W := 0x3cff3ff0000000219852c000000
def v10 : W := 0x2cf039c318fffdb5e963586295a
def v11 : W := 0x3cff0000ffc00022a800014b000
def v12 : W := 0x1c0ff83c1f0e3e79ade05a6ea85
def v13 : W := 0x1c0f07c3e0fe3e7a9e9ba781685
def v14 : W := 0x2cf0c63ce70ffdb6da18a58d55a
def v15 : W := 0xc300fffcffc003df777bf14b000
def v16 : W := 0xc3003ff3fff003df7452cdefc00
def v17 : W := 0x3cff00000009f0208884021026c
def v18 : W := 0xc300fffffff003df777bfdefc00
def v19 : W := 0xef0ff9ffe7f63e48369caa72b7a
def v20 : W := 0xeff0f9cf18fffe69ae4a686295a
def v21 : W := 0xeff0c63fe73ffe6a9e18a92995a
def v22 : W := 0xdf0ff83f1f3e3da5e9e056ca685
def v23 : W := 0xdff0c7ff1ff7fd87416455914a5
def v24 : W := 0xc3ffc03cff09c3fddffff210220
def v25 : W := 0xc3ff3fc300f9c3feec840fffe20
def v26 : W := 0x3cff3fc0ff09c02088840210220
def v27 : W := 0xfc00ffc3ff0003d003290ca4000
def v28 : W := 0xffc9f0022084035b26c
def v29 : W := 0x3cff3fc0ffc00022a800014b000
def v30 : W := 0x2f0f39fce7f03d9835b5a6d6aea
def v31 : W := 0xffc9c0022084035b220
def v32 : W := 0x3cff3fc0ffc9c022a884035b220
def v33 : W := 0xfc000003ff0003d000000ca4000
def v34 : W := 0xffc000022000014b000
def v35 : W := 0xc300fffc000003dd577bf000000
def v36 : W := 0xff09c00000840210220
def v37 : W := 0xc3ffc03c000003fddf7bf000000
def v38 : W := 0xffc0022084035bfb0
def v39 : W := 0x3ffffc000ffc02eefad035bfb0
def v40 : W := 0x1ff007fc1ff1fe57424d5935535
def v41 : W := 0x3cff0003fff00022a8000defc00
def v42 : W := 0xc3f0c03f00f63d8741605581485
def v43 : W := 0xfff0fffffffffd8741e457916a5
def v44 : W := 0x3c003fc3ff0fc00000840eb43b0
def v45 : W := 0xfcff0003ffc003f2a8000def000
def v46 : W := 0xfc003fc3ff09c3d000840eb4220
def v47 : W := 0x3ffcff00220840fff3fc
def v48 : W := 0xeff0f9cfe7360e6b8ece6b39b36
def v49 : W := 0xc3003ff30039f3dd54d6ceb4e6c
def v50 : W := 0xc0ffc03300c633f3bb7bcdef1dc
def v51 : W := 0xdf0fc7cf1f37cda4f93694da4e9
def v52 : W := 0x3ff0fc00000840eb43b0
def v53 : W := 0x3c003fc0ffc9f0022084035b26c
def v54 : W := 0x3e0fe3c0200800781685
def v55 : W := 0x1c0f07c0000002789e1ba000000
def v56 : W := 0x318fffc002000086295a
def v57 : W := 0x2cf039c0000001b5c9635000000
def v58 : W := 0x3ffcfc00220840fff3b0
def v59 : W := 0x3fff9c00220840fffe20
def v60 : W := 0x3fff0000220000defc00
def v61 : W := 0x3cff0000ffc9f022a884035b26c
def v62 : W := 0x3fff9f00220840fffe6c
def v63 : W := 0x3ff00009f00110d6c21026c
def v64 : W := 0x3ff00009c00110d6c210220
def v65 : W := 0x3fffffc0220840b7bb7e
def v66 : W := 0x3fffffc02208407db6ed
def v67 : W := 0x3ffffc00220840ffffb0
def v68 : W := 0x3fc00009c00000840210220
def v69 : W := 0xc3ff000300f003feec000defc00
def v70 : W := 0x3c000fc00110d6f2103b0
def v71 : W := 0x3ff003fff0fc02ddcd6feb43b0
def v72 : W := 0x3ff0000000011052c000000
def v73 : W := 0xc3000003fff003de64000defc00
def v74 : W := 0x3cff3ff0ff09c02198d6c210220
def v75 : W := 0xfc00ffc0000003d003290000000
def v76 : W := 0xc300c00cffc9f3de67ad335b26c
def v77 : W := 0x3c00ffc0ff0fc00003ad02103b0
def v78 : W := 0x3cfffffc000000219b7bf000000
def v79 : W := 0xfcfffff0000003f19b7bc000000
def v80 : W := 0x3cff3ff0ff0000219852c000000
def v81 : W := 0xfc00ffc0ff09c3d003ad0210220
def v82 : W := 0x3ff3fff000033052cdefc00
def v83 : W := 0x3ff0ffc000033052c14b000
def v84 : W := 0x3ff0ffc9f00330d6c35b26c
def v85 : W := 0x3cff3ff0ffc00023b852c14b000
def v86 : W := 0xf83c000e3c0101e05200285
def v87 : W := 0x1c0f00001f000278ac00086e800
def v88 : W := 0xc63c000ffc001218a00015a
def v89 : W := 0x2cf00000e70001b6c800058d400
def v90 : W := 0xffc0000fc00003ad02103b0
def v91 : W := 0x3c003ff0ff09f00110d6c21026c
def v92 : W := 0xfffffff00003337bfdefc00
def v93 : W := 0xfffc000fc00113fff2103b0
def v94 : W := 0xfffc00000001137bf000000
def v95 : W := 0xfff0000ff00113ffc2103fc
def v96 : W := 0x3cff3ff00009f02198d6c21026c
def v97 : W := 0xfffc0009f00113fff21026c
def v98 : W := 0xfffc0009c00113fff210220
def v99 : W := 0xfffc000ffc0112dee21037e
def v100 : W := 0xfffc000ffc0111f6d2102ed
def v101 : W := 0xfffcffc00003337bf14b000
def v102 : W := 0xff003000c03023b852c14b04c
def v103 : W := 0xff0000ffc00022a800014b000
def v104 : W := 0xfffffffffc03337bfdefd5a
def v105 : W := 0xff0003fff00022a8000defc00
def v106 : W := 0xff0030ff09c02198d6c210220
def v107 : W := 0xff0033ff0fc02198d6ceb43b0
def v108 : W := 0xff0030ffc9f023b8d6c35b26c
def v109 : W := 0xff3fc000c9c022a884035b220
def v110 : W := 0xc300c00f000603dc47293ca4190
def v111 : W := 0x3ff003c00c0302ffc52f14b04c
def v112 : W := 0x3ff0003ff00002ccc000ca4000
def v113 : W := 0xffffc000cfc022abad035b3b0
def v114 : W := 0xff3ff000c9f023b8d6c35b26c
def v115 : W := 0xff3ff0000000219852c000000
def v116 : W := 0xfffffc000000219b7bf000000
def v117 : W := 0x3ff0003fff0002eec000defc00
def v118 : W := 0x3ff003000f0302ffc52c14bc4c
def v119 : W := 0x3ff003cff09c02ddcd6f210220
def v120 : W := 0x3ff003c00f03c2bbc52e14b84e
def v121 : W := 0x3ff003c00f03c27f852d14b44d
def v122 : W := 0xffff0003ff0003fccc000ca4000
def v123 : W := 0xffffffc3fff003feef290defc00
def v124 : W := 0x3fffffc0000002ddf7bf000000
def v125 : W := 0x3ffffc00000002ccf290000000
def v126 : W := 0x3ff3fc000f9c02eec84035be20
def v127 : W := 0xffffffffff0003fddf7bfca4000
def v128 : W := 0xffffffc0000003fccf290000000
def v129 : W := 0xc300c003003603dc47290ca4d90
def v130 : W := 0x100f06001801c2483618a86295a
def v131 : W := 0x20f03800e000018741e05781685
def v132 : W := 0x100006001809c00000000000000
def v133 : W := 0xff0ffffffffffe48369caa72b7a
def v134 : W := 0x100f000018c0000020000042000
def v135 : W := 0xffffc63ffffffe6abe18a96b95a
def v136 : W := 0x100f06300000000010108000000
def v137 : W := 0xffffffff18fffe69be5ae86295a
def v138 : W := 0x100f063018c9f00030108042048
def v139 : W := 0xe3f0f83fe0fe3c0300c04301204
def v140 : W := 0xfff0000fc00113ffc2103b0
def v141 : W := 0x1c0f07c01801c278be1ba86295a
def v142 : W := 0x1c0f06001f01c278be18a86e95a
def v143 : W := 0x1c0f00001f000020a800004a000
def v144 : W := 0xc300f83f003e3d8541e05680685
def v145 : W := 0x1c0007c01f01c00000040010020
def v146 : W := 0x1c0f06001f01c268be18a86a95a
def v147 : W := 0x1c0f07c00000002098128000000
def v148 : W := 0xc300c00fe0fe3d8641a01781685
def v149 : W := 0x1c0f07c01801c268be1aa86295a
def v150 : W := 0x1c0f07c01f01c268be1ea87a97a
def v151 : W := 0x20f03830e0c8300300c04301204
def v152 : W := 0xd30fc63f18fffc0030108042048
def v153 : W := 0xfc00ffc3ff0fc18001a406902a0
def v154 : W := 0x20003800e008000000800200200
def v155 : W := 0x20f038300000000100404000000
def v156 : W := 0xffffffffe0fe3da7d9f2d781685
def v157 : W := 0x20f00000e0c0000200000101000
def v158 : W := 0xfffff83ffffe3da7e9e057cb685
def v159 : W := 0x2cf00000e700002288000109000
def v160 : W := 0xc300c63f003ffe481618a82095a
def v161 : W := 0x2c0039c0e700000000840210220
def v162 : W := 0xc30fc03f00f63e483618a86295a
def v163 : W := 0x2cf039c0e70001a7c9e657996a5
def v164 : W := 0x2cf039c00000002188424000000
def v165 : W := 0xc300c00f18fffe482608286295a
def v166 : W := 0xc3f0c03f00fe3c0740405101405
def v167 : W := 0xffff39c0000003fdcd635000000
def v168 : W := 0xe3f0f83f00fe3d8541605000000
def v169 : W := 0xffff0000e70003fecc00058d400
def v170 : W := 0xffff0003fffffffeec000defd5a
def v171 : W := 0xe3f0c03fe0fe3d8640000581400
def v172 : W := 0x2fff0000e7f001beec0005cfc00
def v173 : W := 0x2cff0000e7c00022a800014b000
def v174 : W := 0xfffffffc000ffffddf7bf00015a
def v175 : W := 0x2cff39f0000000219852c000000
def v176 : W := 0x2fff39fc000001bddd73f000000
def v177 : W := 0xffffc603ffffc3feee080defd10
def v178 : W := 0xffffffff180fc3fddf7bf820110
def v179 : W := 0xeff0f9ffe7fe3d9741e557956a5
def v180 : W := 0x3c003fc0ff01c3d003ad0eb43b0
def v181 : W := 0x3cff0000ff0003feec000defc00
def v182 : W := 0xffffffff00fe3ffddf7bf000000
def v183 : W := 0x3cff3fc0ff01c023b8d6c35b26c
def v184 : W := 0x3cff3fc0000003fddf7bf000000
def v185 : W := 0xff00ffffffffffd003ad0eb43b0
def v186 : W := 0xffffc03ffffe3ffeec000defc00
def v187 : W := 0xfffffffffffffc23b8d6c35b26c
def v188 : W := 0x3c003fc0ff01c00000840210220
def v189 : W := 0x3c003fc00000000000000000000
def v190 : W := 0x3c000030ff0030011052c00004c
def v191 : W := 0x3c000000ff00000000000000000
def v192 : W := 0xffff3fc3fff9c3feec840fffe20
def v193 : W := 0xfffffffcff09c3fddffff210220
def v194 : W := 0x3cff0000ff000022a800014b000
def v195 : W := 0x3c003fc000c030022000014b04c
def v196 : W := 0x3cff3fc0000000219852c000000
def v197 : W := 0x3cff0000e70001b6c800058d400
def v198 : W := 0x3cff00000000002088000000000
def v199 : W := 0xfffffffffff003ffff7bfdefc00
def v200 : W := 0xfffffffcffc003ffff7bf14b000
def v201 : W := 0xffff3ff3fff003fffc52cdefc00
def v202 : W := 0x3cff0000e700002288000109000
def v203 : W := 0x3cff0000ff00002088000000000
def v204 : W := 0x3fff3ffc0000002ddc52f000000
def v205 : W := 0x3cff3fc00000002088000000000
def v206 : W := 0x3cff39c0000001b5c9635000000
def v207 : W := 0x3cff3ff0000002799e5be000000
def v208 : W := 0x3cff3ff0000001b5d973d000000
def v209 : W := 0xc30fc63f00fffe483618a86295a
def v210 : W := 0xc30fc03f18fffe483618a86295a
def v211 : W := 0xc300c03f00fe3c0000000000000
def v212 : W := 0xf3fffe3ff8ffffcf77f8ffe3fdf
def v213 : W := 0xc3f0c03fe0fe3d8741e05781685
def v214 : W := 0xc3f0c03f00fe3d8741605581485
def v215 : W := 0xc3f0f83f00fe3d8741e05781685
def v216 : W := 0xfffffffc000002699e5ae000000
def v217 : W := 0xe3f0c03fe0f63d8741605581485
def v218 : W := 0xd30fc63c000002481618a000000
def v219 : W := 0xffffffff18fffffdff7bf86295a
def v220 : W := 0xe3f0c03fe0fe3c0200000101000
def v221 : W := 0xe3f0f83f00f63d8741605581485
def v222 : W := 0xe3f0f83c0000018541605000000
def v223 : W := 0xffffffffe0fe3fffdffbf781685
def v224 : W := 0xe3f0f83fe0f63d8741e05781685
def v225 : W := 0xffff3fc0000003fccc000000000
def v226 : W := 0xfcffffc0000003f08b290000000
def v227 : W := 0xeffff9fc000003fddf7bf000000
def v228 : W := 0xffff3ff0000003fddc52c000000
def v229 : W := 0xfffffffc000001a5d972d000000
def v230 : W := 0xffffffff000603fddf7bfca4190
def v231 : W := 0xfffffffc1809c3fddf7bf000000
def v232 : W := 0xfffffffcff0003fddf7bf000000
def v233 : W := 0xffffffff00360ffddf7bf820912
def v234 : W := 0xffffffff00360ffddf7bf480481
def v235 : W := 0xffffffff003003fddf7bfca4c00
def v236 : W := 0xffffffff003ffffddf7bf82095a
def v237 : W := 0xeff0f9ffe7fe3d8741e457916a5
def v238 : W := 0xe3f0f83ffffffd8741e457916a5
def v239 : W := 0xe3f0ffffe0fffd8741e457916a5
def v240 : W := 0xf3f0fe3ff8fffd8741e05781685
def v241 : W := 0xfff0f83ffffe3d8741e05781685
def v242 : W := 0xc3fffffc000003fddf7bf000000
def v243 : W := 0x30ff3e30f8c9f00330d0c34324c
def v244 : W := 0xfc00ffc3ff0fc240028c0a30330
def v245 : W := 0x3cff0000ffc0027aac00096f800
def v246 : W := 0x3cff0000ffc00022a800096f800
def v247 : W := 0xff0fffff18fffe483618a86295a
def v248 : W := 0xff0fc63ffffffe483618a86295a
def v249 : W := 0x3cff0000ffc00022a80005cf400
def v250 : W := 0x3cff0000ffc001b6e80005cf400
def v251 : W := 0x3cff0000ffc001b2a80005cf000
def v252 : W := 0x3cff0000ffc00032a800014f000
def v253 : W := 0x3cff0000ffc00272a800096f000
def v254 : W := 0x3cff0003fff00022a80005cb400
def v255 : W := 0x3cff0000fff00022a800014bc00
def v256 : W := 0x3cff0000ffc9f022a800014b048
def v257 : W := 0x3cff0000ffc03022a800014b04c
def v258 : W := 0x3cff0003ffc00022a8000def000
def v259 : W := 0x3cff0003fff00022a800096b800
def v260 : W := 0x3cff0600ffc9c022a800014b000
def v261 : W := 0x3cff0030ffc83022a800014b000
def v262 : W := 0x3cff0003fffffc22a800096b95a
def v263 : W := 0x3cff39c00000002188424000000
def v264 : W := 0x3fff0000fff0002eec00014bc00
def v265 : W := 0xc3ff0003fff003feec000defc00
def v266 : W := 0xd30f000318f0024824000862800
def v267 : W := 0xffffc63ffffffffefe18adefd5a
def v268 : W := 0xfcff0003ff0003f088000ca4000
def v269 : W := 0xe3f0f83f00fe3c0100404000000
def v270 : W := 0xe3f00003e0f0018640000581400
def v271 : W := 0xfffff83ffffe3fffede05fefe85
def v272 : W := 0xefff0003e7f003feec000defc00
def v273 : W := 0xffff0000ff0003fccc000000000
def v274 : W := 0xffff0000ffc003feec00014b000
def v275 : W := 0xffff0003fff0026aac00096b800
def v276 : W := 0xffff0003fff001a6e80005cb400
def v277 : W := 0xffffc00ffff60ffeed201defc81
def v278 : W := 0xffffc003fff603feef290defd90
def v279 : W := 0xffff3fc3fff003feec000defc00
def v280 : W := 0xffff0603fff9c3feec000defc00
def v281 : W := 0xffffc00ffff003feef293defc00
def v282 : W := 0xffffc00ffffffffeee082defd5a
def v283 : W := 0xffffc00ffff60ffeee082defd12
def v284 : W := 0xfff0ffffe0fe3d8741e05781685
def v285 : W := 0x3cff3ff01809c0219852c000000
def v286 : W := 0x3cff3ff0000001b19973c000000
def v287 : W := 0x3cff3ff0000000219a5be000000
def v288 : W := 0x3cff3ff0000000219973d000000
def v289 : W := 0x3cff3ff0000000319853c000000
def v290 : W := 0x3cff3ff00009f0219852c000048
def v291 : W := 0x3cff3ff0000030219852c00004c
def v292 : W := 0x3cff3ff0000002719a5bc000000
def v293 : W := 0x3cff3ff000c830219852c000000
def v294 : W := 0x3cfffffc000000219972d000000
def v295 : W := 0x3cff3ffc000000219852f000000
def v296 : W := 0xffff0000000003fccc000000000
def v297 : W := 0x3cfffff0000000219b7bc000000
def v298 : W := 0x3cfffffc000000219a5ae000000
def v299 : W := 0xc300c003ffffc3de67ad0ffffb0
def v300 : W := 0xc3000003fff9f3de64840fffe6c
def v301 : W := 0xc3000003fff9c3de64840fffe20
def v302 : W := 0x3cfffffc000ffc219a5ae00015a
def v303 : W := 0xc300fffc0009f3dd57fff21026c
def v304 : W := 0xc300fffc0009c3dd57fff210220
def v305 : W := 0xc300ffff000fc3dd57fffeb43b0
def v306 : W := 0xfcff0003ffc001a2a80005cb000
def v307 : W := 0xfcff0000ffc003f2a800014b000
def v308 : W := 0xfcff0003ffc00262a800096b000
def v309 : W := 0xfcfffff3000603f19b7bcca4190
def v310 : W := 0xfcffc003ffc603f2ab290def190
def v311 : W := 0xfcff3ff3ff0003f19852cca4000
def v312 : W := 0xfcff3ff0000003f19852c000000
def v313 : W := 0xfcffc603ffcfc262aa08096b110
def v314 : W := 0xfcfffff0000002619a5ac000000
def v315 : W := 0xfcfffff0000001a19972c000000
def v316 : W := 0xfcffffc0ffc003f2ab29014b000
def v317 : W := 0xffffffff00fe3c219852c000000
def v318 : W := 0xffff0003fff00022a800014b000
def v319 : W := 0xfcfffffc000003f19b7bf000000
def v320 : W := 0xfcfffff3180fc2619a5ac820110
def v321 : W := 0xfffffffc000000219852c000000
def v322 : W := 0xffffc03ffffe3c22a800014b000
def v323 : W := 0x3cff3ff000c03023b852c14b04c
def v324 : W := 0x3c003fc0ff09c19001a506942a0
def v325 : W := 0x3c003fc0ff09c19000840694220
def v326 : W := 0x3c003fc0ff09c00001a502102a0
def v327 : W := 0x3c003fc0ff09c000008406942a0
def v328 : W := 0x3c003fc0ff09c19001a50210220
def v329 : W := 0x3c003fc0ff09c250028d0210220
def v330 : W := 0x3c003fc0ff09c25000840a34220
def v331 : W := 0x3c003fc0ff09c250028d0a34330
def v332 : W := 0x3c003ff0ffc9f00000840210220
def v333 : W := 0x3c003fc3ff0fc000008406902a0
def v334 : W := 0x3c003fc3ff09c00000840eb4220
def v335 : W := 0x3cff0030ffc03023b852c14b04c
def v336 : W := 0x3c00ffc0ff09c00003ad0210220
def v337 : W := 0x3c00ffc0ff0fc00001a402102a0
def v338 : W := 0xfcff0003fff003f2a8000defc00
def v339 : W := 0x3cf03ff0ffc9f00300c44311224
def v340 : W := 0xfc003fc3ff09c18000840690220
def v341 : W := 0xfc003fc0ff09c3d000840210220
def v342 : W := 0xfc003fc3ff09c24000840a30220
def v343 : W := 0xff003fc3ff39c3dc44840eb4e20
def v344 : W := 0xfc00ffc3ff0fc00000840210220
def v345 : W := 0xff00fffffffffc0000840210220
def v346 : W := 0x3cff3fc0ffc9c022a800014b000
def v347 : W := 0xfc00c003ff0603d003290ca4190
def v348 : W := 0xfc00c603ff0fc3d002080ca4110
def v349 : W := 0xff000003ff3003dc44000ca4c00
def v350 : W := 0xfc00ffc0ff09c18001a40210220
def v351 : W := 0xfc00ffc0ff09c240028c0210220
def v352 : W := 0xff00ffccff09c3dc47ad3210220
def v353 : W := 0xfc00ffc3180fc3d003290820110
def v354 : W := 0x3cff3ff0ff09c0219852c000000
def v355 : W := 0xfc00ffc3000603d003290ca4190
def v356 : W := 0xc0ffc033ff0fc3f19bffceb43b0
def v357 : W := 0xff00ffcc000003dc47293000000
def v358 : W := 0x3cff3ff0ffc9f023b852c14b048
def v359 : W := 0xc0ffffc300cfc3f2abad0fff3b0
def v360 : W := 0xfc00ffc3ff0fc3d003290ca4110
def v361 : W := 0xe3f0c7cfe0f7cd86513695914e9
def v362 : W := 0xcf00c1ff07fe3c2088060018020
def v363 : W := 0xc3ffc03fff0fc3fddffffeb43b0
def v364 : W := 0xc3ffffc300ffc3feefad0ffffb0
def v365 : W := 0xe30ff80fe03e0da4f9b296ca6c9
def v366 : W := 0xfc00ffc000c033d22329014b04c
def v367 : W := 0xfc00c033ff0633d1137bcca41dc
def v368 : W := 0xfc000033ff0033d11052cca404c
def v369 : W := 0xe3f0f83f1f37cd85616454da4e9
def v370 : W := 0xfc00ffc300c633d223290def1dc
def v371 : W := 0xffffffc3ff0fc3fccfad0eb43b0
def v372 : W := 0xd30ff9cf18f60e4926ce6a72b36
def v373 : W := 0xffffc00c0009f3fccfad321026c
def v374 : W := 0xffff0000000fc3fccc8402103b0
def v375 : W := 0xffff00000009f3fccc84021026c
def v376 : W := 0xfc00fffffff003d3337bfdefc00
def v377 : W := 0xffff00030039f3fccc840eb4e6c
def v378 : W := 0xff00ffcc00c033de6729314b04c
def v379 : W := 0xff000033ff3033dd5452cca4c4c
def v380 : W := 0xffffffc3ff0003fccf290ca4000
def v381 : W := 0xd30fc63fe7360e4a169cab39b36
def v382 : W := 0x3cff3ff3000600219852cca4190
def v383 : W := 0xd3f0c60f183fce6b8e4a6929916
def v384 : W := 0x3cffc000ffc60022ab29014b190
def v385 : W := 0x3f003fc0ff39c00c44840210e20
def v386 : W := 0xff00ffcfff0fc3dc47ad3eb43b0
def v387 : W := 0xff00ffc3ff3fc3dc47ad0eb4fb0
def v388 : W := 0xff00ffcfff3fcfd443ad1eb47b1
def v389 : W := 0xff00ffcfff3fcfd807ad2eb4bb2
def v390 : W := 0x3f003fccff09c00c44843210220
def v391 : W := 0xc9f0022084035b26c
def v392 : W := 0x9f0000084021026c
def v393 : W := 0xffffc00c000003fccf293000000
def v394 : W := 0x0
def v395 : W := 0xffff0003003003fccc000ca4c00
def v396 : W := 0xc030022000014b04c
def v397 : W := 0xfc000008402103b0
def v398 : W := 0xe7c030022084035b26c
def v399 : W := 0xe0c8300200800301204
def v400 : W := 0xe3f0f83ffffffd8761e457db6ed
def v401 : W := 0x1f01c0002004005a068
def v402 : W := 0xe3f0f83f00360d8541605480481
def v403 : W := 0x18c9f00020000042048
def v404 : W := 0xd30fc63ffffffe4a369cab7bb7e
def v405 : W := 0xe700000200840319224
def v406 : W := 0xd30fc63f00360e481618a820912
def v407 : W := 0x3ff003c0000002ddc52f000000
def v408 : W := 0xff01c0022084035b26c
def v409 : W := 0xfc00ffc3ffcff3d223ad0fff3fc
def v410 : W := 0xffff0003fff9f3feec840fffe6c
def v411 : W := 0xffc000022084035b224
def v412 : W := 0xc300c00c000003dc47293000000
def v413 : W := 0xc3000003003003dc44000ca4c00
def v414 : W := 0x3ff000000f0002eec00014bc00
def v415 : W := 0x3ff0000fff0002eec00014bc00
def v416 : W := 0x30f003c00f03c083410a04284a
def v417 : W := 0x2c0039c0e700019001a506942a0
def v418 : W := 0xc000c003000603d003290ca4190
def v419 : W := 0x3f0003c00f03c0740405101405
def v420 : W := 0x1c0007c01f01c250020d0834130
def v421 : W := 0x1c0f07c01f01c020b816805a068
def v422 : W := 0xc300c00f00360d8441201480481
def v423 : W := 0xfffffffffffffe6bbedeeb7bb7e
def v424 : W := 0x2cf039c0e700002388c64319224
def v425 : W := 0xc300c00f00360e4806082820912
def v426 : W := 0xfffffffffffffda7f9f6d7db6ed
def v427 : W := 0xfcfffff3ffcff3f3bbffcfff3fc
def v428 : W := 0xffff3ff3fff9f3fffcd6cfffe6c
def v429 : W := 0x3cff3ff018c9f021b852c042048
def v430 : W := 0x3cff3ff0e700002398d6c319224
def v431 : W := 0x3cff3ff0e0c8302398d2c301204
def v432 : W := 0x3cff3ff01f01c021b856c05a068
def v433 : W := 0xd000c603180fc24002080820110
def v434 : W := 0xff0fffffffffffd837bdaef6bfa
def v435 : W := 0xe000f803e00e018001a00680280
def v436 : W := 0xfff0ffffffffffd743ed5fb57b5
def v437 : W := 0xffff0003fff033feec000defc4c
def v438 : W := 0xe3f0f83f00fe3d8541605480481
def v439 : W := 0xffffffc3ffffc3feefad0ffffb0
def v440 : W := 0xffff0003e73003fecc000dadc00
def v441 : W := 0xffff0003ff3003fccc000ca4c00
def v442 : W := 0xffffffc3fff603feef290defd90
def v443 : W := 0xffff0003fff9f3feec000defc48
def v444 : W := 0xe3f0f83fe7fe3d8741e457996a5
def v445 : W := 0xffc9f00220840b7fa6c
def v446 : W := 0x3cff3ff3fffffc23b8d6c7db6ed
def v447 : W := 0x3cff3ff3fff9f023b8d6cfffe6c
def v448 : W := 0x3cff3ff3ffcff023b8d6cfff3fc
def v449 : W := 0x3cff3ff3fffffc23b8d6cb7bb7e
def v450 : W := 0xffc9f002208407db6ed
def v451 : W := 0xc300c00f00360fdc47293820912
def v452 : W := 0xc300c00f00360fdc47293480481
def v453 : W := 0xc300c00f003003dc47293ca4c00
def v454 : W := 0xffc9f00220840b7bb7e
def v455 : W := 0xffc9f002208407df66c
def v456 : W := 0xffc9f002208407df2ec
def v457 : W := 0xffc9f00220840b7f37c
def v458 : W := 0xfff9fc022084035b66d
def v459 : W := 0xffcffc022084035b37e
def v460 : W := 0xffcffc022084035b2ed
def v461 : W := 0xffcff0022084035b3fc
def v462 : W := 0xfff9f0022084035be6c
def v463 : W := 0x30006000000000ca4190
def v464 : W := 0xfff9fc022084035ba6e
def v465 : W := 0xfc00ffc3ffffc3d223ad0ffffb0
def v466 : W := 0xff0030000000219852c000000
def v467 : W := 0x3ffcff00220840b7b37c
def v468 : W := 0x3ffc9f00220840fff26c
def v469 : W := 0x3ffcff002208407db2ec
def v470 : W := 0xfffc000ffc01137bf00015a
def v471 : W := 0xffff0003ffffc3feec840ffffb0
def v472 : W := 0xfc00fffc000003d1137bf000000
def v473 : W := 0x3fff9f002208407db66c
def v474 : W := 0x3fff0000220840fffea0
def v475 : W := 0x3fff0000220840fffe24
def v476 : W := 0x3fff9f00220840b7ba6c
def v477 : W := 0x3fffffc022084035b26c
def v478 : W := 0x3fffff00220840fffffc
def v479 : W := 0x3fffffc0220000defd5a
def v480 : W := 0x30000030011052c00004c
def v481 : W := 0x3fffffc0220840fffbfe
def v482 : W := 0x3fffffc0220840ffbfff
def v483 : W := 0x3fffffc0220840ff7fff
def v484 : W := 0x3fffffc0220840fff7fd
def v485 : W := 0x3fffffc0220840ffffb5
def v486 : W := 0x3fffffc0220840ffff7e
def v487 : W := 0x3fffffc0220840fffeed
def v488 : W := 0x3fffffc0220840fffffa
def v489 : W := 0x30ffc9f00330d6c35b26c
def v490 : W := 0x300009f00110d6c21026c
def v491 : W := 0x30ffc9f0022084035b26c
def v492 : W := 0x630ffc9f0023094835b26c
def v493 : W := 0x6300009f00010108000048
def v494 : W := 0xd30fffff18fffe4936deea72b7e
def v495 : W := 0x7c00001c00010168010068
def v496 : W := 0xe3f0c00fe0f60d8641201581481
def v497 : W := 0x3fc00001c00110d6c21026c
def v498 : W := 0x39f00000300110d6c21026c
def v499 : W := 0x39c00000000100c64210224
def v500 : W := 0xd30fc00f18f60e4826082862912
def v501 : W := 0x3ff00000000110d6c210224
def v502 : W := 0xfc00fff3ff0ff3d113ffceb43fc
def v503 : W := 0xfffffffc0009f3fddffff21026c
def v504 : W := 0x3ff3ffc0000002ddc52f000000
def v505 : W := 0x3cff07c0ffc1c022b816815b068
def v506 : W := 0x3cff0630ffc9f022b810814b048
def v507 : W := 0x3cff39c0ffc00023a8c6435b224
def v508 : W := 0x3cff3830ffc83023a8c0434b204
def v509 : W := 0xfffffffcffc9f3fffffff35b26c
def v510 : W := 0xe3f0c03fe0fe3d8641201581481
def v511 : W := 0xffffffffff0fc3fddffffeb43b0
def v512 : W := 0xfffffffc0009f3fddf7bf000048
def v513 : W := 0xffffffcc000003fccf293000000
def v514 : W := 0xfffff9cc000003fdcf6b7000000
def v515 : W := 0xfffffffc000033fddf7bf00004c
def v516 : W := 0x3cfffff0ffcff023bbffc35b3fc
def v517 : W := 0xe3f0f9ffe0fe3d8741e657916a5
def v518 : W := 0x3cfffffcffcffc23b9f6d35b2ed
def v519 : W := 0x3cfffffcffc9f023bbfff35b26c
def v520 : W := 0x3cfffffcffcffc23badee35b37e
def v521 : W := 0x3ff00009f00112dfe21026c
def v522 : W := 0x3ff00009f00111f6d2102ed
def v523 : W := 0xc300c00f00360fdc46082ca4d12
def v524 : W := 0xc300c00f00360fdc45201ca4c81
def v525 : W := 0x3ff00009f00112dee21037e
def v526 : W := 0x3ff00009f00111f7d21026c
def v527 : W := 0x3ff00009f00111f7c2102ec
def v528 : W := 0x3ff00009f00112dfc21037c
def v529 : W := 0x3ff000c9f00330d6c35b26c
def v530 : W := 0x3ff0000ffc0110d6c21037e
def v531 : W := 0x3ff0000ffc0110d6c2102ed
def v532 : W := 0x3ff0000ff00110d6c2103fc
def v533 : W := 0x3ff000c9f00110d6c21026c
def v534 : W := 0x3ff018c9f00130d6c25226c
def v535 : W := 0xffffffffff0603fddf7bfca4190
def v536 : W := 0xc0000006000003290000190
def v537 : W := 0x3ffc0009fc0110d6d21026d
def v538 : W := 0x3ffc0009f00110d6f21026c
def v539 : W := 0x3ff318fffc0130d6ca72b7e
def v540 : W := 0x3ffc0009fc0110d6e21026e
def v541 : W := 0xc63f18fffc003218a86295a
def v542 : W := 0xc63cffcffc02329ca35b37e
def v543 : W := 0xff000000c00022a800014b000
def v544 : W := 0xe3f0ffffe0fffd8751f6d7916ed
def v545 : W := 0xfc00ffffff0fc3d113fffeb43b0
def v546 : W := 0xfffffffc000fc3fddffff2103b0
def v547 : W := 0xfff0000ff00111f6c2102ec
def v548 : W := 0xfff0000ff00112dec21037c
def v549 : W := 0xfc000003fff003d220000defc00
def v550 : W := 0xfffc0000000113fff2102a0
def v551 : W := 0xfffc0000000113fff210224
def v552 : W := 0xfffc0009f00112dee21026c
def v553 : W := 0xfffc0009f00111f6d21026c
def v554 : W := 0xfff00009f00113ffc21026c
def v555 : W := 0xfffc000ffc0110d6c21026c
def v556 : W := 0xfffc000ff00113fff2103fc
def v557 : W := 0xfffc000ffc0113fff2102ed
def v558 : W := 0xfffc000ffc0113ffd2103fd
def v559 : W := 0xfffc000ffc0113fef2103ff
def v560 : W := 0xfffc000ffc0113fdf2103ff
def v561 : W := 0xfffc000ffc0113ffe2103fe
def v562 : W := 0xfffc000ffc0113fff2103fa
def v563 : W := 0xfffc000ffc0113fff2103b5
def v564 : W := 0xfffc000ffc0113fff21037e
def v565 : W := 0xffff0033fff033fffc52cdefc4c
def v566 : W := 0xff000000000023b852c14b04c
def v567 : W := 0xf0003000c0300300404101004
def v568 : W := 0xe3fff83fe0fe3da7f9f2d7cb6cd
def v569 : W := 0xf000000000002388424109004
def v570 : W := 0xd300c60f183fce4806082820912
def v571 : W := 0xf003000c0300030108042048
def v572 : W := 0xd3ffc63f18fffe6bbe5ae96b95e
def v573 : W := 0xc000ffc3000fc3d003ad0eb43b0
def v574 : W := 0xfffffffc00c033ffff7bf14b04c
def v575 : W := 0xc000c003ff0fc3d003ad0eb43b0
def v576 : W := 0x100f06001801c268be1aa86a95a
def v577 : W := 0x2cff39f0000001b5d973d000000
def v578 : W := 0x2cff0000e7c001b6e80005cf400
def v579 : W := 0xf000000000020b812804a048
def v580 : W := 0xe300f80fe03e0d8441a01680681
def v581 : W := 0x38300008300100c04200204
def v582 : W := 0x3c0f3ff0ffc9f00030948252268
def v583 : W := 0x3c0f3fc0ff09c020b896825a268
def v584 : W := 0x3cf03fc0ff09c02388c64319224
def v585 : W := 0xc3f0c03f00fe3c0300404101004
def v586 : W := 0xffffffff183fcffddf7bf820912
def v587 : W := 0xffffffffff3003fddf7bfca4c00
def v588 : W := 0xffffc60fffffcffeee082defd12
def v589 : W := 0xffffffcffff003feef293defc00
def v590 : W := 0xff003000c0302bbc52e14b04c
def v591 : W := 0x3fff3ffcfff9fc27f8d6d35b66d
def v592 : W := 0x3fff3ff0fff9f02ffcd6c35be6c
def v593 : W := 0x3fff3ffcffc9f02ffcd6f35b26c
def v594 : W := 0x3fff3ffcfff9fc2bbcd6e35ba6e
def v595 : W := 0xc300c00f00360fd443291ca4591
def v596 : W := 0xc300c00f00360fd807292ca4992
def v597 : W := 0xff003000c03027f852d14b44d
def v598 : W := 0xff003000c03027f852d14b04c
def v599 : W := 0xff003000c03027f852c14b44c
def v600 : W := 0xff003000c0302bbc52c14b84c
def v601 : W := 0xff003c00c03c23b852d14b04d
def v602 : W := 0xff003000f03c23b852c14b84e
def v603 : W := 0xff003000f03023b852c14bc4c
def v604 : W := 0xff003000c83023b852c14b04c
def v605 : W := 0xff003000c0302bbc52e14b84e
def v606 : W := 0xff003000f03c23b852c14b44d
def v607 : W := 0xff003c00c03023b852f14b04c
def v608 : W := 0xff003c00c03c23b852e14b04e
def v609 : W := 0x30000000030000c44000000c00
def v610 : W := 0x300000c0000000c44003000000
def v611 : W := 0xfc00ffc0000fc3d003ad02103b0
def v612 : W := 0x3ff00000000002ccc000000000
def v613 : W := 0xd000ffc3180fc24003ad0a303b0
def v614 : W := 0x3ff0000e7f0002eec0005cfc00
def v615 : W := 0x3ff003000f0302bbc52c14b84c
def v616 : W := 0x3ff003000f03027f852c14b44c
def v617 : W := 0xfc000003ff0fc3d000840eb43b0
def v618 : W := 0xd000c603ff0fc240028c0eb43b0
def v619 : W := 0x3ff003c00c03027f852d14b04c
def v620 : W := 0x3ff003c00c0302bbc52e14b04c
def v621 : W := 0x3ff003c00f0302ffc52f14bc4c
def v622 : W := 0x3ff003c00f03c23b852c14b04c
def v623 : W := 0x3ff003c00f03c2ffc52f14bc4f
def v624 : W := 0x3ff003c00f03c2ffc52d14bc4d
def v625 : W := 0x3ff003c00f03c2ffc52f14b84e
def v626 : W := 0x3ff003c00f03c2ffc52f14b44d
def v627 : W := 0x3ff003c00f03c2ffc52e14bc4e
def v628 : W := 0x3ff003c00f03c2ffc52f14bc4a
def v629 : W := 0x3ff39fc0000002ddd73f000000
def v630 : W := 0xc0001c00700002088060018020
def v631 : W := 0x10003ff01809f00110d6c21026c
def v632 : W := 0x10000600ffc9f0022084035b26c
def v633 : W := 0xdf0fc7ff18fffe78be1ba86295a
def v634 : W := 0xdf0fc63f1ffffe78be18a86e95a
def v635 : W := 0x100f06001801c268be1aa86295a
def v636 : W := 0x100f06001801c268be18a86a95a
def v637 : W := 0xdf0fc7ff1ffffe68be1ea87a97a
def v638 : W := 0x100f3ff018c9f00130d6c25226c
def v639 : W := 0x100f0630ffc9f0023094835b26c
def v640 : W := 0x10ff063018c9f023b852c14b04c
def v641 : W := 0x1c00ffc3ff0fc25003ad0eb43b0
def v642 : W := 0x1c0f06001801c278be18a86295a
def v643 : W := 0xffff0603fff1c3fefe18adefd5a
def v644 : W := 0xc300f83f00fe3c0101e05200285
def v645 : W := 0xc300c03fe0fe3c0200800781685
def v646 : W := 0xfffffffc1801c3fdff7bf86295a
def v647 : W := 0x2cf039c0e700019741e557956a5
def v648 : W := 0x3ff003000c0302ffc52c14b04c
def v649 : W := 0x3cff3ff0ffc9f26bbedeeb7bb7e
def v650 : W := 0xc300c03f00fe3d8441201480481
def v651 : W := 0x1c0f07c01f01c278be1ea87e97a
def v652 : W := 0x1c0f07c01f01c278be1ba86e95a
def v653 : W := 0x1c0f07c01f01c278be1da87e97a
def v654 : W := 0x1c0f07c01f01c278be1fa87e97a
def v655 : W := 0x1c0f07c01f01c278be1fa87a97a
def v656 : W := 0x1c0f07c01f01c278be1fa87697a
def v657 : W := 0x1c0f07c0ffc9f022b896835b26c
def v658 : W := 0x1c0f3ff01f09f021b8d6c25a26c
def v659 : W := 0x1cff07f01fc1f023b856c15b06c
def v660 : W := 0x1ffffffc0000027ddf7bf000000
def v661 : W := 0x1fff0003fff0027eec000defc00
def v662 : W := 0xeff0f9ffe7fe3da7c9e657996a5
def v663 : W := 0x20f03ff0e0c9f00310d6c31126c
def v664 : W := 0x20f03830ffc9f00320c4435b26c
def v665 : W := 0x20ff3830e0c83023b8d2c34b24c
def v666 : W := 0x2c00ffc3ff0fc19003ad0eb43b0
def v667 : W := 0xc30fc03f00fe3c083410a04284a
def v668 : W := 0xd000c63f180ffe401218a82015a
def v669 : W := 0xc300c63f00fffc001218a00015a
def v670 : W := 0xd000c60318fffe402208086295a
def v671 : W := 0xc300c03f18fffc002000086295a
def v672 : W := 0x2cf039c0e70001b7c9e757956a5
def v673 : W := 0x3cff3ff0ffc9f1a7f9f6d7db6ed
def v674 : W := 0xc300c03f00fe3e4806082820912
def v675 : W := 0x2cf039c0e70001b7c9e5579d6a5
def v676 : W := 0x2cf039c0e70001b7c963558d400
def v677 : W := 0x2cf039c0e70001b7c9e6579d6a5
def v678 : W := 0x2cf039c0ffc9f023a8c6435b26c
def v679 : W := 0x2cf039c0e70001b7c9e7579d6a5
def v680 : W := 0x2cf039c0e70001b7c9e757996a5
def v681 : W := 0x2cf03ff0e709f02398d6c31926c
def v682 : W := 0x2cff0000e70001beec0005cfc00
def v683 : W := 0x2cff39c0000001bddd73f000000
def v684 : W := 0x2cff39f0e7c03023b8d6c35b26c
def v685 : W := 0x2fff0000e70001becc00058d400
def v686 : W := 0x2fff0000e7f0002eec00014bc00
def v687 : W := 0x2fff39fc0000002ddc52f000000
def v688 : W := 0x2fff39c0000001bdcd635000000
def v689 : W := 0x2fff0003fff001beec000defc00
def v690 : W := 0x2ffffffc000001bddf7bf000000
def v691 : W := 0xfcffffc3ffcfc3f2abad0fff3b0
def v692 : W := 0x3c000000ffc9f0022084035b26c
def v693 : W := 0xfcfffff3ff0fc3f19bffceb43b0
def v694 : W := 0x3c003fc0ff01c250028d0a34330
def v695 : W := 0x3c003fc0ff01c19001a506942a0
def v696 : W := 0x3cff3ff0ffc9f273badfcb7f37c
def v697 : W := 0x3cff3ff0ffc9f1b3b9f7c7df2ec
def v698 : W := 0xc3000000000003dc44000000000
def v699 : W := 0xfcfffff0ffc9f3f3bbffc35b26c
def v700 : W := 0xc300c00f00360fcc47283ca0d93
def v701 : W := 0xfcff3ff3ffc9f3f3b8d6cfff26c
def v702 : W := 0xfcfffff3ffcff263badecb7b37c
def v703 : W := 0xfcfffff3ffcff1a3b9f6c7db2ec
def v704 : W := 0x3c003fc0ff09c00000840a34330
def v705 : W := 0x3c003fc0ff09c18001a406902a0
def v706 : W := 0x3c003fc0ff09c01000850214220
def v707 : W := 0x3c003fc0ff09c000028d0210330
def v708 : W := 0x3c003fc0ff09c240028c0a30330
def v709 : W := 0xc3f0c03f00f63c0740405101405
def v710 : W := 0xfff0fffffffffd9741e557956a5
def v711 : W := 0x3c003fc0ff0fc000008402103b0
def v712 : W := 0x3c003fc0ff09c3d003ad0eb43b0
def v713 : W := 0x3c003fc3ff0fc00000840a30330
def v714 : W := 0x3c003fc3ff0fc250028d0eb43b0
def v715 : W := 0x3c003fc3ff0fc19001a50eb43b0
def v716 : W := 0x3c003ff00009f00110d6c21026c
def v717 : W := 0x3c003fc3ff0fc3d003ad0eb43b0
def v718 : W := 0x3c00ffc0ff0fc19003ad06943b0
def v719 : W := 0x3c00ffc0ff0fc000028c0210330
def v720 : W := 0x3c00ffc3ff0fc00003ad0eb43b0
def v721 : W := 0x3c00ffc0ff0fc3d003ad0eb43b0
def v722 : W := 0x3c00ffc0ff0fc25003ad0a343b0
def v723 : W := 0x3cff0000e70003fecc00058d400
def v724 : W := 0x3cff0000ff0001b6e80005cf400
def v725 : W := 0x3cff0000ff00027aac00096f800
def v726 : W := 0x3cff3ff0ffc9f27bbcd6cb7fa6c
def v727 : W := 0x3cff3ff0ffc9f1b7f8d6c7df66c
def v728 : W := 0xffff3ff3fff9f26bbcd6cb7ba6c
def v729 : W := 0xffff3ff0ffc9f3fffcd6c35b26c
def v730 : W := 0xffff3ff3fff9f1a7f8d6c7db66c
def v731 : W := 0x3cff0000ffc0002aac00014b800
def v732 : W := 0x3cff0000ffc00026e800014b400
def v733 : W := 0x3cff0000ffc001a6e80005cb400
def v734 : W := 0x3cff0000ffc001b6e800014b000
def v735 : W := 0x3cff0000ffc0026aac00096b800
def v736 : W := 0x3cff0003fff0027aac000defc00
def v737 : W := 0x3cff0000ffc003feec000defc00
def v738 : W := 0x3cff0003fff001b6e8000defc00
def v739 : W := 0x3cff0003fff003feec000defc00
def v740 : W := 0x3cff39c0000003fdcd635000000
def v741 : W := 0x3cff3fc0000002799e5be000000
def v742 : W := 0x3cff3fc0000001b5d973d000000
def v743 : W := 0x3cff3fc0ff09c023b8d6c35b26c
def v744 : W := 0x3cff3fc0ffc1c023b8d6c35b26c
def v745 : W := 0x3cff3fc0ffc9f022a884035b26c
def v746 : W := 0x3cff3fc0ffc9c022b896835b268
def v747 : W := 0x3cff3fc0ffc9c023a8c6435b224
def v748 : W := 0x3cff3fc0ffc9f023b8d6c35b26c
def v749 : W := 0x3cff0000ffc0027aac00014b000
def v750 : W := 0x3cff3ff0ffc9f1b7f9f7d35b26c
def v751 : W := 0x3cff3ff0ffc9f27bbedfe35b26c
def v752 : W := 0xfffffffcffc9f1a7f9f6d35b26c
def v753 : W := 0xfffffffcffc9f26bbedee35b26c
def v754 : W := 0x3cff3ff0000001a5d972d000000
def v755 : W := 0x3cff3ff0000000299c52e000000
def v756 : W := 0x3cff3ff000000025d852d000000
def v757 : W := 0x3cff3ff0000001b5d852c000000
def v758 : W := 0x3cff3ff0000002699e5ae000000
def v759 : W := 0x3cff3ff0000002799c52c000000
def v760 : W := 0x3cff3ff0000003fddf7bf000000
def v761 : W := 0x3cff3ff0ff01c023b8d6c35b26c
def v762 : W := 0x3cff3ff0ffc1f023b8d6c35b26c
def v763 : W := 0x3cff3ff0ff09c02398d6c319224
def v764 : W := 0x3cff3ff0ff09c021b8d6c25a268
def v765 : W := 0x3cff3ff0ff09f023b8d6c35b26c
def v766 : W := 0x3cff3ff0ff09f02198d6c21026c
def v767 : W := 0x3cff3ff0ffc1c023b856c15b068
def v768 : W := 0x3cff3ff0ffc9f02398d6c311224
def v769 : W := 0x3cff3ff0ffc9f021b8d6c252268
def v770 : W := 0x3cff3ff0ffc9f00330d4c35326c
def v771 : W := 0x3cff3ff0ffc9c023b8d6c35b220
def v772 : W := 0x3cff3ff0ffc9f022b894835b268
def v773 : W := 0x3cff3ff0ffc9f023a8c4435b224
def v774 : W := 0x3fff3ffc00000025d852d000000
def v775 : W := 0x3fff0000fff00026e800014b400
def v776 : W := 0x3cfffffc000001b5db7bf000000
def v777 : W := 0x3cfffffc000003fddf7bf000000
def v778 : W := 0x3cfffffc000002799f7bf000000
def v779 : W := 0x3fff0000ffc0002eec00014b000
def v780 : W := 0x3fff0000fff001beec0005cfc00
def v781 : W := 0x3fff0000fff0002aac00014b800
def v782 : W := 0x3fff0003fff0002eec000defc00
def v783 : W := 0x3fff0000fff003feec000defc00
def v784 : W := 0x3fff0000fff0027eec00096fc00
def v785 : W := 0x3fff3ff00000002ddc52c000000
def v786 : W := 0x3fff3ffc0000027dde5bf000000
def v787 : W := 0x3fff3ffc000000299c52e000000
def v788 : W := 0x3fff3ffc000001bddd73f000000
def v789 : W := 0xc000c003ffcff3d223ad0fff3fc
def v790 : W := 0x3ffffffc0000002ddf7bf000000
def v791 : W := 0x3fff3ffc000003fddf7bf000000
def v792 : W := 0xc000fff3000ff3d113ffceb43fc
def v793 : W := 0xc300c00ffffffd8661a417db6ed
def v794 : W := 0xd3ffc63f18fffe4f7658f963d5f
def v795 : W := 0xc300c00ffffffe4a268c2b7bb7e
def v796 : W := 0xf3ffc63ff8ffffce7618ade3d5a
def v797 : W := 0xc300ffff003ffd8551f6d6906ed
def v798 : W := 0xf3fffe3ff8fffe4b36d8eb63b5e
def v799 : W := 0xf3fffe3ff8fffd8771f0d7c36cd
def v800 : W := 0xc300c03ffffffc022084035b26c
def v801 : W := 0xc30fc63f00fffc083618a04295a
def v802 : W := 0xc30fc03f18fffc083410a86295a
def v803 : W := 0xc300ffff00fffc0110d6c21026c
def v804 : W := 0xc300ffff003ffe4916deea30b7e
def v805 : W := 0xc3f0c03f00fe3c0640000101400
def v806 : W := 0xc3f0c03f00fe3c0540405000000
def v807 : W := 0xc3f0c03fe0fe3c0740c05781685
def v808 : W := 0xc3f0f83f00fe3c0741e05301685
def v809 : W := 0xc3ffc03f00f63e6bbe5ae96b95e
def v810 : W := 0xc3ffc03c00c033ffff7bf14b04c
def v811 : W := 0xc3ff003300f033fffc52cdefc4c
def v812 : W := 0xc3ffc03f00f63da7f972d5cb4cd
def v813 : W := 0xc3ffc03f00fe3c23b852c14b04c
def v814 : W := 0xd30fc63f00fffe481618a00015a
def v815 : W := 0xd300c63f18fffe4002080820110
def v816 : W := 0xd000fff3180ff24112deca3037c
def v817 : W := 0xd000c603ffcff242228c0b7b37c
def v818 : W := 0xd30f000318fffe482400086295a
def v819 : W := 0xd30fc60318ffc24826080862910
def v820 : W := 0xd30fc03f18fffe482400086295a
def v821 : W := 0xd30fc03f18fe3e4824000862800
def v822 : W := 0xd30fc63c000ffe481618a00015a
def v823 : W := 0xd30fc63f00fe3e481618a000000
def v824 : W := 0xd30fc63f18fffe4032188862158
def v825 : W := 0xd30fc63f180fc2481618a820110
def v826 : W := 0xd30fc63f18fffc003218a04215a
def v827 : W := 0xd30fc63f18fffc003010886295a
def v828 : W := 0xd30fc63f18fffc083410a04284a
def v829 : W := 0xd3ff0003fff0026eec000defc00
def v830 : W := 0xd30fc63f18fffe4834108862848
def v831 : W := 0xd30fc63f18fffe4826080862910
def v832 : W := 0xd30fc63f18fffe481618a820110
def v833 : W := 0xd30fc63f18fffe483618a042048
def v834 : W := 0xd3fffffc0000026ddf7bf000000
def v835 : W := 0xe300f83fe0fe3d8001a00680280
def v836 : W := 0xe3f0c03f00fe3d8440000000000
def v837 : W := 0xe3f0c03fe0fe3d8740405581405
def v838 : W := 0xe3f0c03fe0fe3d8640800781685
def v839 : W := 0xe3f0f83f00fe3d8741605101405
def v840 : W := 0xe3f0f83f00fe3d8541e05200285
def v841 : W := 0xe3f0f83fe0fe3c0740c05301605
def v842 : W := 0xe3f0f83fe0fe3c0300c04781685
def v843 : W := 0xe3f0f83fe0fe3c0301e05301285
def v844 : W := 0xe3f0f83fe0fe3d8541e05680280
def v845 : W := 0xe3f0f83fe0fe3d8301e04781284
def v846 : W := 0xe3f0f83fe0fe3d8641a00781680
def v847 : W := 0xfc003fc3ff01c3d003ad0eb43b0
def v848 : W := 0xf3fffffc000003cd577bf000000
def v849 : W := 0xefff0003e7f001beec0005cfc00
def v850 : W := 0xe3ff0003fff001aeec000defc00
def v851 : W := 0xe3f0f83fe0fe3d8741e05301204
def v852 : W := 0xe3f0f83fe0fe3d8741605581400
def v853 : W := 0xe3fffffc000001addf7bf000000
def v854 : W := 0xeffff9fc000001bddd73f000000
def v855 : W := 0xf3ff0003fff003ce64000defc00
def v856 : W := 0xfc000003ffc9f3d220840fff26c
def v857 : W := 0xfc003fc3ff09c3d001a50eb42a0
def v858 : W := 0xfc003fc3ff0fc3d000840eb43b0
def v859 : W := 0xfc003fc3ff09c3d0028d0eb4330
def v860 : W := 0xfc00ffc0ff01c3d003ad0eb43b0
def v861 : W := 0xe3f0f83fe0fe3d8740c04781604
def v862 : W := 0xfc00ffc3ff0fc19001a506942a0
def v863 : W := 0xfc00ffc0ff0fc3d003ad02103b0
def v864 : W := 0xfc00ffc0ff09c3d003ad06942a0
def v865 : W := 0xfc00ffc0ff09c3d003ad0a34330
def v866 : W := 0xfc00ffc3ff09c3d003ad0eb4220
def v867 : W := 0xfc00ffc3ff07c3d003ad0eb43b0
def v868 : W := 0xfc00ffc3ff01c3d0032d0cb4130
def v869 : W := 0xfc00ffc3ff0fc18001a40eb43b0
def v870 : W := 0xfc00ffc3ff0fc18003ad06903b0
def v871 : W := 0xfc00ffc3ff0fc24003ad0a303b0
def v872 : W := 0xfc00ffc3ff0fc240028c0eb43b0
def v873 : W := 0xfc00ffc3ff0fc3d001a40eb42a0
def v874 : W := 0xfc00ffc3ff0fc3c003ac0eb03b0
def v875 : W := 0xfc00ffc3ff0fc250028d0a34330
def v876 : W := 0xfc00ffc3ff0fc3d0028c0eb4330
def v877 : W := 0xfc00ffffff0003d1137bfca4000
def v878 : W := 0xfc00ffc3fff003d223290defc00
def v879 : W := 0xfc00ffc3ff0fc3d003ad0a30330
def v880 : W := 0xfc00ffc3ff0fc3d003ad06902a0
def v881 : W := 0xfc00fff00009f3d113ffc21026c
def v882 : W := 0xfcff0003ff0003feec000defc00
def v883 : W := 0xfcff0003ffc003faac000def800
def v884 : W := 0xfcff0003ffc003f6e8000def400
def v885 : W := 0xfcffffc0000003fddf7bf000000
def v886 : W := 0xfcfffff0000003f99f7be000000
def v887 : W := 0xfcfffff0000003f5db7bd000000
def v888 : W := 0xffff0000e70003fccc000484000
def v889 : W := 0xfffffffce70003ffdf7bf58d400
def v890 : W := 0xffff39c3fff003ffed635defc00
def v891 : W := 0xffffffffffffffffff7bfdefd5a
def v892 : W := 0xffff0000e70003fecc000109000
def v893 : W := 0xffff0000e7f003feec0005cfc00
def v894 : W := 0xffff0000ffc001a6e800014b000
def v895 : W := 0xffff0000ff0003feec000defc00
def v896 : W := 0xffff0000ffc0026aac00014b000
def v897 : W := 0xffff0003fff001a6e8000defc00
def v898 : W := 0xffff0000fff003feec00014bc00
def v899 : W := 0xffff0000ffc003feec00096f800
def v900 : W := 0xffff0000ffc003feec0005cf400
def v901 : W := 0xffff0003e7f003fecc00058d400
def v902 : W := 0xffff0003ff3003feec000defc00
def v903 : W := 0xffff0003ff0fc3fccc840eb43b0
def v904 : W := 0xffff0003ff0003fecc000dad400
def v905 : W := 0xffff0003ff0003fcec000cee800
def v906 : W := 0xffff0003ffc003feec000def000
def v907 : W := 0xffff0003fff003f6e8000def400
def v908 : W := 0xffff0003fff0026aac000defc00
def v909 : W := 0xffff0003fff001b6e80005cf400
def v910 : W := 0xffff0003fff001aeec0005cbc00
def v911 : W := 0xffff0003fff003de64000de7c00
def v912 : W := 0xffff0003fff0027aac00096f800
def v913 : W := 0xffff0003fff0026eec00096bc00
def v914 : W := 0xffff0003fff003eeec000debc00
def v915 : W := 0xffff0003fff003feec00096b800
def v916 : W := 0xffff0003fff003fecc000da5400
def v917 : W := 0xffff0003fff003fcec000ce6800
def v918 : W := 0xffff0003fff003faac000def800
def v919 : W := 0xffff0003fff003feec0005cb400
def v920 : W := 0xffff39c0000003fdcc424000000
def v921 : W := 0xffff39c0000003fccd210000000
def v922 : W := 0xffff3ff0000001a5d852c000000
def v923 : W := 0xffff3fc0000003fddf7bf000000
def v924 : W := 0xffff3ff0000002699c52c000000
def v925 : W := 0xffff3ff3003003fddc52cca4c00
def v926 : W := 0xffff3ff0000003fdde5be000000
def v927 : W := 0xffff3ff0000003fddd73d000000
def v928 : W := 0xffff3ffc000003fddc52f000000
def v929 : W := 0xffffffc3003603fccf290ca4d90
def v930 : W := 0xffffffc0000003fcdf3ba000000
def v931 : W := 0xfffff9fc000003fdcd635000000
def v932 : W := 0xffffffc0000003fdcf6b5000000
def v933 : W := 0xfffffff0000003fddf7bc000000
def v934 : W := 0xffffffcc000003fddf7bf000000
def v935 : W := 0xfffffffc000003f5db7bd000000
def v936 : W := 0xfffffffc000002699f7bf000000
def v937 : W := 0xfffffffc000001b5d973d000000
def v938 : W := 0xfffffffc000001addd72f000000
def v939 : W := 0xfffffffc000001a5db7bf000000
def v940 : W := 0xfffffffc000003dd5779f000000
def v941 : W := 0xfffffffc000002799e5be000000
def v942 : W := 0xfffffffc0000026dde5af000000
def v943 : W := 0xfffffffc000003eddf7af000000
def v944 : W := 0xfffffffc000003fdde5ae000000
def v945 : W := 0xfffffffc000003fdcf695000000
def v946 : W := 0xfffffffc000003fcdf39a000000
def v947 : W := 0xfffffffc000003f99f7be000000
def v948 : W := 0xfffffffc000003fddd72d000000
def v949 : W := 0xfffffffc000003fddf7bf480481
def v950 : W := 0xfffffffc000003fddf7bf484080
def v951 : W := 0xffff39fc000003fddd73f000000
def v952 : W := 0xfffffffc070003fddf7bf00c000
def v953 : W := 0xfffffffc00060ffddf7bf000112
def v954 : W := 0xfffffffc00003ffddf7bf000005
def v955 : W := 0xfffffffc000003fddf7bf824800
def v956 : W := 0xfffffffc000003fddf7bf824110
def v957 : W := 0xfffffffc000003fddf7bf820912
def v958 : W := 0xfffffffc000603fddf7bf000190
def v959 : W := 0xfffffffc0001c3fddf7bf00015a
def v960 : W := 0xfffffffc00003ffddf7bf00004a
def v961 : W := 0xfffffffc00060ffddf7bf000081
def v962 : W := 0xfffffffc003003fddf7bf000c00
def v963 : W := 0xfffffffc000fc3fddf7bf000110
def v964 : W := 0xfffffffc000e3ffddf7bf000000
def v965 : W := 0xfffffffc00c833fddf7bf000000
def v966 : W := 0xfffffffc00300ffddf7bf000802
def v967 : W := 0xfffffffc00300ffddf7bf000401
def v968 : W := 0xfffffffc00f03ffddf7bf000000
def v969 : W := 0xffffffff000e03fddf7bf000000
def v970 : W := 0xfffffffc1f0003fddf7bf824000
def v971 : W := 0xfffffffc1801c3fddf7bf820110
def v972 : W := 0xfffffffce70003fddf7bf484000
def v973 : W := 0xffffffff000603fddf7bf820110
def v974 : W := 0xffffffff000603fddf7bf480080
def v975 : W := 0xffffffff000003fddf7bfca4000
def v976 : W := 0xffffffff00360da5d972d480481
def v977 : W := 0xffffffff003003fddf7bf820800
def v978 : W := 0xffffffff003003fddf7bf480400
def v979 : W := 0xffffffff003603fddf7bfca4d90
def v980 : W := 0xffffffff00360ffddf7bf000000
def v981 : W := 0xffffffff00360e699e5ae820912
def v982 : W := 0xffffffff00fe3ffddf7bf820912
def v983 : W := 0xffffffff00360ffddf7bfca4c81
def v984 : W := 0xffffffff00360ffddf7bfca4992
def v985 : W := 0xffffffff00360ffddf7bfca4591
def v986 : W := 0xffffffff00360ffddf7bfca4d12
def v987 : W := 0xffffffff00f003fddf7bf000000
def v988 : W := 0xffffffff00fe3ffddf7bf480481
def v989 : W := 0xffffffff180ffffddf7bf82015a
def v990 : W := 0xffffffff180003fddf7bf820000
def v991 : W := 0xffffffff00fffffddf7bf00015a
def v992 : W := 0xffffffff180fc3fddf7bfca4190
def v993 : W := 0xffffffffe00003fddf7bf480000
def v994 : W := 0xffffffff18fffffddf7bf820110
def v995 : W := 0xffff0003fff03ffeec000defc05
def v996 : W := 0xffff0003fff003feed211defc00
def v997 : W := 0xffff0003fff003feed201defc81
def v998 : W := 0xffffffffff0fc3fddf7bfca4110
def v999 : W := 0xffff0003fff003feed210defc80
def v1000 : W := 0xffff0003fff003feee092defc00
def v1001 : W := 0xffff0003fff003feee090defd10
def v1002 : W := 0xffff0003fff003feee082defd12
def v1003 : W := 0xffff0003fff60ffeec000defd12
def v1004 : W := 0xffff0003fff603feec000defd90
def v1005 : W := 0xffff0003fff1c3feec000defd5a
def v1006 : W := 0xffff0003fff03ffeec000defc4a
def v1007 : W := 0xffff0003fff60ffeec000defc81
def v1008 : W := 0xffff0003fffe3ffeec000defc00
def v1009 : W := 0xffff0003ffffc3feec000defd10
def v1010 : W := 0xffffffff00360ffddf7bfca0d93
def v1011 : W := 0xffffc00cffc003feef29314b000
def v1012 : W := 0xffff003ffff03ffeec000defc00
def v1013 : W := 0xffff000ffff00ffeec002defc02
def v1014 : W := 0xffff000ffff00ffeec001defc01
def v1015 : W := 0xffff000ffff003feec003defc00
def v1016 : W := 0xffff0033fff833feec000defc00
def v1017 : W := 0xffff0603fff1c3feee080defd10
def v1018 : W := 0xffff01c3fff003feec030defc00
def v1019 : W := 0xffff07c3fff003feee090defc00
def v1020 : W := 0xffffc003fff603feee080defd10
def v1021 : W := 0xffffc003fff003feef290defc00
def v1022 : W := 0xffff39c3fff003feed210defc00
def v1023 : W := 0xffffc003fff603feed200defc80
def v1024 : W := 0xffffc003fffe03feec000defc00
def v1025 : W := 0xffffc00ffff603feef293defd90
def v1026 : W := 0xffffc00ffff003feee082defc00
def v1027 : W := 0xffffc00ffff003feed201defc00
def v1028 : W := 0xffffc00fff0603fccf293ca4190
def v1029 : W := 0xffffc00ffff60ffeec000defc00
def v1030 : W := 0xffffc00ffff60e6aae08296b912
def v1031 : W := 0xffffc00ffff60da6e92015cb481
def v1032 : W := 0xffffc00ffff60ffeef292defd92
def v1033 : W := 0xffffc00ffff60ffeef283defd93
def v1034 : W := 0xffffc00ffff60ffeef291defd91
def v1035 : W := 0xffffc00ffff60ffeef293defd12
def v1036 : W := 0xffffc00ffff60ffeef293defc81
def v1037 : W := 0xffffc603ffffc3feef290defd90
def v1038 : W := 0xffffc03ffffe3ffeee082defd12
def v1039 : W := 0xffffc03ffffe3ffeed201defc81
def v1040 : W := 0xffffc603fff003feee080defc00
def v1041 : W := 0xffffc03ffffffffeec000defd5a
def v1042 : W := 0xfffff803fff003feed200defc00
def v1043 : W := 0xffffc63ffffffffeee080defd10
def v1044 : W := 0xffffc603fffffffeee080defd5a
def v1045 : W := 0xffffffc0000fc3fccfad02103b0
def v1046 : W := 0xfc00ffc3ff0fc3d807ad2eb43b0
def v1047 : W := 0xffffffc3ffffc3feef290defd10
def v1048 : W := 0xfc00ffc3ff0fc3d443ad1eb47b1
def v1049 : W := 0xfc00ffc3ff0fc3d443ad1eb43b0
def v1050 : W := 0xfc00ffc3ff0fc3d443ad0eb47b0
def v1051 : W := 0xfc00ffc3ff0fc3d807ad0eb4bb0
def v1052 : W := 0xfc00ffc3ff3fcfd003ad0eb4bb2
def v1053 : W := 0xfc00ffc3ff3fc3d003ad0eb4fb0
def v1054 : W := 0xfc00ffc3ff0fffd003ad0eb43b5
def v1055 : W := 0xfc00ffc3ff0fc3d807ad2eb4bb2
def v1056 : W := 0xfc00ffc3ff3fcfd003ad0eb47b1
def v1057 : W := 0xfc00ffcfff0fc3d003ad3eb43b0
def v1058 : W := 0xfc00ffc3ffffffd003ad0eb43b0
def v1059 : W := 0xfc00ffcfff0fcfd003ad1eb43b1
def v1060 : W := 0xffffc03ffff003feec000defc00
def v1061 : W := 0xff00ffcfff3fcfd003ad0eb43b0
def v1062 : W := 0xff00ffc3ffffc3d003ad0eb43b0
def v1063 : W := 0xff00ffc3ff0fc3dc47ad0eb43b0
def v1064 : W := 0xfc00ffffff0fffd003ad0eb43b0
def v1065 : W := 0xfc00fff3ffcff3d003ad0eb43b0
def v1066 : W := 0xff00ffc3ff3fc3d807ad0eb4bb0
def v1067 : W := 0xff00ffc3ff3fc3d443ad0eb47b0
def v1068 : W := 0xff00ffcfff0fc3d443ad1eb43b0
def v1069 : W := 0xff00ffcfff0fc3d807ad2eb43b0
def v1070 : W := 0xff00ffcfff3fcd8441a416906a1
def v1071 : W := 0xff00ffcfff3fc3dc47ad3eb4fb0
def v1072 : W := 0xff00ffcfff3fce48068c2a30b32
def v1073 : W := 0xff00ffcfff3fcfdc47ad3eb4bb2
def v1074 : W := 0xff00ffcfff3fcfdc47ad2eb4fb2
def v1075 : W := 0xff00ffcfff3fcfdc47ad1eb4fb1
def v1076 : W := 0xff00ffcfff3fcfdc47ad3eb47b1
def v1077 : W := 0xff00ffffff0fc3d003ad0eb43b0
def v1078 : W := 0xff00ffcfff3fcfdc47ad3eb4fb3
def v1079 : W := 0xff00ffffffffffd443ad1eb47b1
def v1080 : W := 0xff00ffffffffffd807ad2eb4bb2
def v1081 : W := 0xe3f0f9ffe0fe3d8741e557916a5
def v1082 : W := 0xe3f0f83fe7fe3d8741e0578d685
def v1083 : W := 0xe3f0f83fe0fe3d9741e15781685
def v1084 : W := 0xe3f0f83fe0fe3d9741e05785685
def v1085 : W := 0xfff0ffc3ff0fc3d443ad0eb43b0
def v1086 : W := 0xe3f0f83fe0fe3d9741e15785685
def v1087 : W := 0xe3f0f83fe7fe3d8741e457956a5
def v1088 : W := 0xe3f0f9ffe0fe3d8741e35781685
def v1089 : W := 0xeff0f9ffe0fe3d9741e15781685
def v1090 : W := 0xec00f9c3e70e019001a506942a0
def v1091 : W := 0xeff0f83fe7fe3d9741e05785685
def v1092 : W := 0xd30fc63f1ffffe483618a86e95a
def v1093 : W := 0xd30fc63f18fffe583619a86295a
def v1094 : W := 0xd30fc63f18fffe583618a86695a
def v1095 : W := 0xd30fc63f18fffe583619a86695a
def v1096 : W := 0xdf0fc7ff18fffe583619a86295a
def v1097 : W := 0xdf0fc63f1ffffe583618a86695a
def v1098 : W := 0xd30fc7ff18fffe48361ba86295a
def v1099 : W := 0x3cff3ff0ffcffc23b8d6c35b2ed
def v1100 : W := 0x3cff3ff0fff9f023b8d6c35be6c
def v1101 : W := 0xff0fffc3ff0fc3d807ad0eb43b0
def v1102 : W := 0x3cff3ffcffc9fc23b8d6d35b26d
def v1103 : W := 0x3cff3ff3fffffc23b8d6c35b26c
def v1104 : W := 0x3cff3ff0fff9fc23b8d6c35ba6e
def v1105 : W := 0x3cff3ffcffc9f023b8d6f35b26c
def v1106 : W := 0x3cfffffcffcffc23b8d6c35b26c
def v1107 : W := 0x3cff3ffcffc9fc23b8d6e35b26e
def v1108 : W := 0x3fff3ffcfff9fc23b8d6c35b26c
def v1109 : W := 0xc300c003000603dc47290ca4190
def v1110 : W := 0xc300c00f003603dc47293ca4d90
def v1111 : W := 0xc300c00f00360fdc47293ca4d12
def v1112 : W := 0xc300c00f00360fdc47293ca4591
def v1113 : W := 0xc300c00f00360fdc47292ca4d92
def v1114 : W := 0xc300c00f00360fdc47291ca4d91
def v1115 : W := 0xc300c00f00360fdc47293ca4992
def v1116 : W := 0xc300c00f00360fdc47293ca4d93
def v1117 : W := 0xfcfffff3ffcff023b8d6c35b26c
def v1118 : W := 0xffff3ff3fff9f023b8d6c35b26c
def v1119 : W := 0xfffffffcffc9f023b8d6c35b26c
def v1120 : W := 0x3cff3ff0fff9fc23b8d6c35b66d
def v1121 : W := 0xfc00ffcfff0fcfd003ad2eb43b2
def v1122 : W := 0xfffffffc000003fddf7bf484400
def v1123 : W := 0xf3fffe3f18ffffcd7778f86295a
def v1124 : W := 0x25002090824110
def v1125 : W := 0x19440000484400
def v1126 : W := 0x19001210484080
def v1127 : W := 0x18441201480481
def v1128 : W := 0x24806082820912
def v1129 : W := 0x19441211000000
def v1130 : W := 0x25806092000000
def v1131 : W := 0x25804000824800
def v1132 : W := 0xe3c0000800200285
def v1133 : W := 0xffc000000000015a
def v1134 : W := 0xf000022000014bc00
def v1135 : W := 0xe70000020000058d400
def v1136 : W := 0x1801c0002000086295a
def v1137 : W := 0xf03c0200000101405
def v1138 : W := 0x1f01c00000040834130
def v1139 : W := 0x1f0000002000086e800
def v1140 : W := 0xe000000200800781685
def v1141 : W := 0xe7000000008406942a0
def v1142 : W := 0xf03c002000004284a
def v1143 : W := 0x300360c0000000480481
def v1144 : W := 0x30030000000000ca4c00
def v1145 : W := 0x3180fc00000000820110
def v1146 : W := 0x300fe3c0000000000000
def v1147 : W := 0x300360c0000000820912
def v1148 : W := 0x318f0000020000862800
def v1149 : W := 0x3f8fffc0220800fe3fdf
def v1150 : W := 0x3e0f0000200000581400
def v1151 : W := 0x3ff00000000000ca4000
def v1152 : W := 0x3e00e000000800680280
def v1153 : W := 0x3fffffc0020840ef6bfa
def v1154 : W := 0x3fffffc0200840fb57b5
def v1155 : W := 0x3c00003c0100405000005
def v1156 : W := 0x3000c8300000000000000
def v1157 : W := 0x3c00003c001010a00004a
def v1158 : W := 0x3c000000011052f000000
def v1159 : W := 0x6000001c0001218a00015a
def v1160 : W := 0x7c00001c000020d0010130
def v1161 : W := 0x7c000000000121ba000000
def v1162 : W := 0x38000000000101e05200285
def v1163 : W := 0x39c00000000001a502102a0
def v1164 : W := 0x39c00000000101635000000
def v1165 : W := 0xc00c00060c0001201000081
def v1166 : W := 0xc00c0000000003293000000
def v1167 : W := 0xc600000fc00002080000110
def v1168 : W := 0xc03c000e3c0000000000000
def v1169 : W := 0xc00c00060c0002082000112
def v1170 : W := 0xc63c000000001218a000000
def v1171 : W := 0xf83c0000000101605000000
def v1172 : W := 0xf800000e000001a00200280
def v1173 : W := 0xf83fe0fe3c0301e05781685
def v1174 : W := 0xffc00000000003290000000
def v1175 : W := 0xffc3ff0fc00003ad0eb43b0
def v1176 : W := 0xfffc000ffc0103ed52103b5
def v1177 : W := 0xfffc000e3c0113fbf200285
def v1178 : W := 0xfffc000ffc0013bda2103fa
def v1179 : W := 0xf0000000000083410a04284a
def v1180 : W := 0xf0000000000289c12a000000
def v1181 : W := 0xfe3c000ffc0113f8f2003df
def v1182 : W := 0x3fffe3c0220800fefe85
def v1183 : W := 0xf0000000000026c8000109400
def v1184 : W := 0xf000000000000740405101405
def v1185 : W := 0xf0000000000025c8425000000
def v1186 : W := 0x300003c00f03c0000000000000
def v1187 : W := 0x300000c00300c0804002000802
def v1188 : W := 0x300000c00300c0440001000401
def v1189 : W := 0x30f003c000000081410a000000
def v1190 : W := 0x30f000000f0000824000042800
def v1191 : W := 0x30fc63c00fffc083618a04295a
def v1192 : W := 0x30f003f18fffc083410a86295a
def v1193 : W := 0x3f0003c0000000540405000000
def v1194 : W := 0x3f0000000f0000640000101400
def v1195 : W := 0x3f0f83c00fe3c0741e05301685
def v1196 : W := 0x3f0003fe0fe3c0740c05781685
def v1197 : W := 0x3ff003c00f03c0f7450f143c4f
def v1198 : W := 0x3ff003c00f03c2fdc52f101405
def v1199 : W := 0x3ff003c00f03c2efc10a14bc4a
def v1200 : W := 0x3ff003c00f03c2dfc52f04284a
def v1201 : W := 0x3ff003c00f03c2fec40514bc05
def v1202 : W := 0x100006001801c24002080820110
def v1203 : W := 0xc0001c00000003088030000000
def v1204 : W := 0xc000000070000308800000c000
def v1205 : W := 0xc0001c00700001000050014020
def v1206 : W := 0x100f00001800024824000862800
def v1207 : W := 0x100f06001801c00030108042048
def v1208 : W := 0x100f060318fffe483618a86295a
def v1209 : W := 0x100f0600000002481618a000000
def v1210 : W := 0x3ff003c00f0002ffc52f14bc00
def v1211 : W := 0x100f063018c9f2483618a86295a
def v1212 : W := 0x100f063318fffc003010886295a
def v1213 : W := 0x100fc63c18cffc003218a04215a
def v1214 : W := 0x100fc63c180ffe483618a86295a
def v1215 : W := 0x1c0000001f00025000000824000
def v1216 : W := 0x130f063c18f9fc083410a04284a
def v1217 : W := 0x130f063c18f1fe483618a86295a
def v1218 : W := 0x1c0007c00000025002090000000
def v1219 : W := 0x1c00ffc01f0fc25003ad0a343b0
def v1220 : W := 0x1c0007c3ff0fc250028d0eb43b0
def v1221 : W := 0x1c0f0000000002788c000000000
def v1222 : W := 0x1c0f0003fff0027aac000defc00
def v1223 : W := 0x1c0f07c01f000278be1ba86e800
def v1224 : W := 0x1c0f07c01f01c258361da87697a
def v1225 : W := 0x1fff07fc0000027dde5bf000000
def v1226 : W := 0x1c0f07c01f01c278ae0d087e930
def v1227 : W := 0x1c0f07c01f01c270ba1f887e178
def v1228 : W := 0x1c0f07c01f01c2789e1fa834130
def v1229 : W := 0x1c0f07c01f01c278be1fa05a068
def v1230 : W := 0x1c0f07c01f01c278bc16887e868
def v1231 : W := 0x1c0ffffc000002799f7bf000000
def v1232 : W := 0x1c0f07f01fc9f020b816805a068
def v1233 : W := 0x1fff00001ff0027eec00096fc00
def v1234 : W := 0x20003800e000018001a00680280
def v1235 : W := 0x20f00000e000018640000581400
def v1236 : W := 0x20f03800e000000300c04301204
def v1237 : W := 0x20f038000000018541605000000
def v1238 : W := 0x20f03803e0fe3d8741e05781685
def v1239 : W := 0x20f03830e0c8318741e05781685
def v1240 : W := 0x20f03833e0fe3c0300c04781685
def v1241 : W := 0x20f0f83ce0ce3c0301e05301285
def v1242 : W := 0x20f0f83ce00e3d8741e05781685
def v1243 : W := 0x23f0383ce0f83c0740c05301605
def v1244 : W := 0x23f0383ce0f03d8741e05781685
def v1245 : W := 0x2c0039c3ff0fc19001a50eb43b0
def v1246 : W := 0x2c0039c00000019001210000000
def v1247 : W := 0x2cf00000000001b4c8000000000
def v1248 : W := 0x2c00ffc0e70fc19003ad06943b0
def v1249 : W := 0x2c000000e700019000000484000
def v1250 : W := 0x2cf00003fff001b6e8000defc00
def v1251 : W := 0x2cf03800e70001b7c9e0578d685
def v1252 : W := 0x2cf039c0e00001b7c9e35781685
def v1253 : W := 0x2cf039c0e70001b6c9a5079d6a0
def v1254 : W := 0x2cf039c0e70001b5c9e756942a0
def v1255 : W := 0x2cf039c0e70001b389e7479d2a4
def v1256 : W := 0x2cf039c0e70001b7c9e75319224
def v1257 : W := 0x2cf039c0e70001b7c8c6479d624
def v1258 : W := 0x2cf039f0e7c8302388c64319224
def v1259 : W := 0x2cf0fffc000001b5db7bf000000
def v1260 : W := 0xf000000000028ac00004a800
def v1261 : W := 0xc000c000000003d003290000000
def v1262 : W := 0xc0000003000003d000000ca4000
def v1263 : W := 0xc000c003000e000000000000000
def v1264 : W := 0xc000c0030006024002080820110
def v1265 : W := 0xc000c0030006018001200480080
def v1266 : W := 0xc30000030030024804000820800
def v1267 : W := 0xc30000030030018440000480400
def v1268 : W := 0xc300c00f00360c0000000000000
def v1269 : W := 0xc300c00c0000024806082000000
def v1270 : W := 0xc300000300f0000000000000000
def v1271 : W := 0xc300c00c0000018441201000000
def v1272 : W := 0xc300c03c0000000000000000000
def v1273 : W := 0xd00000031800024000000820000
def v1274 : W := 0xd000c6000000024002080000000
def v1275 : W := 0xd000c603180fc3d003290ca4190
def v1276 : W := 0xd00fc63318cff24032188862158
def v1277 : W := 0xd00fc603180fc2483618a86295a
def v1278 : W := 0xd30f000318f003dc64000ce6c00
def v1279 : W := 0xd30f00000000024804000000000
def v1280 : W := 0xd30f003f18f03e483410a86284a
def v1281 : W := 0xd30f0003fff0024a24000defc00
def v1282 : W := 0xd30f063318f9f24834108862848
def v1283 : W := 0xd30f060318f1c2483618a86295a
def v1284 : W := 0xd30fc60f1837ce483618a86295a
def v1285 : W := 0xd30fc63c000003dc5739b000000
def v1286 : W := 0xd30fc63c1801c2483618a86295a
def v1287 : W := 0xd30fc63c00f03e483618a04284a
def v1288 : W := 0xd30fc63ff8fffe4a3698afe3fdf
def v1289 : W := 0xd30fc63f18f002483618a862800
def v1290 : W := 0xd30fc63f18ffffd83739ace69da
def v1291 : W := 0xd30fc63f18ffffcc7738bce2ddb
def v1292 : W := 0xd30fc63f18ffffdc7739b86295a
def v1293 : W := 0xd30fc63f18ffffdc7618ace6d5a
def v1294 : W := 0xd30fffff18fffe4837bdaa72bfa
def v1295 : W := 0xd30fc63ffffffe4a3618adefd5a
def v1296 : W := 0xd30fc63ffffffe48369caef6bfa
def v1297 : W := 0xd30ffffc00000249177bf000000
def v1298 : W := 0xd30ffe3f18fffe4937f8fa62bdf
def v1299 : W := 0xd3ff000318f0026eec00096bc00
def v1300 : W := 0xd30fffff18fffe49377bf86295a
def v1301 : W := 0xd3ffc63c0000026dde5af000000
def v1302 : W := 0xd30fc63c18c9f2483618a042048
def v1303 : W := 0xe0000003e000018000000480000
def v1304 : W := 0xdc00c7c31f0fc250020d0834130
def v1305 : W := 0xd3ffc63f18fffe6efe18a96bd5a
def v1306 : W := 0xd3ffc63f18fffe6dfe5af86295a
def v1307 : W := 0xdc00c7c31f07c3d0032d0cb41b0
def v1308 : W := 0xdf0f00031ff00278ac00086e800
def v1309 : W := 0xdf0f00031f3003fcec000ceec00
def v1310 : W := 0xdf0fc7fc000002789e1ba000000
def v1311 : W := 0xdf0fc7cc000003fcdf3bb000000
def v1312 : W := 0xdf0fc7ff1ffffe58361da87697a
def v1313 : W := 0xe000f803e00e03d003a90ea4390
def v1314 : W := 0xe000f8000000018001200000000
def v1315 : W := 0xe000f83fe00e3d8101e05680285
def v1316 : W := 0xe000f803ff0fc18001a40eb43b0
def v1317 : W := 0xe000f803e0fe3d8201a00781685
def v1318 : W := 0xe0f0f803e00e018741e05781685
def v1319 : W := 0xe000ffc3e00fc18003ad06903b0
def v1320 : W := 0xe3f03833e0f8318740c04781604
def v1321 : W := 0xe3f000000000018440000000000
def v1322 : W := 0xe3f00003fff0018660000defc00
def v1323 : W := 0xe3f00003e0fe3d8640800781685
def v1324 : W := 0xe3f00003e0f003de44000da5c00
def v1325 : W := 0xe3f03803e0f0018741e05781685
def v1326 : W := 0xe3f0003fe0f03d8740405581405
def v1327 : W := 0xe3f0f80fe0360d8741e05781685
def v1328 : W := 0xe3f0f803e0fe018641a00781680
def v1329 : W := 0xe3f0f83c000003dd47697000000
def v1330 : W := 0xe0f0f833e0ce318301e04781284
def v1331 : W := 0xe3f0f83ce000018741e05781685
def v1332 : W := 0xe3f0f83c00f03d8741605101405
def v1333 : W := 0xe3f0f83ce0c8318741e05301204
def v1334 : W := 0xe3f0f83fe0f0018741605581400
def v1335 : W := 0xe3f0f83fe00e018541e05680280
def v1336 : W := 0xe3f0f83ffffe3d8761e05fefe85
def v1337 : W := 0xe3f0f83fe0fe3fdf45e05fa5e85
def v1338 : W := 0xe3f0f83fe0fe3fd743e95fa5795
def v1339 : W := 0xe3f0f83fe0fe3fcf47e87fa1f97
def v1340 : W := 0xe3f0f83ff8fffd8761e05fe3fdf
def v1341 : W := 0xe3f0f83fe0fe3fdf47e97781685
def v1342 : W := 0xe3f0fe3fe0fffd8753f8f7817df
def v1343 : W := 0xe3f0f83ffffffd8741e45fb57b5
def v1344 : W := 0xe3f0ffffe0fe3d8753fbf781685
def v1345 : W := 0xe3f0fffc00000185537bf000000
def v1346 : W := 0xeff0f9cc000003fdcf6b7000000
def v1347 : W := 0xe3fff83fe0fe3dafede057cbe85
def v1348 : W := 0xe3fff83fe0fe3d8f75f0f7c3ecf
def v1349 : W := 0xe3ff0003e0f001aeec0005cbc00
def v1350 : W := 0xe3fff83c000001addd72f000000
def v1351 : W := 0xe3fff83fe0fe3dafddf2f781685
def v1352 : W := 0xeff00003e73003fecc000dadc00
def v1353 : W := 0xec00f9c3e70603d003ad0eb43b0
def v1354 : W := 0xeff0f83fe7fe3db7c9e0578d685
def v1355 : W := 0xeff00003e7f001b6c800058d400
def v1356 : W := 0xf30ffe3ff8ffffc837b8aee2bda
def v1357 : W := 0xeff0f9ffe0fe3db7c9e35781685
def v1358 : W := 0xeff0f9fc000001b5c9635000000
def v1359 : W := 0xf000fe03f80fc3c003a80ea0390
def v1360 : W := 0xf3ff0003f8f003ce64000de3c00
def v1361 : W := 0xf3f0fe3ff8ffffc743e85fa1795
def v1362 : W := 0xf3fffe3c000003cd5778f000000
def v1363 : W := 0xf3fff83ff8fe3fcf65e05fe3e85
def v1364 : W := 0xe3f0ffffe0fffd8743ed57917b5
def v1365 : W := 0xe3f0f83c000e3d8541e05200285
def v1366 : W := 0xf3fffe3fe0fe3fcf57f8f781685
def v1367 : W := 0xfc000000000003d000000000000
def v1368 : W := 0xfc0039c3ff0003d001a50eb42a0
def v1369 : W := 0xfc0007c3ff01c3d0020d0cb4130
def v1370 : W := 0xfc00f803ff0e03d001a00ea4280
def v1371 : W := 0xfc00ffc01f01c3d0032d0834130
def v1372 : W := 0xfc00ffc0e70003d003ad06942a0
def v1373 : W := 0xfc00ffc3e00e03d003a90680280
def v1374 : W := 0xfc00ffc3ffffffd023ad0ef6bfa
def v1375 : W := 0xfc00ffc3ffffffd203ad0fb57b5
def v1376 : W := 0xfcf0ffc3ff0fc3d743ed5fb57b5
def v1377 : W := 0xfc0fffc3ff0fc3f0bbbf8efe3f8
def v1378 : W := 0xfc0f0003ff0003f8ac000cee800
def v1379 : W := 0xfc00ffffff0fffd013bdaeb43fa
def v1380 : W := 0xfc00ffffff0fffd103ed5eb43b5
def v1381 : W := 0xfc0fffc3ff0fc3d837bdaef6bfa
def v1382 : W := 0xfc0fffc0000003f89f3ba000000
def v1383 : W := 0xfc0ffff3ffcff3d033bd8ef63f8
def v1384 : W := 0xfc0fffc3ff0fc3f8afad0efebb0
def v1385 : W := 0xfc0fffc3ff0fc3f89fbfaeb43b0
def v1386 : W := 0xfcf0ffc0000003f5cb6b5000000
def v1387 : W := 0xfcf00003ff0003f6c8000dad400
def v1388 : W := 0xfcf0ffc3ff0fc3f6cbad0fbd7b0
def v1389 : W := 0xfcf0ffc3ff0fc3f5cbef5eb43b0
def v1390 : W := 0xfcf0ffc3ff0fc3f38bef4fbd3b4
def v1391 : W := 0xfcf0fff3ffcff3d303ed4fb53b4
def v1392 : W := 0xff0f0003fff003d824000ce6800
def v1393 : W := 0xff0ffffc000003d81739a000000
def v1394 : W := 0xff0fffc3ffffc3d827ad0ef6bb0
def v1395 : W := 0xff0fc63fffffffd83618ace695a
def v1396 : W := 0xff0fffffff0fc3d817bdaeb43b0
def v1397 : W := 0xff0fffff18ffffd83739a86295a
def v1398 : W := 0xfff0f83ffffe3fd741e05fa5685
def v1399 : W := 0xfff00003fff003d640000da5400
def v1400 : W := 0xfff0fffc000003d543695000000
def v1401 : W := 0xfff0ffc3ffffc3d643ad0fb57b0
def v1402 : W := 0xfff0ffffff0fc3d543ed5eb43b0
def v1403 : W := 0xffff000000f003feec00014bc00
def v1404 : W := 0xffff00001f0003fcec00086e800
def v1405 : W := 0xffff0003e0f003fecc000581400
def v1406 : W := 0xffff000318f003fcec000862800
def v1407 : W := 0xffff003ffff03fffec405defc05
def v1408 : W := 0xffff0003fffe3ffeec800fefe85
def v1409 : W := 0xffff003c000003fddc52f000000
def v1410 : W := 0xffff003ffff03ffefc10adefc4a
def v1411 : W := 0xffff003ffff003fffc52fdefc00
def v1412 : W := 0xffff07c3fff1c3fefc168dffc68
def v1413 : W := 0xffff07c0000003fcde1ba000000
def v1414 : W := 0xffff0633fff9f3fefc108defc48
def v1415 : W := 0xffff07c3fff1c3feee0d0dffd30
def v1416 : W := 0xffff07c3fff003fefe1badefc00
def v1417 : W := 0xffff3833fff833ffecc04fefe04
def v1418 : W := 0xffff3803fff003ffede05fefe85
def v1419 : W := 0xffff39c3fff003feeda50fffea0
def v1420 : W := 0xffffc63f18fffffcfe18a86295a
def v1421 : W := 0xffffc63c000003fcde18a000000
def v1422 : W := 0xffffc63ffff003fefe18adefc00
def v1423 : W := 0xfffff83c000003fdcd605000000
def v1424 : W := 0xfffff803fffe03feeda00fefe80
def v1425 : W := 0xfffffe3ffffffffffff8ffeffdf
def v1426 : W := 0xfffff83ffff003ffed605defc00
def v1427 : W := 0xfffffff3fffff3ffffffcfffffc
def v1428 : W := 0xfffffffc000e3ffddffbf200285
def v1429 : W := 0xfffff83fe0fe3fffcde05781685
def v1430 : W := 0xffff39c3fff003ffecc64fffe24
def v1431 : W := 0xfffffffc1f01c3fdff7ff05a068
def v1432 : W := 0xfffffffc18c9f3fdff7bf042048
def v1433 : W := 0xfffffffc00f03fffdf7bf101405
def v1434 : W := 0xfffffffc00f03ffdff7bf04284a
def v1435 : W := 0xfffffffc1f01c3fddf7ff834130
def v1436 : W := 0xfffffffc1f0003fdff7bf86e800
def v1437 : W := 0xfffffffce70003fddffff6942a0
def v1438 : W := 0xfffffffce0c833ffdffbf301204
def v1439 : W := 0xfffffffce00003ffdffbf781685
def v1440 : W := 0xfffffffce70003ffdffff319224
def v1441 : W := 0xffffffff18f003fdff7bf862800
def v1442 : W := 0xffffffffffffc3fffffffffffb0
def v1443 : W := 0xffffffffe00e03fddffbf680280
def v1444 : W := 0xffffffffe0f003ffdf7bf581400
def v1445 : W := 0xfffffffff8fffffffffbffe3fdf
def v1446 : W := 0xffffffffffcff3ffffffffff3fc
def v1447 : W := 0xfffffffffffe3ffffffbffefe85
def v1448 : W := 0xfffffffffff9f3ffffffffffe6c
def v1449 : W := 0xfffffffffffffff7fbffdfff7fd
def v1450 : W := 0xffffffffffffffeffffefffbfff
def v1451 : W := 0xffffffffffffffdf77fdfff7fff
def v1452 : W := 0xfffffffffffffffeffbdafffffa
def v1453 : W := 0xfffffffffffffffdfffffef6bfa
def v1454 : W := 0xfffffffffffffffbbfffefffbfe
def v1455 : W := 0xffffffffffffffffefed5ffffb5
def v1456 : W := 0xffffffffffffffffdfffffb57b5
def v1457 : W := 0xfffffffffffffffffffffb7bb7e
def v1458 : W := 0xfffffffffffffffffedeeffff7e
def v1459 : W := 0xfffffffffffffffffffff7db6ed
def v1460 : W := 0xfffffffffffffffffdf6dfffeed
def v1461 : W := 0xfffffffc00f003ffff7bf14bc00
def v1462 : W := 0xfff0ffffe0fe3fd743e95781685

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 108, Nat.testBit (3941132992 * 2 ^ 32 + 3938502848) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v6,v1,v7,v4] (.node [v8,v6,v9,v4] (.node [v10,v6,v11,v2] (.node [v12,v6,v9,v1] (.node [v13,v6,v11,v1] .nil .nil) .nil) (.node [v8,v6,v11,v5] (.node [v14,v6,v9,v2] .nil .nil) .nil)) (.node [v6,v15,v1,v2] (.node [v6,v16,v1,v2] (.node [v6,v17,v1,v2] .nil .nil) .nil) (.node [v6,v18,v1,v2] .nil .nil))) (.node [v11,v2,v19,v5] (.node [v6,v2,v20,v4] (.node [v6,v2,v21,v5] (.node [v6,v1,v22,v5] .nil .nil) .nil) (.node [v11,v1,v23,v5] (.node [v11,v24,v1,v2] .nil .nil) .nil)) (.node [v9,v1,v23,v4] (.node [v9,v25,v1,v2] (.node [v26,v1,v2,v27] .nil .nil) .nil) (.node [v9,v2,v19,v4] .nil .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4llll : BinaryTree (List W) := (.node [v28,v29,v1,v2,v3] (.node [v28,v30,v0,v2,v4] (.node [v31,v32,v1,v2,v33] (.node [v34,v6,v35,v1,v2] (.node [v36,v11,v37,v1,v2] (.node [v38,v39,v0,v1,v2] .nil .nil) .nil) (.node [v31,v6,v11,v1,v2] .nil .nil)) (.node [v28,v40,v0,v1,v4] (.node [v28,v12,v0,v1,v3] (.node [v28,v39,v0,v1,v2] .nil .nil) .nil) (.node [v28,v14,v0,v2,v3] .nil .nil))) (.node [v28,v6,v41,v1,v2] (.node [v28,v6,v11,v1,v2] (.node [v28,v6,v11,v42,v1] (.node [v28,v8,v0,v3,v4] .nil .nil) .nil) (.node [v28,v6,v11,v1,v43] .nil .nil)) (.node [v28,v44,v41,v1,v2] (.node [v28,v44,v11,v1,v2] (.node [v28,v6,v1,v2,v45] .nil .nil) .nil) (.node [v28,v11,v1,v2,v46] .nil .nil)))) (.node [v47,v6,v11,v1,v2] (.node [v28,v2,v48,v3,v4] (.node [v28,v49,v1,v2,v3] (.node [v28,v50,v1,v2,v4] (.node [v28,v32,v1,v2,v33] .nil .nil) .nil) (.node [v28,v1,v51,v3,v4] .nil .nil)) (.node [v52,v53,v11,v1,v2] (.node [v54,v55,v6,v11,v1] (.node [v56,v57,v6,v11,v2] .nil .nil) .nil) (.node [v58,v6,v11,v1,v2] .nil .nil))) (.node [v59,v6,v11,v1,v2] (.node [v60,v6,v61,v1,v2] (.node [v47,v50,v1,v2,v4] (.node [v47,v6,v1,v2,v45] .nil .nil) .nil) (.node [v60,v6,v35,v1,v2] .nil .nil)) (.node [v62,v11,v1,v2,v46] (.node [v62,v6,v11,v1,v2] .nil .nil) (.node [v62,v49,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llll : everyKey (rowOK 3 tree_3) tree_4llll = true := by decide +kernel
def tree_4lllr : BinaryTree (List W) := (.node [v63,v6,v9,v1,v2] (.node [v64,v6,v9,v1,v2] (.node [v65,v6,v11,v1,v2] (.node [v66,v6,v11,v1,v2] (.node [v67,v32,v1,v2,v33] (.node [v67,v6,v11,v1,v2] .nil .nil) .nil) (.node [v66,v1,v51,v3,v4] .nil .nil)) (.node [v68,v9,v69,v1,v2] (.node [v70,v71,v0,v1,v2] (.node [v65,v2,v48,v3,v4] .nil .nil) .nil) (.node [v72,v6,v73,v1,v2] .nil .nil))) (.node [v63,v10,v0,v2,v3] (.node [v63,v13,v0,v1,v3] (.node [v63,v71,v0,v1,v2] (.node [v64,v74,v1,v2,v75] .nil .nil) .nil) (.node [v63,v40,v0,v1,v5] .nil .nil)) (.node [v63,v8,v0,v3,v5] (.node [v63,v30,v0,v2,v5] .nil .nil) (.node [v63,v6,v9,v42,v1] .nil .nil)))) (.node [v63,v76,v1,v2,v3] (.node [v63,v77,v78,v1,v2] (.node [v63,v6,v1,v2,v79] (.node [v63,v6,v78,v1,v2] (.node [v63,v6,v9,v1,v43] .nil .nil) .nil) (.node [v63,v77,v9,v1,v2] .nil .nil)) (.node [v63,v74,v1,v2,v75] (.node [v63,v80,v1,v2,v3] (.node [v63,v9,v1,v2,v81] .nil .nil) .nil) (.node [v63,v50,v1,v2,v5] .nil .nil))) (.node [v82,v0,v1,v2,v3] (.node [v83,v0,v1,v2,v3] (.node [v63,v2,v48,v3,v5] (.node [v63,v1,v51,v3,v5] .nil .nil) .nil) (.node [v84,v85,v1,v2,v3] .nil .nil)) (.node [v86,v87,v6,v9,v1] (.node [v88,v89,v6,v9,v2] .nil .nil) (.node [v90,v91,v9,v1,v2] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lllr : everyKey (rowOK 3 tree_3) tree_4lllr = true := by decide +kernel
def tree_4lll : BinaryTree (List W) := .node [v67,v39,v0,v1,v2] tree_4llll tree_4lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by
  change (_ && everyKey _ tree_4llll && everyKey _ tree_4lllr) = true
  rw [ok_tree_4llll, ok_tree_4lllr]
  decide +kernel
def tree_4llrl : BinaryTree (List W) := (.node [v92,v6,v0,v1,v2] (.node [v93,v71,v0,v1,v2] (.node [v94,v6,v73,v1,v2] (.node [v95,v50,v1,v2,v5] (.node [v95,v6,v1,v2,v79] (.node [v95,v6,v9,v1,v2] .nil .nil) .nil) (.node [v94,v6,v96,v1,v2] .nil .nil)) (.node [v97,v9,v1,v2,v81] (.node [v97,v6,v9,v1,v2] (.node [v98,v6,v9,v1,v2] .nil .nil) .nil) (.node [v97,v76,v1,v2,v3] .nil .nil))) (.node [v99,v6,v9,v1,v2] (.node [v100,v6,v9,v1,v2] (.node [v93,v74,v1,v2,v75] (.node [v93,v6,v9,v1,v2] .nil .nil) .nil) (.node [v100,v1,v51,v3,v5] .nil .nil)) (.node [v101,v0,v1,v2,v3] (.node [v99,v2,v48,v3,v5] .nil .nil) (.node [v92,v102,v0,v1,v2] .nil .nil)))) (.node [v102,v49,v1,v2,v5] (.node [v102,v13,v0,v1,v4] (.node [v103,v6,v1,v2,v5] (.node [v104,v0,v1,v2,v3] (.node [v92,v0,v1,v2,v3] .nil .nil) .nil) (.node [v105,v6,v1,v2,v5] .nil .nil)) (.node [v102,v14,v0,v2,v5] (.node [v102,v10,v0,v2,v4] (.node [v102,v12,v0,v1,v5] .nil .nil) .nil) (.node [v102,v8,v0,v4,v5] .nil .nil))) (.node [v106,v0,v1,v2,v4] (.node [v102,v2,v48,v4,v5] (.node [v102,v1,v51,v4,v5] (.node [v102,v76,v1,v2,v4] .nil .nil) .nil) (.node [v106,v74,v1,v2,v4] .nil .nil)) (.node [v107,v0,v1,v2,v4] (.node [v108,v74,v1,v2,v4] .nil .nil) (.node [v109,v32,v1,v2,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llrl : everyKey (rowOK 3 tree_3) tree_4llrl = true := by decide +kernel
def tree_4llrr : BinaryTree (List W) := (.node [v71,v110,v1,v2,v4] (.node [v111,v76,v1,v2,v4] (.node [v112,v71,v0,v1,v2] (.node [v113,v0,v1,v2,v5] (.node [v114,v32,v1,v2,v5] (.node [v115,v6,v1,v2,v4] .nil .nil) .nil) (.node [v116,v6,v1,v2,v4] .nil .nil)) (.node [v117,v74,v1,v2,v75] (.node [v117,v6,v9,v1,v2] (.node [v117,v71,v0,v1,v2] .nil .nil) .nil) (.node [v118,v49,v1,v2,v5] .nil .nil))) (.node [v71,v74,v1,v2,v4] (.node [v119,v0,v1,v2,v4] (.node [v120,v2,v48,v4,v5] (.node [v121,v1,v51,v4,v5] .nil .nil) .nil) (.node [v71,v11,v0,v1,v2] .nil .nil)) (.node [v71,v0,v1,v2,v4] (.node [v71,v0,v1,v2,v122] .nil .nil) (.node [v71,v0,v1,v2,v123] .nil .nil)))) (.node [v124,v6,v11,v1,v2] (.node [v39,v9,v0,v1,v2] (.node [v39,v124,v0,v1,v2] (.node [v125,v39,v0,v1,v2] (.node [v126,v0,v1,v2,v5] .nil .nil) .nil) (.node [v39,v32,v1,v2,v5] .nil .nil)) (.node [v39,v0,v1,v2,v127] (.node [v39,v0,v1,v2,v5] (.node [v39,v0,v1,v2,v128] .nil .nil) .nil) (.node [v39,v129,v1,v2,v5] .nil .nil))) (.node [v130,v131,v6,v11,v5] (.node [v132,v9,v2,v133,v4] (.node [v132,v11,v2,v133,v5] (.node [v124,v32,v1,v2,v33] .nil .nil) .nil) (.node [v134,v6,v2,v135,v5] .nil .nil)) (.node [v136,v6,v2,v4,v137] (.node [v130,v131,v6,v9,v4] .nil .nil) (.node [v138,v6,v139,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llrr : everyKey (rowOK 3 tree_3) tree_4llrr = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := .node [v109,v0,v1,v2,v5] tree_4llrl tree_4llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by
  change (_ && everyKey _ tree_4llrl && everyKey _ tree_4llrr) = true
  rw [ok_tree_4llrl, ok_tree_4llrr]
  decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v140,v6,v9,v1,v2] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrll : BinaryTree (List W) := (.node [v12,v9,v0,v1,v3] (.node [v141,v10,v0,v3,v4] (.node [v142,v14,v0,v3,v5] (.node [v143,v6,v144,v1,v5] (.node [v145,v9,v42,v1,v4] (.node [v145,v11,v42,v1,v5] .nil .nil) .nil) (.node [v146,v6,v11,v1,v5] .nil .nil)) (.node [v147,v6,v148,v1,v4] (.node [v142,v6,v9,v1,v4] (.node [v142,v6,v11,v1,v5] .nil .nil) .nil) (.node [v149,v6,v9,v1,v4] .nil .nil))) (.node [v150,v48,v3,v4,v5] (.node [v150,v6,v11,v1,v5] (.node [v141,v6,v9,v1,v4] (.node [v141,v6,v11,v1,v5] .nil .nil) .nil) (.node [v150,v6,v9,v1,v4] .nil .nil)) (.node [v13,v0,v1,v3,v4] (.node [v13,v11,v0,v1,v3] (.node [v13,v6,v0,v1,v4] .nil .nil) .nil) (.node [v12,v6,v0,v1,v5] .nil .nil)))) (.node [v151,v152,v153,v4,v5] (.node [v154,v11,v1,v43,v5] (.node [v40,v9,v0,v1,v4] (.node [v40,v11,v0,v1,v5] (.node [v12,v0,v1,v3,v5] .nil .nil) .nil) (.node [v40,v0,v1,v4,v5] .nil .nil)) (.node [v155,v6,v1,v4,v156] (.node [v157,v6,v1,v158,v5] (.node [v154,v9,v1,v43,v4] .nil .nil) .nil) (.node [v151,v6,v152,v4,v5] .nil .nil))) (.node [v159,v6,v160,v2,v5] (.node [v161,v9,v162,v2,v4] (.node [v161,v11,v1,v43,v5] (.node [v161,v11,v162,v2,v5] .nil .nil) .nil) (.node [v161,v9,v1,v43,v4] .nil .nil)) (.node [v163,v6,v11,v2,v5] (.node [v164,v6,v165,v2,v4] .nil .nil) (.node [v163,v6,v9,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrll : everyKey (rowOK 3 tree_3) tree_4lrll = true := by decide +kernel
def tree_4lrlr : BinaryTree (List W) := (.node [v30,v0,v166,v4,v5] (.node [v14,v0,v2,v3,v167] (.node [v10,v0,v2,v3,v4] (.node [v10,v0,v168,v3,v4] (.node [v10,v11,v0,v2,v3] (.node [v10,v6,v0,v2,v4] .nil .nil) .nil) (.node [v10,v0,v2,v3,v169] .nil .nil)) (.node [v14,v9,v0,v2,v3] (.node [v14,v6,v0,v2,v5] (.node [v10,v0,v2,v3,v170] .nil .nil) .nil) (.node [v14,v0,v171,v3,v5] .nil .nil))) (.node [v30,v172,v0,v2,v5] (.node [v173,v6,v1,v2,v5] (.node [v14,v0,v2,v3,v174] (.node [v14,v0,v2,v3,v5] .nil .nil) .nil) (.node [v175,v6,v1,v2,v4] .nil .nil)) (.node [v30,v11,v0,v2,v5] (.node [v30,v176,v0,v2,v4] .nil .nil) (.node [v30,v9,v0,v2,v4] .nil .nil)))) (.node [v8,v11,v0,v3,v5] (.node [v172,v6,v9,v1,v2] (.node [v30,v0,v2,v177,v5] (.node [v30,v0,v2,v4,v178] (.node [v30,v0,v2,v4,v5] .nil .nil) .nil) (.node [v30,v0,v179,v4,v5] .nil .nil)) (.node [v8,v6,v0,v4,v5] (.node [v8,v180,v0,v4,v5] (.node [v176,v6,v11,v1,v2] .nil .nil) .nil) (.node [v8,v181,v0,v3,v5] .nil .nil))) (.node [v8,v0,v3,v4,v182] (.node [v8,v9,v0,v3,v4] (.node [v8,v183,v3,v4,v5] (.node [v8,v184,v0,v3,v4] .nil .nil) .nil) (.node [v8,v0,v3,v4,v5] .nil .nil)) (.node [v8,v0,v185,v4,v5] (.node [v8,v0,v3,v186,v5] .nil .nil) (.node [v8,v3,v4,v5,v187] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrlr : everyKey (rowOK 3 tree_3) tree_4lrlr = true := by decide +kernel
def tree_4lrl : BinaryTree (List W) := .node [v163,v51,v3,v4,v5] tree_4lrll tree_4lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by
  change (_ && everyKey _ tree_4lrll && everyKey _ tree_4lrlr) = true
  rw [ok_tree_4lrll, ok_tree_4lrlr]
  decide +kernel
def tree_4lrrl : BinaryTree (List W) := (.node [v6,v181,v9,v1,v2] (.node [v188,v9,v1,v2,v4] (.node [v189,v74,v1,v2,v4] (.node [v190,v0,v1,v2,v5] (.node [v191,v9,v1,v2,v192] (.node [v191,v32,v1,v2,v5] .nil .nil) .nil) (.node [v189,v11,v1,v2,v193] .nil .nil)) (.node [v188,v11,v1,v2,v5] (.node [v188,v194,v1,v2,v5] (.node [v195,v0,v1,v2,v4] .nil .nil) .nil) (.node [v188,v196,v1,v2,v4] .nil .nil))) (.node [v6,v197,v9,v1,v2] (.node [v6,v198,v1,v2,v199] (.node [v6,v198,v1,v2,v200] (.node [v6,v198,v1,v2,v201] .nil .nil) .nil) (.node [v6,v202,v1,v2,v5] .nil .nil)) (.node [v6,v203,v1,v2,v5] (.node [v6,v203,v9,v1,v2] .nil .nil) (.node [v6,v194,v1,v2,v5] .nil .nil)))) (.node [v6,v11,v204,v1,v2] (.node [v6,v11,v9,v1,v2] (.node [v6,v11,v184,v1,v2] (.node [v6,v11,v205,v1,v2] (.node [v6,v11,v206,v1,v2] .nil .nil) .nil) (.node [v6,v11,v9,v42,v1] .nil .nil)) (.node [v6,v11,v207,v1,v2] (.node [v6,v11,v208,v1,v2] (.node [v6,v11,v9,v1,v43] .nil .nil) .nil) (.node [v6,v11,v78,v1,v2] .nil .nil))) (.node [v6,v11,v166,v1,v5] (.node [v6,v11,v209,v2,v5] (.node [v6,v11,v210,v2,v5] (.node [v6,v11,v211,v212,v5] .nil .nil) .nil) (.node [v6,v11,v42,v1,v5] .nil .nil)) (.node [v6,v11,v213,v1,v5] (.node [v6,v11,v214,v1,v5] .nil .nil) (.node [v6,v11,v215,v1,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrrl : everyKey (rowOK 3 tree_3) tree_4lrrl = true := by decide +kernel
def tree_4lrrr : BinaryTree (List W) := (.node [v6,v11,v1,v2,v216] (.node [v6,v11,v1,v139,v5] (.node [v6,v11,v1,v171,v5] (.node [v6,v11,v1,v217,v5] (.node [v6,v11,v152,v2,v5] (.node [v6,v11,v218,v2,v219] .nil .nil) .nil) (.node [v6,v11,v1,v220,v5] .nil .nil)) (.node [v6,v11,v1,v168,v5] (.node [v6,v11,v1,v221,v5] (.node [v6,v11,v1,v222,v223] .nil .nil) .nil) (.node [v6,v11,v1,v224,v5] .nil .nil))) (.node [v6,v11,v1,v2,v225] (.node [v6,v11,v1,v2,v79] (.node [v6,v11,v1,v2,v226] (.node [v6,v11,v1,v2,v227] .nil .nil) .nil) (.node [v6,v11,v1,v2,v167] .nil .nil)) (.node [v6,v11,v1,v2,v128] (.node [v6,v11,v1,v2,v228] .nil .nil) (.node [v6,v11,v1,v2,v229] .nil .nil)))) (.node [v6,v11,v1,v2,v182] (.node [v6,v11,v1,v2,v230] (.node [v6,v11,v1,v2,v231] (.node [v6,v11,v1,v2,v174] (.node [v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v6,v11,v1,v2,v232] .nil .nil)) (.node [v6,v11,v1,v2,v233] (.node [v6,v11,v1,v2,v234] (.node [v6,v11,v1,v2,v235] .nil .nil) .nil) (.node [v6,v11,v1,v2,v236] .nil .nil))) (.node [v6,v11,v1,v237,v5] (.node [v6,v11,v1,v238,v5] (.node [v6,v11,v1,v2,v127] (.node [v6,v11,v1,v2,v178] .nil .nil) .nil) (.node [v6,v11,v1,v239,v5] .nil .nil)) (.node [v6,v11,v1,v240,v5] (.node [v6,v11,v1,v179,v5] .nil .nil) (.node [v6,v11,v1,v241,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrrr : everyKey (rowOK 3 tree_3) tree_4lrrr = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := .node [v6,v11,v242,v1,v2] tree_4lrrl tree_4lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by
  change (_ && everyKey _ tree_4lrrl && everyKey _ tree_4lrrr) = true
  rw [ok_tree_4lrrl, ok_tree_4lrrr]
  decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v243,v6,v211,v4,v5] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v138,v139,v244,v4,v5] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rlll : BinaryTree (List W) := (.node [v6,v41,v1,v43,v5] (.node [v6,v245,v9,v1,v2] (.node [v6,v246,v1,v2,v5] (.node [v6,v11,v2,v247,v5] (.node [v6,v11,v2,v248,v5] (.node [v6,v11,v1,v43,v5] .nil .nil) .nil) (.node [v6,v249,v1,v2,v5] .nil .nil)) (.node [v6,v250,v9,v1,v2] (.node [v6,v251,v1,v2,v5] (.node [v6,v252,v1,v2,v5] .nil .nil) .nil) (.node [v6,v253,v1,v2,v5] .nil .nil))) (.node [v6,v254,v1,v2,v5] (.node [v6,v255,v1,v2,v5] (.node [v6,v256,v1,v2,v5] (.node [v6,v257,v1,v2,v5] .nil .nil) .nil) (.node [v6,v258,v1,v2,v5] .nil .nil)) (.node [v6,v41,v42,v1,v5] (.node [v6,v41,v9,v1,v2] (.node [v6,v259,v1,v2,v5] .nil .nil) .nil) (.node [v6,v41,v1,v2,v5] .nil .nil)))) (.node [v6,v9,v210,v2,v4] (.node [v6,v205,v1,v2,v4] (.node [v6,v260,v1,v2,v5] (.node [v6,v261,v1,v2,v5] (.node [v6,v262,v1,v2,v5] .nil .nil) .nil) (.node [v6,v263,v1,v2,v4] .nil .nil)) (.node [v6,v9,v264,v1,v2] (.node [v6,v29,v1,v2,v5] (.node [v6,v196,v1,v2,v4] .nil .nil) .nil) (.node [v6,v9,v211,v212,v4] .nil .nil))) (.node [v6,v9,v213,v1,v4] (.node [v6,v9,v166,v1,v4] (.node [v6,v9,v42,v1,v4] (.node [v6,v9,v209,v2,v4] .nil .nil) .nil) (.node [v6,v9,v214,v1,v4] .nil .nil)) (.node [v6,v9,v265,v1,v2] (.node [v6,v9,v215,v1,v4] .nil .nil) (.node [v6,v9,v266,v2,v267] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlll : everyKey (rowOK 3 tree_3) tree_4rlll = true := by decide +kernel
def tree_4rllr : BinaryTree (List W) := (.node [v6,v9,v1,v2,v170] (.node [v6,v9,v1,v2,v268] (.node [v6,v9,v1,v269,v4] (.node [v6,v9,v1,v171,v4] (.node [v6,v9,v1,v217,v4] (.node [v6,v9,v1,v270,v271] .nil .nil) .nil) (.node [v6,v9,v1,v221,v4] .nil .nil)) (.node [v6,v9,v1,v139,v4] (.node [v6,v9,v1,v224,v4] (.node [v6,v9,v1,v168,v4] .nil .nil) .nil) (.node [v6,v9,v1,v2,v272] .nil .nil))) (.node [v6,v9,v1,v2,v122] (.node [v6,v9,v1,v2,v273] (.node [v6,v9,v1,v2,v169] (.node [v6,v9,v1,v2,v45] .nil .nil) .nil) (.node [v6,v9,v1,v2,v274] .nil .nil)) (.node [v6,v9,v1,v2,v275] (.node [v6,v9,v1,v2,v276] .nil .nil) (.node [v6,v9,v1,v2,v4] .nil .nil)))) (.node [v6,v9,v1,v2,v123] (.node [v6,v9,v1,v2,v277] (.node [v6,v9,v1,v2,v278] (.node [v6,v9,v1,v2,v279] (.node [v6,v9,v1,v2,v280] .nil .nil) .nil) (.node [v6,v9,v1,v2,v281] .nil .nil)) (.node [v6,v9,v1,v2,v186] (.node [v6,v9,v1,v2,v282] (.node [v6,v9,v1,v2,v283] .nil .nil) .nil) (.node [v6,v9,v1,v2,v177] .nil .nil))) (.node [v6,v9,v1,v240,v4] (.node [v6,v9,v1,v237,v4] (.node [v6,v9,v1,v239,v4] (.node [v6,v9,v1,v238,v4] .nil .nil) .nil) (.node [v6,v9,v1,v179,v4] .nil .nil)) (.node [v6,v9,v1,v284,v4] (.node [v6,v9,v1,v241,v4] .nil .nil) (.node [v6,v9,v1,v43,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rllr : everyKey (rowOK 3 tree_3) tree_4rllr = true := by decide +kernel
def tree_4rll : BinaryTree (List W) := .node [v6,v9,v152,v2,v4] tree_4rlll tree_4rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by
  change (_ && everyKey _ tree_4rlll && everyKey _ tree_4rllr) = true
  rw [ok_tree_4rlll, ok_tree_4rllr]
  decide +kernel
def tree_4rlrl : BinaryTree (List W) := (.node [v6,v78,v1,v43,v4] (.node [v6,v285,v1,v2,v4] (.node [v6,v286,v1,v2,v4] (.node [v6,v287,v1,v2,v4] (.node [v6,v288,v1,v2,v4] (.node [v6,v9,v2,v247,v4] .nil .nil) .nil) (.node [v6,v289,v1,v2,v4] .nil .nil)) (.node [v6,v290,v1,v2,v4] (.node [v6,v291,v1,v2,v4] (.node [v6,v292,v1,v2,v4] .nil .nil) .nil) (.node [v6,v293,v1,v2,v4] .nil .nil))) (.node [v6,v294,v1,v2,v4] (.node [v6,v295,v1,v2,v4] (.node [v6,v85,v1,v2,v296] (.node [v6,v80,v1,v2,v4] .nil .nil) .nil) (.node [v6,v297,v1,v2,v4] .nil .nil)) (.node [v6,v78,v42,v1,v4] (.node [v6,v298,v1,v2,v4] .nil .nil) (.node [v6,v78,v1,v2,v4] .nil .nil)))) (.node [v6,v42,v1,v45,v5] (.node [v6,v299,v1,v2,v4] (.node [v6,v300,v1,v2,v4] (.node [v6,v301,v1,v2,v4] (.node [v6,v302,v1,v2,v4] .nil .nil) .nil) (.node [v6,v49,v1,v2,v5] .nil .nil)) (.node [v6,v303,v1,v2,v5] (.node [v6,v304,v1,v2,v5] (.node [v6,v76,v1,v2,v4] .nil .nil) .nil) (.node [v6,v305,v1,v2,v5] .nil .nil))) (.node [v6,v1,v2,v306,v5] (.node [v6,v1,v2,v307,v5] (.node [v6,v1,v51,v4,v5] (.node [v6,v42,v1,v79,v4] .nil .nil) .nil) (.node [v6,v1,v2,v268,v5] .nil .nil)) (.node [v6,v1,v2,v45,v79] (.node [v6,v1,v2,v308,v5] .nil .nil) (.node [v6,v1,v2,v45,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlrl : everyKey (rowOK 3 tree_3) tree_4rlrl = true := by decide +kernel
def tree_4rlrr : BinaryTree (List W) := (.node [v6,v2,v48,v4,v5] (.node [v6,v1,v2,v309,v4] (.node [v6,v1,v2,v226,v4] (.node [v6,v1,v2,v310,v5] (.node [v6,v1,v2,v311,v4] (.node [v6,v1,v2,v312,v4] .nil .nil) .nil) (.node [v6,v1,v2,v313,v5] .nil .nil)) (.node [v6,v1,v2,v314,v4] (.node [v6,v1,v2,v315,v4] (.node [v6,v1,v2,v316,v5] .nil .nil) .nil) (.node [v6,v1,v2,v79,v4] .nil .nil))) (.node [v6,v1,v2,v4,v317] (.node [v6,v1,v2,v318,v5] (.node [v6,v1,v2,v319,v4] (.node [v6,v1,v2,v320,v4] .nil .nil) .nil) (.node [v6,v1,v2,v4,v321] .nil .nil)) (.node [v6,v1,v45,v43,v5] (.node [v6,v1,v2,v322,v5] .nil .nil) (.node [v6,v1,v79,v43,v4] .nil .nil)))) (.node [v53,v323,v1,v2,v4] (.node [v324,v11,v9,v1,v2] (.node [v325,v11,v1,v2,v5] (.node [v326,v9,v1,v2,v4] (.node [v327,v11,v1,v2,v5] .nil .nil) .nil) (.node [v328,v9,v1,v2,v4] .nil .nil)) (.node [v329,v9,v1,v2,v4] (.node [v330,v11,v1,v2,v5] (.node [v324,v2,v48,v4,v5] .nil .nil) .nil) (.node [v331,v1,v51,v4,v5] .nil .nil))) (.node [v332,v11,v1,v2,v5] (.node [v44,v76,v1,v2,v4] (.node [v333,v11,v1,v2,v5] (.node [v334,v11,v1,v2,v5] .nil .nil) .nil) (.node [v91,v335,v1,v2,v5] .nil .nil)) (.node [v336,v9,v1,v2,v4] (.node [v332,v9,v1,v2,v4] .nil .nil) (.node [v337,v9,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlrr : everyKey (rowOK 3 tree_3) tree_4rlrr = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := .node [v6,v1,v2,v338,v5] tree_4rlrl tree_4rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by
  change (_ && everyKey _ tree_4rlrl && everyKey _ tree_4rlrr) = true
  rw [ok_tree_4rlrl, ok_tree_4rlrr]
  decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v6,v9,v2,v248,v4] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrll : BinaryTree (List W) := (.node [v11,v1,v2,v46,v228] (.node [v11,v285,v1,v2,v3] (.node [v11,v9,v1,v2,v46] (.node [v203,v74,v1,v2,v75] (.node [v17,v0,v1,v2,v3] (.node [v339,v152,v3,v4,v5] .nil .nil) .nil) (.node [v11,v9,v152,v2,v3] .nil .nil)) (.node [v11,v9,v1,v3,v43] (.node [v11,v9,v1,v2,v153] (.node [v11,v9,v1,v2,v81] .nil .nil) .nil) (.node [v11,v290,v1,v2,v3] .nil .nil))) (.node [v11,v1,v51,v3,v5] (.node [v11,v76,v1,v2,v3] (.node [v11,v50,v1,v2,v5] (.node [v11,v74,v1,v2,v75] .nil .nil) .nil) (.node [v11,v42,v1,v43,v5] .nil .nil)) (.node [v11,v1,v2,v340,v5] (.node [v11,v1,v2,v341,v5] .nil .nil) (.node [v11,v1,v2,v342,v5] .nil .nil)))) (.node [v61,v96,v1,v2,v3] (.node [v11,v1,v133,v43,v5] (.node [v11,v1,v2,v343,v5] (.node [v11,v1,v2,v344,v5] (.node [v11,v1,v2,v46,v5] .nil .nil) .nil) (.node [v11,v1,v2,v345,v5] .nil .nil)) (.node [v245,v1,v51,v3,v5] (.node [v250,v2,v48,v3,v5] (.node [v11,v2,v48,v3,v5] .nil .nil) .nil) (.node [v256,v9,v1,v2,v3] .nil .nil))) (.node [v26,v1,v2,v75,v4] (.node [v205,v32,v1,v2,v33] (.node [v260,v9,v1,v2,v3] (.node [v41,v76,v1,v2,v3] .nil .nil) .nil) (.node [v26,v1,v2,v33,v5] .nil .nil)) (.node [v346,v1,v2,v3,v5] (.node [v26,v1,v2,v3,v199] .nil .nil) (.node [v32,v9,v1,v2,v33] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrll : everyKey (rowOK 3 tree_3) tree_4rrll = true := by decide +kernel
def tree_4rrlr : BinaryTree (List W) := (.node [v9,v1,v2,v345,v4] (.node [v9,v42,v1,v43,v4] (.node [v32,v1,v2,v27,v5] (.node [v32,v1,v2,v347,v5] (.node [v32,v1,v2,v33,v127] (.node [v32,v1,v2,v33,v5] .nil .nil) .nil) (.node [v32,v1,v2,v348,v5] .nil .nil)) (.node [v9,v50,v1,v2,v4] (.node [v32,v1,v2,v349,v5] (.node [v32,v1,v2,v3,v127] .nil .nil) .nil) (.node [v9,v49,v1,v2,v3] .nil .nil))) (.node [v9,v1,v2,v81,v274] (.node [v9,v1,v2,v350,v4] (.node [v9,v1,v2,v341,v4] (.node [v9,v1,v51,v3,v4] .nil .nil) .nil) (.node [v9,v1,v2,v351,v4] .nil .nil)) (.node [v9,v1,v2,v344,v4] (.node [v9,v1,v2,v81,v4] .nil .nil) (.node [v9,v1,v2,v352,v4] .nil .nil)))) (.node [v74,v1,v2,v353,v4] (.node [v354,v1,v2,v3,v4] (.node [v208,v2,v48,v3,v4] (.node [v9,v2,v48,v3,v4] (.node [v9,v1,v133,v43,v4] .nil .nil) .nil) (.node [v207,v1,v51,v3,v4] .nil .nil)) (.node [v74,v1,v2,v75,v123] (.node [v74,v1,v2,v75,v4] (.node [v74,v1,v2,v75,v122] .nil .nil) .nil) (.node [v74,v1,v2,v355,v4] .nil .nil))) (.node [v0,v356,v1,v2,v4] (.node [v74,v1,v2,v357,v4] (.node [v74,v1,v2,v3,v123] (.node [v74,v1,v2,v27,v4] .nil .nil) .nil) (.node [v358,v1,v2,v3,v296] .nil .nil)) (.node [v0,v16,v1,v2,v3] (.node [v0,v359,v1,v2,v5] .nil .nil) (.node [v0,v15,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrlr : everyKey (rowOK 3 tree_3) tree_4rrlr = true := by decide +kernel
def tree_4rrl : BinaryTree (List W) := .node [v32,v1,v2,v33,v128] tree_4rrll tree_4rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by
  change (_ && everyKey _ tree_4rrll && everyKey _ tree_4rrlr) = true
  rw [ok_tree_4rrll, ok_tree_4rrlr]
  decide +kernel
def tree_4rrrl : BinaryTree (List W) := (.node [v0,v1,v2,v360,v296] (.node [v0,v1,v361,v3,v5] (.node [v0,v362,v3,v4,v5] (.node [v0,v363,v1,v2,v4] (.node [v0,v24,v1,v2,v4] (.node [v0,v25,v1,v2,v5] .nil .nil) .nil) (.node [v0,v364,v1,v2,v5] .nil .nil)) (.node [v0,v1,v23,v4,v5] (.node [v0,v1,v22,v3,v5] (.node [v0,v1,v7,v3,v4] .nil .nil) .nil) (.node [v0,v1,v365,v4,v5] .nil .nil))) (.node [v0,v1,v2,v366,v4] (.node [v0,v1,v2,v367,v5] (.node [v0,v1,v2,v368,v5] (.node [v0,v1,v369,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v348,v128] .nil .nil)) (.node [v0,v1,v2,v353,v122] (.node [v0,v1,v2,v370,v4] .nil .nil) (.node [v0,v1,v2,v27,v371] .nil .nil)))) (.node [v0,v372,v2,v3,v5] (.node [v0,v1,v2,v3,v373] (.node [v0,v1,v2,v3,v374] (.node [v0,v1,v2,v3,v375] (.node [v0,v1,v2,v3,v376] .nil .nil) .nil) (.node [v0,v1,v2,v3,v377] .nil .nil)) (.node [v0,v1,v2,v378,v4] (.node [v0,v1,v2,v379,v5] (.node [v0,v1,v2,v3,v380] .nil .nil) .nil) (.node [v0,v381,v2,v3,v4] .nil .nil))) (.node [v382,v1,v2,v3,v4] (.node [v0,v2,v21,v3,v5] (.node [v0,v2,v19,v4,v5] (.node [v0,v383,v2,v4,v5] .nil .nil) .nil) (.node [v0,v2,v20,v3,v4] .nil .nil)) (.node [v78,v49,v1,v2,v3] (.node [v384,v1,v2,v3,v5] .nil .nil) (.node [v385,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrrl : everyKey (rowOK 3 tree_3) tree_4rrrl = true := by decide +kernel
def tree_4rrrr : BinaryTree (List W) := (.node [v76,v1,v2,v386,v4] (.node [v49,v1,v2,v46,v5] (.node [v50,v1,v2,v79,v4] (.node [v50,v42,v1,v4,v5] (.node [v204,v50,v1,v2,v4] (.node [v264,v50,v1,v2,v5] .nil .nil) .nil) (.node [v50,v1,v2,v45,v5] .nil .nil)) (.node [v50,v1,v2,v278,v5] (.node [v50,v1,v2,v4,v230] (.node [v50,v1,v2,v4,v5] .nil .nil) .nil) (.node [v50,v1,v43,v4,v5] .nil .nil))) (.node [v76,v1,v2,v81,v4] (.node [v49,v1,v2,v3,v235] (.node [v49,v1,v2,v3,v5] (.node [v49,v1,v2,v3,v228] .nil .nil) .nil) (.node [v49,v1,v2,v387,v5] .nil .nil)) (.node [v76,v1,v2,v3,v4] (.node [v76,v1,v2,v3,v274] .nil .nil) (.node [v76,v1,v2,v3,v281] .nil .nil)))) (.node [v1,v2,v344,v4,v321] (.node [v1,v51,v3,v4,v5] (.node [v1,v51,v3,v276,v5] (.node [v1,v51,v153,v4,v5] (.node [v152,v51,v3,v4,v5] .nil .nil) .nil) (.node [v1,v51,v3,v4,v229] .nil .nil)) (.node [v1,v51,v388,v4,v5] (.node [v1,v51,v3,v277,v5] (.node [v1,v51,v3,v4,v234] .nil .nil) .nil) (.node [v1,v2,v344,v318,v5] .nil .nil))) (.node [v2,v48,v3,v4,v5] (.node [v2,v48,v3,v275,v5] (.node [v2,v48,v244,v4,v5] (.node [v139,v48,v3,v4,v5] .nil .nil) .nil) (.node [v2,v48,v3,v4,v216] .nil .nil)) (.node [v2,v48,v3,v283,v5] (.node [v2,v48,v3,v4,v233] .nil .nil) (.node [v2,v48,v389,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrrr : everyKey (rowOK 3 tree_3) tree_4rrrr = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := .node [v390,v1,v2,v4,v5] tree_4rrrl tree_4rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by
  change (_ && everyKey _ tree_4rrrl && everyKey _ tree_4rrrr) = true
  rw [ok_tree_4rrrl, ok_tree_4rrrr]
  decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v0,v18,v1,v2,v3] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v77,v49,v1,v2,v5] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v6,v11,v1,v284,v5] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5llllll : BinaryTree (List W) := (.node [v36,v6,v9,v1,v2,v4] (.node [v391,v0,v1,v2,v3,v4] (.node [v392,v0,v1,v2,v3,v393] (.node [v392,v0,v1,v2,v3,v296] (.node [v394,v6,v9,v1,v2,v4] (.node [v394,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v392,v0,v1,v2,v3,v395] .nil .nil)) (.node [v396,v0,v1,v2,v355,v4] (.node [v396,v0,v1,v2,v75,v4] (.node [v397,v0,v1,v2,v3,v296] .nil .nil) .nil) (.node [v396,v0,v1,v2,v357,v4] .nil .nil))) (.node [v398,v0,v1,v2,v3,v4] (.node [v399,v0,v1,v400,v3,v4] (.node [v401,v0,v1,v402,v3,v4] (.node [v403,v0,v404,v2,v3,v4] .nil .nil) .nil) (.node [v405,v0,v406,v2,v3,v4] .nil .nil)) (.node [v36,v407,v0,v1,v2,v4] (.node [v408,v0,v1,v2,v3,v4] (.node [v408,v183,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v6,v11,v1,v2,v5] .nil .nil)))) (.node [v31,v32,v1,v2,v3,v4] (.node [v34,v94,v0,v1,v2,v3] (.node [v36,v0,v37,v1,v2,v4] (.node [v36,v74,v1,v2,v3,v4] (.node [v36,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v0,v1,v2,v409,v4] .nil .nil)) (.node [v34,v0,v1,v2,v3,v410] (.node [v34,v0,v35,v1,v2,v3] (.node [v34,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v411,v0,v1,v2,v3,v4] .nil .nil))) (.node [v28,v63,v9,v1,v2,v3] (.node [v28,v63,v6,v0,v1,v2] (.node [v28,v63,v102,v0,v1,v2] (.node [v31,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v63,v11,v1,v2,v3] .nil .nil)) (.node [v28,v63,v412,v1,v2,v3] (.node [v28,v63,v413,v1,v2,v3] (.node [v28,v63,v0,v1,v2,v3] .nil .nil) .nil) (.node [v28,v88,v89,v0,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllll : everyKey (rowOK 4 tree_4) tree_5llllll = true := by decide +kernel
def tree_5lllllr : BinaryTree (List W) := (.node [v28,v120,v0,v1,v2,v4] (.node [v28,v102,v0,v1,v2,v4] (.node [v28,v100,v0,v1,v2,v3] (.node [v28,v97,v0,v1,v2,v3] (.node [v28,v95,v0,v1,v2,v3] (.node [v28,v90,v414,v0,v1,v2] .nil .nil) .nil) (.node [v28,v93,v0,v1,v2,v3] .nil .nil)) (.node [v28,v102,v11,v0,v1,v2] (.node [v28,v102,v6,v1,v2,v4] (.node [v28,v99,v0,v1,v2,v3] .nil .nil) .nil) (.node [v28,v102,v9,v1,v2,v4] .nil .nil))) (.node [v28,v415,v0,v1,v2,v3] (.node [v28,v416,v417,v0,v2,v4] (.node [v28,v102,v412,v1,v2,v4] (.node [v28,v102,v418,v1,v2,v4] .nil .nil) .nil) (.node [v28,v419,v420,v0,v1,v4] .nil .nil)) (.node [v28,v111,v0,v1,v2,v4] (.node [v28,v118,v0,v1,v2,v4] (.node [v28,v117,v0,v1,v2,v3] .nil .nil) .nil) (.node [v28,v121,v0,v1,v2,v4] .nil .nil)))) (.node [v28,v172,v0,v1,v2,v3] (.node [v28,v421,v422,v1,v3,v4] (.node [v28,v142,v0,v1,v3,v4] (.node [v28,v138,v2,v3,v4,v423] (.node [v28,v130,v131,v0,v3,v4] .nil .nil) .nil) (.node [v28,v141,v0,v1,v3,v4] .nil .nil)) (.node [v28,v424,v425,v2,v3,v4] (.node [v28,v151,v1,v3,v4,v426] (.node [v28,v150,v0,v1,v3,v4] .nil .nil) .nil) (.node [v28,v163,v0,v2,v3,v4] .nil .nil))) (.node [v28,v6,v11,v1,v2,v4] (.node [v28,v6,v11,v1,v2] (.node [v28,v6,v11,v0,v1,v2] (.node [v28,v180,v0,v1,v2,v4] .nil .nil) .nil) (.node [v28,v6,v11,v1,v2,v3] .nil .nil)) (.node [v28,v6,v9,v1,v2,v4] (.node [v28,v6,v11,v1,v2,v5] .nil .nil) (.node [v28,v6,v0,v42,v1,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllr : everyKey (rowOK 4 tree_4) tree_5lllllr = true := by decide +kernel
def tree_5lllll : BinaryTree (List W) := .node [v28,v86,v87,v0,v1,v3] tree_5llllll tree_5lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by
  change (_ && everyKey _ tree_5llllll && everyKey _ tree_5lllllr) = true
  rw [ok_tree_5llllll, ok_tree_5lllllr]
  decide +kernel
def tree_5llllrl : BinaryTree (List W) := (.node [v28,v183,v1,v2,v3,v4] (.node [v28,v181,v0,v1,v2,v3] (.node [v28,v324,v0,v1,v2,v4] (.node [v28,v6,v412,v1,v2,v4] (.node [v28,v6,v413,v1,v2,v4] (.node [v28,v6,v0,v1,v43,v4] .nil .nil) .nil) (.node [v28,v6,v1,v2,v427,v4] .nil .nil)) (.node [v28,v44,v412,v1,v2,v4] (.node [v28,v44,v0,v1,v2,v4] (.node [v28,v331,v0,v1,v2,v4] .nil .nil) .nil) (.node [v28,v77,v0,v1,v2,v4] .nil .nil))) (.node [v28,v11,v1,v2,v3,v428] (.node [v28,v11,v418,v1,v2,v3] (.node [v28,v11,v0,v1,v2,v3] (.node [v28,v11,v9,v1,v2,v3] .nil .nil) .nil) (.node [v28,v11,v412,v1,v2,v3] .nil .nil)) (.node [v28,v41,v0,v1,v2,v3] (.node [v28,v245,v0,v1,v2,v3] (.node [v28,v250,v0,v1,v2,v3] .nil .nil) .nil) (.node [v28,v41,v412,v1,v2,v3] .nil .nil)))) (.node [v28,v85,v1,v2,v3,v4] (.node [v28,v429,v1,v2,v3,v4] (.node [v28,v96,v1,v2,v3,v4] (.node [v28,v9,v1,v2,v3,v4] (.node [v28,v32,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v323,v1,v2,v3,v4] .nil .nil)) (.node [v28,v430,v1,v2,v3,v4] (.node [v28,v431,v1,v2,v3,v4] (.node [v28,v432,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v74,v1,v2,v3,v4] .nil .nil))) (.node [v28,v0,v433,v2,v434,v4] (.node [v28,v0,v42,v1,v3,v4] (.node [v28,v0,v211,v212,v3,v4] (.node [v28,v0,v264,v1,v2,v3] .nil .nil) .nil) (.node [v28,v0,v166,v1,v3,v4] .nil .nil)) (.node [v28,v0,v152,v2,v3,v4] (.node [v28,v0,v266,v2,v3,v267] .nil .nil) (.node [v28,v0,v1,v435,v436,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrl : everyKey (rowOK 4 tree_4) tree_5llllrl = true := by decide +kernel
def tree_5llllrr : BinaryTree (List W) := (.node [v28,v0,v1,v2,v3,v437] (.node [v28,v0,v1,v2,v244,v4] (.node [v28,v0,v1,v139,v3,v4] (.node [v28,v0,v1,v168,v3,v4] (.node [v28,v0,v1,v221,v3,v4] (.node [v28,v0,v1,v171,v3,v4] .nil .nil) .nil) (.node [v28,v0,v1,v438,v3,v4] .nil .nil)) (.node [v28,v0,v1,v2,v81,v4] (.node [v28,v0,v1,v2,v46,v4] (.node [v28,v0,v1,v2,v33,v439] .nil .nil) .nil) (.node [v28,v0,v1,v2,v153,v4] .nil .nil))) (.node [v28,v0,v1,v2,v3,v122] (.node [v28,v0,v1,v2,v3,v274] (.node [v28,v0,v1,v2,v3,v169] (.node [v28,v0,v1,v2,v3,v45] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v440] .nil .nil)) (.node [v28,v0,v1,v2,v3,v275] (.node [v28,v0,v1,v2,v3,v276] (.node [v28,v0,v1,v2,v3,v441] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v28,v0,v1,v2,v3,v442] (.node [v28,v0,v1,v2,v3,v277] (.node [v28,v0,v1,v2,v3,v278] (.node [v28,v0,v1,v2,v3,v170] (.node [v28,v0,v1,v2,v3,v443] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v281] .nil .nil)) (.node [v28,v0,v1,v2,v3,v177] (.node [v28,v0,v1,v2,v3,v186] (.node [v28,v0,v1,v2,v3,v283] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v123] .nil .nil))) (.node [v28,v0,v1,v2,v185,v4] (.node [v28,v0,v1,v2,v388,v4] (.node [v28,v0,v1,v2,v386,v4] (.node [v28,v0,v1,v2,v387,v4] .nil .nil) .nil) (.node [v28,v0,v1,v2,v389,v4] .nil .nil)) (.node [v28,v0,v1,v238,v3,v4] (.node [v28,v0,v1,v444,v3,v4] .nil .nil) (.node [v28,v0,v1,v179,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrr : everyKey (rowOK 4 tree_4) tree_5llllrr = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := .node [v28,v0,v1,v270,v3,v271] tree_5llllrl tree_5llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by
  change (_ && everyKey _ tree_5llllrl && everyKey _ tree_5llllrr) = true
  rw [ok_tree_5llllrl, ok_tree_5llllrr]
  decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v28,v6,v0,v1,v2,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrll : BinaryTree (List W) := (.node [v445,v0,v1,v2,v3,v4] (.node [v28,v110,v1,v2,v3,v4] (.node [v28,v129,v1,v2,v3,v4] (.node [v28,v446,v1,v2,v3,v4] (.node [v28,v447,v1,v2,v3,v4] (.node [v28,v448,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v449,v1,v2,v3,v4] .nil .nil)) (.node [v28,v412,v1,v2,v386,v4] (.node [v28,v412,v1,v2,v3,v281] (.node [v28,v412,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v76,v1,v2,v3,v4] .nil .nil))) (.node [v450,v0,v1,v2,v3,v4] (.node [v28,v451,v1,v2,v3,v4] (.node [v28,v452,v1,v2,v3,v4] (.node [v28,v453,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v1,v2,v3,v4,v187] .nil .nil)) (.node [v454,v0,v1,v2,v3,v4] (.node [v455,v0,v1,v2,v3,v4] (.node [v456,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v457,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v56,v57,v6,v0,v2,v4] (.node [v458,v0,v1,v2,v3,v4] (.node [v459,v0,v1,v2,v3,v4] (.node [v460,v0,v1,v2,v3,v4] (.node [v461,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v462,v0,v1,v2,v3,v4] .nil .nil)) (.node [v56,v63,v57,v0,v2,v3] (.node [v463,v9,v1,v2,v3,v4] (.node [v464,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v102,v57,v0,v2,v4] .nil .nil))) (.node [v56,v10,v0,v2,v3,v4] (.node [v56,v57,v0,v2,v3,v4] (.node [v56,v57,v0,v2,v3,v169] (.node [v56,v57,v11,v0,v2,v3] .nil .nil) .nil) (.node [v56,v57,v0,v2,v3,v170] .nil .nil)) (.node [v56,v0,v404,v2,v3,v4] (.node [v56,v6,v9,v1,v2,v4] (.node [v56,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v54,v63,v55,v0,v1,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrll : everyKey (rowOK 4 tree_4) tree_5lllrll = true := by decide +kernel
def tree_5lllrlr : BinaryTree (List W) := (.node [v52,v0,v1,v2,v465,v4] (.node [v52,v407,v11,v0,v1,v2] (.node [v54,v6,v11,v1,v2,v5] (.node [v54,v55,v0,v1,v3,v4] (.node [v54,v55,v11,v0,v1,v3] (.node [v54,v55,v6,v0,v1,v4] .nil .nil) .nil) (.node [v54,v13,v0,v1,v3,v4] .nil .nil)) (.node [v52,v63,v407,v0,v1,v2] (.node [v54,v0,v1,v400,v3,v4] (.node [v54,v6,v9,v1,v2,v4] .nil .nil) .nil) (.node [v52,v466,v0,v1,v2,v4] .nil .nil))) (.node [v52,v53,v0,v1,v2,v4] (.node [v52,v6,v11,v1,v2,v5] (.node [v52,v71,v0,v1,v2,v4] (.node [v52,v407,v0,v1,v2,v4] .nil .nil) .nil) (.node [v52,v6,v9,v1,v2,v4] .nil .nil)) (.node [v52,v0,v1,v2,v3,v122] (.node [v52,v0,v37,v1,v2,v4] (.node [v52,v74,v1,v2,v3,v4] .nil .nil) .nil) (.node [v52,v0,v1,v2,v409,v4] .nil .nil)))) (.node [v47,v6,v1,v2,v427,v4] (.node [v467,v0,v1,v2,v3,v4] (.node [v58,v0,v1,v2,v3,v4] (.node [v58,v11,v0,v1,v2,v3] (.node [v468,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v469,v0,v1,v2,v3,v4] .nil .nil)) (.node [v47,v102,v0,v1,v2,v4] (.node [v47,v95,v0,v1,v2,v3] (.node [v47,v63,v0,v1,v2,v3] .nil .nil) .nil) (.node [v47,v6,v0,v1,v2,v4] .nil .nil))) (.node [v60,v94,v102,v0,v1,v2] (.node [v47,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v3,v45] (.node [v47,v11,v0,v1,v2,v3] .nil .nil) .nil) (.node [v60,v72,v0,v1,v2,v3] .nil .nil)) (.node [v60,v94,v0,v1,v2,v3] (.node [v60,v94,v6,v0,v1,v2] .nil .nil) (.node [v60,v470,v0,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlr : everyKey (rowOK 4 tree_4) tree_5lllrlr = true := by decide +kernel
def tree_5lllrl : BinaryTree (List W) := .node [v54,v102,v55,v0,v1,v4] tree_5lllrll tree_5lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by
  change (_ && everyKey _ tree_5lllrll && everyKey _ tree_5lllrlr) = true
  rw [ok_tree_5lllrll, ok_tree_5lllrlr]
  decide +kernel
def tree_5lllrrl : BinaryTree (List W) := (.node [v62,v6,v0,v1,v2,v4] (.node [v60,v0,v1,v2,v3,v123] (.node [v60,v0,v35,v1,v2,v3] (.node [v60,v61,v0,v1,v2,v3] (.node [v60,v6,v9,v1,v2,v4] (.node [v60,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v60,v32,v1,v2,v3,v5] .nil .nil)) (.node [v60,v0,v1,v2,v3,v471] (.node [v60,v0,v1,v2,v3,v410] (.node [v60,v0,v1,v2,v3,v472] .nil .nil) .nil) (.node [v60,v0,v1,v2,v3,v128] .nil .nil))) (.node [v473,v0,v1,v2,v3,v4] (.node [v59,v6,v0,v1,v2,v4] (.node [v474,v0,v1,v2,v3,v4] (.node [v475,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v59,v0,v1,v2,v3,v4] .nil .nil)) (.node [v62,v102,v0,v1,v2,v4] (.node [v62,v63,v0,v1,v2,v3] (.node [v476,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v62,v118,v0,v1,v2,v4] .nil .nil)))) (.node [v67,v0,v1,v2,v33,v439] (.node [v67,v63,v0,v1,v2,v3] (.node [v62,v0,v1,v2,v46,v4] (.node [v62,v11,v1,v2,v3,v428] (.node [v62,v11,v0,v1,v2,v3] .nil .nil) .nil) (.node [v62,v0,v1,v2,v3,v4] .nil .nil)) (.node [v67,v11,v0,v1,v2,v3] (.node [v67,v6,v0,v1,v2,v4] (.node [v67,v102,v0,v1,v2,v4] .nil .nil) .nil) (.node [v67,v32,v1,v2,v3,v4] .nil .nil))) (.node [v477,v0,v1,v2,v3,v4] (.node [v478,v0,v1,v2,v3,v4] (.node [v67,v129,v1,v2,v3,v4] (.node [v67,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v479,v94,v0,v1,v2,v3] .nil .nil)) (.node [v66,v63,v0,v1,v2,v3] (.node [v477,v1,v2,v3,v4,v187] .nil .nil) (.node [v66,v100,v0,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrl : everyKey (rowOK 4 tree_4) tree_5lllrrl = true := by decide +kernel
def tree_5lllrrr : BinaryTree (List W) := (.node [v65,v0,v1,v2,v3,v275] (.node [v65,v63,v0,v1,v2,v3] (.node [v66,v11,v0,v1,v2,v3] (.node [v66,v163,v0,v2,v3,v4] (.node [v66,v151,v1,v3,v4,v426] (.node [v66,v121,v0,v1,v2,v4] .nil .nil) .nil) (.node [v66,v6,v0,v1,v2,v4] .nil .nil)) (.node [v66,v0,v1,v2,v3,v276] (.node [v66,v0,v1,v2,v153,v4] (.node [v66,v0,v152,v2,v3,v4] .nil .nil) .nil) (.node [v66,v0,v1,v2,v3,v4] .nil .nil))) (.node [v65,v150,v0,v1,v3,v4] (.node [v65,v120,v0,v1,v2,v4] (.node [v65,v102,v0,v1,v2,v4] (.node [v65,v99,v0,v1,v2,v3] .nil .nil) .nil) (.node [v65,v138,v2,v3,v4,v423] .nil .nil)) (.node [v65,v0,v1,v139,v3,v4] (.node [v65,v11,v0,v1,v2,v3] (.node [v65,v6,v0,v1,v2,v4] .nil .nil) .nil) (.node [v65,v0,v1,v2,v244,v4] .nil .nil)))) (.node [v480,v0,v1,v2,v33,v5] (.node [v481,v0,v1,v2,v3,v4] (.node [v482,v0,v1,v2,v3,v4] (.node [v483,v0,v1,v2,v3,v4] (.node [v65,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v484,v0,v1,v2,v3,v4] .nil .nil)) (.node [v485,v0,v1,v2,v3,v4] (.node [v486,v0,v1,v2,v3,v4] (.node [v487,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v488,v0,v1,v2,v3,v4] .nil .nil))) (.node [v489,v0,v1,v2,v3,v4] (.node [v490,v0,v1,v2,v3,v5] (.node [v480,v0,v1,v2,v349,v5] (.node [v480,v0,v1,v2,v347,v5] .nil .nil) .nil) (.node [v491,v0,v1,v2,v3,v4] .nil .nil)) (.node [v492,v0,v1,v2,v3,v4] (.node [v493,v0,v494,v2,v3,v5] .nil .nil) (.node [v495,v0,v1,v496,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrr : everyKey (rowOK 4 tree_4) tree_5lllrrr = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := .node [v66,v102,v0,v1,v2,v4] tree_5lllrrl tree_5lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by
  change (_ && everyKey _ tree_5lllrrl && everyKey _ tree_5lllrrr) = true
  rw [ok_tree_5lllrrl, ok_tree_5lllrrr]
  decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v60,v92,v0,v1,v2,v3] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v28,v0,v1,v3,v43,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrlll : BinaryTree (List W) := (.node [v63,v102,v9,v0,v1,v2] (.node [v68,v0,v69,v1,v2,v5] (.node [v68,v414,v0,v1,v2,v5] (.node [v497,v183,v1,v2,v3,v5] (.node [v498,v0,v1,v2,v3,v5] (.node [v499,v0,v500,v2,v3,v5] .nil .nil) .nil) (.node [v497,v0,v1,v2,v3,v5] .nil .nil)) (.node [v68,v11,v1,v2,v3,v5] (.node [v68,v6,v9,v1,v2,v4] (.node [v68,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v68,v32,v1,v2,v3,v5] .nil .nil))) (.node [v501,v0,v1,v2,v3,v5] (.node [v72,v0,v73,v1,v2,v3] (.node [v72,v6,v9,v1,v2,v4] (.node [v68,v0,v1,v2,v502,v5] .nil .nil) .nil) (.node [v72,v0,v1,v2,v3,v503] .nil .nil)) (.node [v63,v102,v6,v1,v2,v5] (.node [v64,v0,v1,v2,v3,v5] (.node [v64,v74,v1,v2,v3,v5] .nil .nil) .nil) (.node [v63,v102,v11,v1,v2,v5] .nil .nil)))) (.node [v63,v504,v0,v1,v2,v3] (.node [v63,v419,v420,v0,v1,v5] (.node [v63,v102,v413,v1,v2,v5] (.node [v63,v102,v418,v1,v2,v5] (.node [v63,v102,v0,v1,v2,v5] .nil .nil) .nil) (.node [v63,v416,v417,v0,v2,v5] .nil .nil)) (.node [v63,v121,v0,v1,v2,v5] (.node [v63,v111,v0,v1,v2,v5] (.node [v63,v118,v0,v1,v2,v5] .nil .nil) .nil) (.node [v63,v120,v0,v1,v2,v5] .nil .nil))) (.node [v63,v141,v0,v1,v3,v5] (.node [v63,v138,v2,v3,v5,v423] (.node [v63,v130,v131,v0,v3,v5] (.node [v63,v124,v0,v1,v2,v3] .nil .nil) .nil) (.node [v63,v142,v0,v1,v3,v5] .nil .nil)) (.node [v63,v151,v1,v3,v5,v426] (.node [v63,v150,v0,v1,v3,v5] (.node [v63,v421,v422,v1,v3,v5] .nil .nil) .nil) (.node [v63,v424,v425,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlll : everyKey (rowOK 4 tree_4) tree_5llrlll = true := by decide +kernel
def tree_5llrllr : BinaryTree (List W) := (.node [v63,v11,v9,v1,v2,v3] (.node [v63,v6,v0,v1,v2,v5] (.node [v63,v6,v9,v1,v2] (.node [v63,v6,v11,v1,v2,v5] (.node [v63,v180,v0,v1,v2,v5] (.node [v63,v176,v0,v1,v2,v3] .nil .nil) .nil) (.node [v63,v6,v9,v0,v1,v2] .nil .nil)) (.node [v63,v6,v9,v1,v2,v5] (.node [v63,v6,v9,v1,v2,v4] (.node [v63,v6,v9,v1,v2,v3] .nil .nil) .nil) (.node [v63,v6,v0,v42,v1,v5] .nil .nil))) (.node [v63,v324,v0,v1,v2,v5] (.node [v63,v6,v412,v1,v2,v5] (.node [v63,v6,v413,v1,v2,v5] (.node [v63,v6,v0,v1,v43,v5] .nil .nil) .nil) (.node [v63,v6,v1,v2,v427,v5] .nil .nil)) (.node [v63,v77,v0,v1,v2,v5] (.node [v63,v44,v0,v1,v2,v5] (.node [v63,v331,v0,v1,v2,v5] .nil .nil) .nil) (.node [v63,v77,v413,v1,v2,v5] .nil .nil)))) (.node [v63,v32,v1,v2,v3,v5] (.node [v63,v505,v1,v2,v3,v5] (.node [v63,v335,v1,v2,v3,v5] (.node [v63,v61,v1,v2,v3,v5] (.node [v63,v11,v1,v2,v3,v5] .nil .nil) .nil) (.node [v63,v506,v1,v2,v3,v5] .nil .nil)) (.node [v63,v184,v0,v1,v2,v3] (.node [v63,v507,v1,v2,v3,v5] (.node [v63,v508,v1,v2,v3,v5] .nil .nil) .nil) (.node [v63,v183,v1,v2,v3,v5] .nil .nil))) (.node [v63,v208,v0,v1,v2,v3] (.node [v63,v9,v413,v1,v2,v3] (.node [v63,v9,v418,v1,v2,v3] (.node [v63,v9,v0,v1,v2,v3] .nil .nil) .nil) (.node [v63,v9,v1,v2,v3,v509] .nil .nil)) (.node [v63,v74,v1,v2,v3,v5] (.node [v63,v207,v0,v1,v2,v3] .nil .nil) (.node [v63,v85,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllr : everyKey (rowOK 4 tree_4) tree_5llrllr = true := by decide +kernel
def tree_5llrll : BinaryTree (List W) := .node [v63,v163,v0,v2,v3,v5] tree_5llrlll tree_5llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by
  change (_ && everyKey _ tree_5llrlll && everyKey _ tree_5llrllr) = true
  rw [ok_tree_5llrlll, ok_tree_5llrllr]
  decide +kernel
def tree_5llrlrl : BinaryTree (List W) := (.node [v63,v0,v1,v2,v3,v79] (.node [v63,v0,v1,v171,v3,v5] (.node [v63,v0,v433,v2,v434,v5] (.node [v63,v0,v42,v1,v3,v5] (.node [v63,v0,v211,v212,v3,v5] (.node [v63,v0,v204,v1,v2,v3] .nil .nil) .nil) (.node [v63,v0,v166,v1,v3,v5] .nil .nil)) (.node [v63,v0,v1,v435,v436,v5] (.node [v63,v0,v152,v2,v3,v5] (.node [v63,v0,v218,v2,v3,v219] .nil .nil) .nil) (.node [v63,v0,v1,v217,v3,v5] .nil .nil))) (.node [v63,v0,v1,v2,v46,v5] (.node [v63,v0,v1,v168,v3,v5] (.node [v63,v0,v1,v222,v3,v223] (.node [v63,v0,v1,v510,v3,v5] .nil .nil) .nil) (.node [v63,v0,v1,v139,v3,v5] .nil .nil)) (.node [v63,v0,v1,v2,v153,v5] (.node [v63,v0,v1,v2,v81,v5] (.node [v63,v0,v1,v2,v75,v511] .nil .nil) .nil) (.node [v63,v0,v1,v2,v244,v5] .nil .nil)))) (.node [v63,v0,v1,v2,v3,v512] (.node [v63,v0,v1,v2,v3,v513] (.node [v63,v0,v1,v2,v3,v514] (.node [v63,v0,v1,v2,v3,v228] (.node [v63,v0,v1,v2,v3,v167] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v128] .nil .nil)) (.node [v63,v0,v1,v2,v3,v5] (.node [v63,v0,v1,v2,v3,v216] (.node [v63,v0,v1,v2,v3,v229] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v515] .nil .nil))) (.node [v63,v0,v1,v2,v3,v233] (.node [v63,v0,v1,v2,v3,v235] (.node [v63,v0,v1,v2,v3,v230] (.node [v63,v0,v1,v2,v3,v174] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v234] .nil .nil)) (.node [v63,v0,v1,v2,v3,v178] (.node [v63,v0,v1,v2,v3,v182] .nil .nil) (.node [v63,v0,v1,v2,v3,v127] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrl : everyKey (rowOK 4 tree_4) tree_5llrlrl = true := by decide +kernel
def tree_5llrlrr : BinaryTree (List W) := (.node [v63,v110,v1,v2,v3,v5] (.node [v63,v516,v1,v2,v3,v5] (.node [v63,v0,v1,v2,v185,v5] (.node [v63,v0,v1,v2,v388,v5] (.node [v63,v0,v1,v2,v386,v5] (.node [v63,v0,v1,v2,v387,v5] .nil .nil) .nil) (.node [v63,v0,v1,v2,v389,v5] .nil .nil)) (.node [v63,v0,v1,v179,v3,v5] (.node [v63,v0,v1,v239,v3,v5] (.node [v63,v0,v1,v517,v3,v5] .nil .nil) .nil) (.node [v63,v0,v1,v3,v43,v5] .nil .nil))) (.node [v63,v413,v1,v2,v3,v5] (.node [v63,v518,v1,v2,v3,v5] (.node [v63,v519,v1,v2,v3,v5] (.node [v63,v78,v413,v1,v2,v3] .nil .nil) .nil) (.node [v63,v520,v1,v2,v3,v5] .nil .nil)) (.node [v63,v49,v1,v2,v3,v5] (.node [v63,v413,v1,v2,v387,v5] (.node [v63,v413,v1,v2,v3,v235] .nil .nil) .nil) (.node [v63,v129,v1,v2,v3,v5] .nil .nil)))) (.node [v521,v0,v1,v2,v3,v5] (.node [v522,v0,v1,v2,v3,v5] (.node [v63,v523,v1,v2,v3,v5] (.node [v63,v524,v1,v2,v3,v5] (.node [v63,v453,v1,v2,v3,v5] .nil .nil) .nil) (.node [v63,v1,v2,v3,v5,v187] .nil .nil)) (.node [v525,v0,v1,v2,v3,v5] (.node [v526,v0,v1,v2,v3,v5] (.node [v527,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v528,v0,v1,v2,v3,v5] .nil .nil))) (.node [v529,v0,v1,v2,v3,v5] (.node [v530,v0,v1,v2,v3,v5] (.node [v531,v0,v1,v2,v3,v5] (.node [v532,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v533,v0,v1,v2,v3,v5] .nil .nil)) (.node [v84,v11,v1,v2,v3,v5] (.node [v534,v0,v1,v2,v3,v5] .nil .nil) (.node [v84,v9,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrr : everyKey (rowOK 4 tree_4) tree_5llrlrr = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := .node [v63,v0,v1,v2,v3,v535] tree_5llrlrl tree_5llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by
  change (_ && everyKey _ tree_5llrlrl && everyKey _ tree_5llrlrr) = true
  rw [ok_tree_5llrlrl, ok_tree_5llrlrr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v63,v0,v78,v1,v2,v3] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrll : BinaryTree (List W) := (.node [v86,v87,v6,v0,v1,v5] (.node [v88,v89,v0,v2,v3,v5] (.node [v536,v11,v1,v2,v3,v5] (.node [v537,v0,v1,v2,v3,v5] (.node [v538,v0,v1,v2,v3,v5] (.node [v539,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v540,v0,v1,v2,v3,v5] .nil .nil)) (.node [v88,v89,v9,v0,v2,v3] (.node [v88,v89,v6,v0,v2,v5] (.node [v88,v102,v89,v0,v2,v5] .nil .nil) .nil) (.node [v88,v89,v0,v2,v3,v167] .nil .nil))) (.node [v88,v0,v494,v2,v3,v5] (.node [v88,v6,v11,v1,v2,v5] (.node [v88,v14,v0,v2,v3,v5] (.node [v88,v89,v0,v2,v3,v174] .nil .nil) .nil) (.node [v88,v6,v9,v1,v2,v4] .nil .nil)) (.node [v541,v57,v0,v2,v3,v4] (.node [v541,v89,v0,v2,v3,v5] (.node [v542,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v86,v102,v87,v0,v1,v5] .nil .nil)))) (.node [v90,v39,v0,v1,v2,v5] (.node [v86,v6,v9,v1,v2,v4] (.node [v86,v12,v0,v1,v3,v5] (.node [v86,v87,v0,v1,v3,v5] (.node [v86,v87,v9,v0,v1,v3] .nil .nil) .nil) (.node [v86,v6,v11,v1,v2,v5] .nil .nil)) (.node [v90,v414,v9,v0,v1,v2] (.node [v90,v543,v0,v1,v2,v5] (.node [v86,v0,v1,v544,v3,v5] .nil .nil) .nil) (.node [v90,v414,v0,v1,v2,v5] .nil .nil))) (.node [v90,v0,v69,v1,v2,v5] (.node [v90,v91,v0,v1,v2,v5] (.node [v90,v6,v9,v1,v2,v4] (.node [v90,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v90,v32,v1,v2,v3,v5] .nil .nil)) (.node [v90,v0,v1,v2,v502,v5] (.node [v90,v0,v1,v2,v3,v128] .nil .nil) (.node [v90,v0,v1,v2,v545,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrll : everyKey (rowOK 4 tree_4) tree_5llrrll = true := by decide +kernel
def tree_5llrrlr : BinaryTree (List W) := (.node [v94,v0,v1,v2,v3,v546] (.node [v95,v0,v1,v2,v3,v5] (.node [v95,v102,v0,v1,v2,v5] (.node [v547,v0,v1,v2,v3,v5] (.node [v140,v0,v1,v2,v3,v5] (.node [v140,v9,v0,v1,v2,v3] .nil .nil) .nil) (.node [v548,v0,v1,v2,v3,v5] .nil .nil)) (.node [v95,v9,v0,v1,v2,v3] (.node [v95,v6,v1,v2,v427,v5] (.node [v95,v6,v0,v1,v2,v5] .nil .nil) .nil) (.node [v95,v0,v1,v2,v3,v79] .nil .nil))) (.node [v94,v74,v1,v2,v3,v4] (.node [v94,v6,v9,v1,v2,v4] (.node [v94,v6,v11,v1,v2,v5] (.node [v94,v92,v0,v1,v2,v3] .nil .nil) .nil) (.node [v94,v96,v0,v1,v2,v3] .nil .nil)) (.node [v94,v0,v1,v2,v3,v122] (.node [v94,v0,v1,v2,v549,v3] (.node [v94,v0,v73,v1,v2,v3] .nil .nil) .nil) (.node [v94,v0,v1,v2,v3,v503] .nil .nil)))) (.node [v97,v6,v0,v1,v2,v5] (.node [v98,v0,v1,v2,v3,v5] (.node [v550,v0,v1,v2,v3,v5] (.node [v551,v0,v1,v2,v3,v5] (.node [v94,v0,v1,v2,v3,v127] .nil .nil) .nil) (.node [v98,v6,v0,v1,v2,v5] .nil .nil)) (.node [v97,v102,v0,v1,v2,v5] (.node [v552,v0,v1,v2,v3,v5] (.node [v553,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v97,v111,v0,v1,v2,v5] .nil .nil))) (.node [v93,v102,v0,v1,v2,v5] (.node [v97,v0,v1,v2,v81,v5] (.node [v97,v9,v1,v2,v3,v509] (.node [v97,v9,v0,v1,v2,v3] .nil .nil) .nil) (.node [v97,v0,v1,v2,v3,v5] .nil .nil)) (.node [v93,v9,v0,v1,v2,v3] (.node [v93,v6,v0,v1,v2,v5] .nil .nil) (.node [v93,v74,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrlr : everyKey (rowOK 4 tree_4) tree_5llrrlr = true := by decide +kernel
def tree_5llrrl : BinaryTree (List W) := .node [v554,v0,v1,v2,v3,v5] tree_5llrrll tree_5llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by
  change (_ && everyKey _ tree_5llrrll && everyKey _ tree_5llrrlr) = true
  rw [ok_tree_5llrrll, ok_tree_5llrrlr]
  decide +kernel
def tree_5llrrrl : BinaryTree (List W) := (.node [v99,v6,v0,v1,v2,v5] (.node [v100,v6,v0,v1,v2,v5] (.node [v555,v1,v2,v3,v5,v187] (.node [v556,v0,v1,v2,v3,v5] (.node [v93,v110,v1,v2,v3,v5] (.node [v93,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v555,v0,v1,v2,v3,v5] .nil .nil)) (.node [v100,v151,v1,v3,v5,v426] (.node [v100,v121,v0,v1,v2,v5] (.node [v100,v102,v0,v1,v2,v5] .nil .nil) .nil) (.node [v100,v163,v0,v2,v3,v5] .nil .nil))) (.node [v100,v0,v1,v2,v3,v5] (.node [v100,v0,v1,v2,v153,v5] (.node [v100,v0,v152,v2,v3,v5] (.node [v100,v9,v0,v1,v2,v3] .nil .nil) .nil) (.node [v100,v0,v1,v2,v3,v229] .nil .nil)) (.node [v99,v138,v2,v3,v5,v423] (.node [v99,v120,v0,v1,v2,v5] (.node [v99,v102,v0,v1,v2,v5] .nil .nil) .nil) (.node [v99,v150,v0,v1,v3,v5] .nil .nil)))) (.node [v557,v0,v1,v2,v3,v5] (.node [v99,v0,v1,v2,v3,v5] (.node [v99,v0,v1,v2,v244,v5] (.node [v99,v0,v1,v139,v3,v5] (.node [v99,v9,v0,v1,v2,v3] .nil .nil) .nil) (.node [v99,v0,v1,v2,v3,v216] .nil .nil)) (.node [v558,v0,v1,v2,v3,v5] (.node [v559,v0,v1,v2,v3,v5] (.node [v560,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v561,v0,v1,v2,v3,v5] .nil .nil))) (.node [v92,v0,v1,v2,v3,v296] (.node [v562,v0,v1,v2,v3,v5] (.node [v563,v0,v1,v2,v3,v5] (.node [v564,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v92,v0,v1,v2,v3] .nil .nil)) (.node [v92,v0,v1,v2,v3,v5] (.node [v92,v0,v1,v2,v3,v4] .nil .nil) (.node [v92,v0,v1,v2,v3,v199] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrl : everyKey (rowOK 4 tree_4) tree_5llrrrl = true := by decide +kernel
def tree_5llrrrr : BinaryTree (List W) := (.node [v102,v117,v0,v1,v2,v5] (.node [v543,v0,v1,v2,v565,v5] (.node [v566,v0,v1,v2,v4,v5] (.node [v567,v0,v1,v568,v4,v5] (.node [v569,v0,v570,v2,v4,v5] (.node [v571,v0,v572,v2,v4,v5] .nil .nil) .nil) (.node [v566,v183,v1,v2,v4,v5] .nil .nil)) (.node [v543,v32,v1,v2,v4,v5] (.node [v543,v6,v1,v2,v4,v5] (.node [v543,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v543,v0,v573,v1,v2,v5] .nil .nil))) (.node [v466,v6,v1,v2,v4,v5] (.node [v105,v0,v1,v2,v3,v5] (.node [v105,v102,v0,v1,v2,v5] (.node [v103,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v466,v6,v9,v1,v2,v4] .nil .nil)) (.node [v466,v0,v1,v2,v4,v574] (.node [v466,v0,v575,v1,v2,v4] (.node [v466,v74,v1,v2,v4,v5] .nil .nil) .nil) (.node [v102,v116,v0,v1,v2,v4] .nil .nil)))) (.node [v102,v424,v425,v2,v4,v5] (.node [v102,v142,v0,v1,v4,v5] (.node [v102,v576,v0,v1,v4,v5] (.node [v102,v130,v131,v0,v4,v5] (.node [v102,v124,v0,v1,v2,v4] .nil .nil) .nil) (.node [v102,v138,v2,v4,v5,v423] .nil .nil)) (.node [v102,v150,v0,v1,v4,v5] (.node [v102,v421,v422,v1,v4,v5] (.node [v102,v141,v0,v1,v4,v5] .nil .nil) .nil) (.node [v102,v151,v1,v4,v5,v426] .nil .nil))) (.node [v102,v176,v0,v1,v2,v4] (.node [v102,v577,v0,v1,v2,v4] (.node [v102,v578,v0,v1,v2,v5] (.node [v102,v163,v0,v2,v4,v5] .nil .nil) .nil) (.node [v102,v172,v0,v1,v2,v5] .nil .nil)) (.node [v102,v6,v9,v1,v2,v4] (.node [v102,v6,v11,v1,v2,v5] .nil .nil) (.node [v102,v6,v42,v1,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrr : everyKey (rowOK 4 tree_4) tree_5llrrrr = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := .node [v579,v0,v1,v580,v4,v5] tree_5llrrrl tree_5llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by
  change (_ && everyKey _ tree_5llrrrl && everyKey _ tree_5llrrrr) = true
  rw [ok_tree_5llrrrl, ok_tree_5llrrrr]
  decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v93,v0,v1,v2,v75,v511] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v84,v0,v1,v2,v3,v199] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v581,v0,v1,v544,v3,v5] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrllll : BinaryTree (List W) := (.node [v102,v9,v418,v1,v2,v4] (.node [v102,v11,v0,v1,v2,v5] (.node [v102,v582,v1,v2,v4,v5] (.node [v102,v91,v1,v2,v4,v5] (.node [v102,v53,v1,v2,v4,v5] (.node [v102,v6,v1,v43,v4,v5] .nil .nil) .nil) (.node [v102,v583,v1,v2,v4,v5] .nil .nil)) (.node [v102,v181,v0,v1,v2,v5] (.node [v102,v339,v1,v2,v4,v5] (.node [v102,v584,v1,v2,v4,v5] .nil .nil) .nil) (.node [v102,v11,v9,v0,v1,v2] .nil .nil))) (.node [v102,v41,v0,v1,v2,v5] (.node [v102,v250,v0,v1,v2,v5] (.node [v102,v11,v1,v2,v428,v5] (.node [v102,v11,v418,v1,v2,v5] .nil .nil) .nil) (.node [v102,v245,v0,v1,v2,v5] .nil .nil)) (.node [v102,v32,v1,v2,v4,v5] (.node [v102,v183,v1,v2,v4,v5] (.node [v102,v184,v0,v1,v2,v4] .nil .nil) .nil) (.node [v102,v9,v0,v1,v2,v4] .nil .nil)))) (.node [v102,v0,v585,v1,v4,v5] (.node [v102,v0,v78,v1,v2,v4] (.node [v102,v207,v0,v1,v2,v4] (.node [v102,v208,v0,v1,v2,v4] (.node [v102,v9,v1,v2,v4,v509] .nil .nil) .nil) (.node [v102,v74,v1,v2,v4,v5] .nil .nil)) (.node [v102,v0,v211,v212,v4,v5] (.node [v102,v0,v204,v1,v2,v4] (.node [v102,v0,v264,v1,v2,v5] .nil .nil) .nil) (.node [v102,v0,v42,v1,v4,v5] .nil .nil))) (.node [v102,v0,v1,v270,v271,v5] (.node [v102,v0,v218,v2,v4,v219] (.node [v102,v0,v266,v2,v267,v5] (.node [v102,v0,v166,v1,v4,v5] .nil .nil) .nil) (.node [v102,v0,v152,v2,v4,v5] .nil .nil)) (.node [v102,v0,v1,v168,v4,v5] (.node [v102,v0,v1,v222,v4,v223] (.node [v102,v0,v1,v171,v4,v5] .nil .nil) .nil) (.node [v102,v0,v1,v139,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllll : everyKey (rowOK 4 tree_4) tree_5lrllll = true := by decide +kernel
def tree_5lrlllr : BinaryTree (List W) := (.node [v102,v0,v1,v2,v4,v234] (.node [v102,v0,v1,v2,v4,v228] (.node [v102,v0,v1,v2,v122,v5] (.node [v102,v0,v1,v2,v169,v5] (.node [v102,v0,v1,v2,v296,v199] (.node [v102,v0,v1,v2,v79,v4] .nil .nil) .nil) (.node [v102,v0,v1,v2,v274,v5] .nil .nil)) (.node [v102,v0,v1,v2,v275,v5] (.node [v102,v0,v1,v2,v276,v5] (.node [v102,v0,v1,v2,v441,v5] .nil .nil) .nil) (.node [v102,v0,v1,v2,v4,v167] .nil .nil))) (.node [v102,v0,v1,v2,v4,v5] (.node [v102,v0,v1,v2,v4,v229] (.node [v102,v0,v1,v2,v4,v513] (.node [v102,v0,v1,v2,v4,v128] .nil .nil) .nil) (.node [v102,v0,v1,v2,v4,v216] .nil .nil)) (.node [v102,v0,v1,v2,v4,v230] (.node [v102,v0,v1,v2,v4,v174] (.node [v102,v0,v1,v2,v4,v515] .nil .nil) .nil) (.node [v102,v0,v1,v2,v4,v235] .nil .nil)))) (.node [v102,v0,v1,v2,v281,v5] (.node [v102,v0,v1,v2,v4,v127] (.node [v102,v0,v1,v2,v4,v178] (.node [v102,v0,v1,v2,v4,v182] (.node [v102,v0,v1,v2,v4,v233] .nil .nil) .nil) (.node [v102,v0,v1,v2,v4,v586] .nil .nil)) (.node [v102,v0,v1,v2,v170,v5] (.node [v102,v0,v1,v2,v437,v5] (.node [v102,v0,v1,v2,v4,v587] .nil .nil) .nil) (.node [v102,v0,v1,v2,v278,v5] .nil .nil))) (.node [v102,v0,v1,v2,v588,v5] (.node [v102,v0,v1,v2,v186,v5] (.node [v102,v0,v1,v2,v283,v5] (.node [v102,v0,v1,v2,v277,v5] .nil .nil) .nil) (.node [v102,v0,v1,v2,v177,v5] .nil .nil)) (.node [v102,v0,v1,v2,v589,v5] (.node [v102,v0,v1,v2,v123,v5] .nil .nil) (.node [v102,v0,v1,v179,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllr : everyKey (rowOK 4 tree_4) tree_5lrlllr = true := by decide +kernel
def tree_5lrlll : BinaryTree (List W) := .node [v102,v0,v1,v2,v45,v5] tree_5lrllll tree_5lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by
  change (_ && everyKey _ tree_5lrllll && everyKey _ tree_5lrlllr) = true
  rw [ok_tree_5lrllll, ok_tree_5lrlllr]
  decide +kernel
def tree_5lrllrl : BinaryTree (List W) := (.node [v590,v0,v1,v2,v4,v5] (.node [v102,v50,v1,v2,v4,v5] (.node [v102,v591,v1,v2,v4,v5] (.node [v102,v204,v418,v1,v2,v4] (.node [v102,v592,v1,v2,v4,v5] (.node [v102,v264,v418,v1,v2,v5] .nil .nil) .nil) (.node [v102,v593,v1,v2,v4,v5] .nil .nil)) (.node [v102,v418,v1,v2,v4,v230] (.node [v102,v418,v1,v2,v4,v5] (.node [v102,v594,v1,v2,v4,v5] .nil .nil) .nil) (.node [v102,v418,v1,v2,v278,v5] .nil .nil))) (.node [v102,v1,v2,v4,v5,v187] (.node [v102,v595,v1,v2,v4,v5] (.node [v102,v110,v1,v2,v4,v5] (.node [v102,v129,v1,v2,v4,v5] .nil .nil) .nil) (.node [v102,v596,v1,v2,v4,v5] .nil .nil)) (.node [v597,v0,v1,v2,v4,v5] (.node [v598,v0,v1,v2,v4,v5] (.node [v599,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v600,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v601,v0,v1,v2,v4,v5] (.node [v602,v0,v1,v2,v4,v5] (.node [v603,v0,v1,v2,v4,v5] (.node [v604,v0,v1,v2,v4,v5] (.node [v605,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v606,v0,v1,v2,v4,v5] .nil .nil)) (.node [v108,v0,v1,v2,v4,v511] (.node [v108,v9,v1,v2,v3,v4] (.node [v108,v6,v1,v2,v4,v5] .nil .nil) .nil) (.node [v607,v0,v1,v2,v4,v5] .nil .nil))) (.node [v114,v0,v1,v2,v439,v5] (.node [v114,v6,v1,v2,v4,v5] (.node [v115,v0,v1,v2,v3,v4] (.node [v608,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v114,v11,v1,v2,v3,v5] .nil .nil)) (.node [v609,v6,v1,v2,v4,v5] (.node [v116,v0,v1,v2,v3,v4] .nil .nil) (.node [v610,v6,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrl : everyKey (rowOK 4 tree_4) tree_5lrllrl = true := by decide +kernel
def tree_5lrllrr : BinaryTree (List W) := (.node [v419,v0,v1,v43,v4,v5] (.node [v419,v420,v9,v0,v1,v4] (.node [v416,v30,v0,v2,v4,v5] (.node [v416,v417,v0,v2,v4,v5] (.node [v416,v417,v0,v166,v4,v5] (.node [v416,v417,v9,v0,v2,v4] .nil .nil) .nil) (.node [v416,v417,v0,v179,v4,v5] .nil .nil)) (.node [v416,v0,v572,v2,v4,v5] (.node [v416,v6,v9,v1,v2,v4] (.node [v416,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v419,v420,v11,v0,v1,v5] .nil .nil))) (.node [v419,v6,v9,v1,v2,v4] (.node [v419,v180,v0,v1,v4,v5] (.node [v419,v40,v0,v1,v4,v5] (.node [v419,v420,v0,v1,v4,v5] .nil .nil) .nil) (.node [v419,v6,v11,v1,v2,v5] .nil .nil)) (.node [v419,v0,v1,v568,v4,v5] (.node [v419,v0,v152,v3,v4,v5] (.node [v419,v331,v0,v1,v4,v5] .nil .nil) .nil) (.node [v419,v0,v1,v153,v4,v5] .nil .nil)))) (.node [v414,v0,v1,v2,v611,v5] (.node [v414,v6,v9,v1,v2,v4] (.node [v414,v39,v0,v1,v2,v5] (.node [v612,v0,v1,v2,v3,v199] (.node [v419,v1,v3,v4,v5,v187] .nil .nil) .nil) (.node [v414,v6,v11,v1,v2,v5] .nil .nil)) (.node [v414,v0,v573,v1,v2,v5] (.node [v414,v32,v1,v2,v4,v5] (.node [v414,v335,v0,v1,v2,v5] .nil .nil) .nil) (.node [v414,v0,v613,v1,v2,v5] .nil .nil))) (.node [v117,v6,v0,v1,v2,v5] (.node [v614,v0,v1,v2,v3,v5] (.node [v414,v0,v1,v2,v565,v5] (.node [v414,v0,v1,v2,v3,v127] .nil .nil) .nil) (.node [v415,v0,v1,v2,v3,v5] .nil .nil)) (.node [v117,v0,v1,v2,v75,v511] (.node [v117,v9,v0,v1,v2,v3] .nil .nil) (.node [v117,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrr : everyKey (rowOK 4 tree_4) tree_5lrllrr = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := .node [v416,v417,v11,v0,v2,v5] tree_5lrllrl tree_5lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by
  change (_ && everyKey _ tree_5lrllrl && everyKey _ tree_5lrllrr) = true
  rw [ok_tree_5lrllrl, ok_tree_5lrllrr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v102,v0,v1,v43,v4,v5] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrll : BinaryTree (List W) := (.node [v111,v11,v0,v1,v2,v5] (.node [v407,v6,v9,v1,v2,v4] (.node [v118,v9,v0,v1,v2,v4] (.node [v118,v11,v0,v1,v2,v5] (.node [v615,v0,v1,v2,v4,v5] (.node [v616,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v118,v11,v1,v2,v428,v5] .nil .nil)) (.node [v407,v71,v0,v1,v2,v4] (.node [v118,v0,v1,v2,v4,v5] (.node [v118,v0,v1,v2,v4,v228] .nil .nil) .nil) (.node [v407,v6,v11,v1,v2,v5] .nil .nil))) (.node [v407,v0,v1,v2,v617,v4] (.node [v407,v0,v575,v1,v2,v4] (.node [v407,v74,v1,v2,v4,v5] (.node [v407,v323,v0,v1,v2,v4] .nil .nil) .nil) (.node [v407,v0,v618,v1,v2,v4] .nil .nil)) (.node [v619,v0,v1,v2,v4,v5] (.node [v407,v0,v1,v2,v4,v574] (.node [v407,v0,v1,v2,v3,v123] .nil .nil) .nil) (.node [v620,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v121,v11,v0,v1,v2,v5] (.node [v621,v0,v1,v2,v4,v5] (.node [v111,v0,v1,v2,v274,v5] (.node [v111,v9,v1,v2,v4,v509] (.node [v111,v9,v0,v1,v2,v4] .nil .nil) .nil) (.node [v111,v0,v1,v2,v4,v5] .nil .nil)) (.node [v121,v151,v1,v4,v5,v426] (.node [v622,v1,v2,v4,v5,v187] (.node [v622,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v121,v163,v0,v2,v4,v5] .nil .nil))) (.node [v121,v0,v1,v2,v4,v5] (.node [v121,v0,v1,v2,v276,v5] (.node [v121,v0,v152,v2,v4,v5] (.node [v121,v9,v0,v1,v2,v4] .nil .nil) .nil) (.node [v121,v0,v1,v2,v4,v229] .nil .nil)) (.node [v120,v150,v0,v1,v4,v5] (.node [v120,v138,v2,v4,v5,v423] .nil .nil) (.node [v120,v11,v0,v1,v2,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrll : everyKey (rowOK 4 tree_4) tree_5lrlrll = true := by decide +kernel
def tree_5lrlrlr : BinaryTree (List W) := (.node [v39,v0,v1,v2,v4,v5] (.node [v623,v0,v1,v2,v4,v5] (.node [v624,v0,v1,v2,v4,v5] (.node [v120,v0,v1,v2,v4,v216] (.node [v120,v0,v1,v2,v275,v5] (.node [v120,v0,v1,v139,v4,v5] .nil .nil) .nil) (.node [v120,v0,v1,v2,v4,v5] .nil .nil)) (.node [v625,v0,v1,v2,v4,v5] (.node [v626,v0,v1,v2,v4,v5] (.node [v627,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v628,v0,v1,v2,v4,v5] .nil .nil))) (.node [v71,v0,v1,v2,v4,v511] (.node [v71,v0,v1,v2,v4] (.node [v71,v0,v1,v2,v3,v4] (.node [v71,v0,v1,v2,v75,v4] .nil .nil) .nil) (.node [v71,v0,v1,v2,v4,v5] .nil .nil)) (.node [v39,v0,v1,v2,v33,v5] (.node [v504,v0,v1,v2,v3,v4] (.node [v629,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v39,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v132,v0,v2,v133,v4,v5] (.node [v124,v0,v1,v2,v33,v439] (.node [v124,v6,v0,v1,v2,v4] (.node [v39,v0,v1,v2,v5] (.node [v39,v0,v1,v2,v439,v5] .nil .nil) .nil) (.node [v124,v11,v0,v1,v2,v3] .nil .nil)) (.node [v132,v6,v11,v1,v2,v5] (.node [v630,v0,v211,v3,v4,v5] (.node [v124,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v132,v6,v9,v1,v2,v4] .nil .nil))) (.node [v130,v131,v6,v0,v4,v5] (.node [v134,v6,v11,v1,v2,v5] (.node [v631,v0,v1,v2,v3,v5] (.node [v632,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v134,v0,v2,v3,v135,v5] .nil .nil)) (.node [v130,v131,v9,v0,v3,v4] (.node [v130,v131,v11,v0,v3,v5] .nil .nil) (.node [v130,v131,v0,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlr : everyKey (rowOK 4 tree_4) tree_5lrlrlr = true := by decide +kernel
def tree_5lrlrl : BinaryTree (List W) := .node [v120,v9,v0,v1,v2,v4] tree_5lrlrll tree_5lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by
  change (_ && everyKey _ tree_5lrlrll && everyKey _ tree_5lrlrlr) = true
  rw [ok_tree_5lrlrll, ok_tree_5lrlrlr]
  decide +kernel
def tree_5lrlrrl : BinaryTree (List W) := (.node [v138,v139,v3,v4,v5,v423] (.node [v136,v6,v9,v1,v2,v4] (.node [v130,v0,v633,v3,v4,v5] (.node [v130,v6,v9,v1,v2,v4] (.node [v130,v6,v11,v1,v2,v5] (.node [v130,v8,v0,v3,v4,v5] .nil .nil) .nil) (.node [v130,v0,v634,v3,v4,v5] .nil .nil)) (.node [v635,v0,v1,v3,v4,v5] (.node [v636,v0,v1,v3,v4,v5] (.node [v130,v0,v637,v3,v4,v5] .nil .nil) .nil) (.node [v576,v0,v1,v3,v4,v5] .nil .nil))) (.node [v138,v6,v2,v4,v5,v423] (.node [v138,v6,v11,v1,v2,v5] (.node [v138,v150,v3,v4,v5,v423] (.node [v136,v0,v2,v3,v4,v137] .nil .nil) .nil) (.node [v138,v6,v9,v1,v2,v4] .nil .nil)) (.node [v138,v9,v2,v3,v4,v423] (.node [v138,v11,v2,v3,v5,v423] (.node [v138,v11,v9,v1,v2,v3] .nil .nil) .nil) (.node [v138,v0,v139,v3,v4,v5] .nil .nil)))) (.node [v145,v6,v11,v1,v2,v5] (.node [v138,v2,v3,v4,v5,v187] (.node [v138,v2,v3,v275,v5,v423] (.node [v138,v2,v244,v4,v5,v423] (.node [v138,v2,v48,v3,v4,v5] .nil .nil) .nil) (.node [v138,v2,v3,v4,v216,v423] .nil .nil)) (.node [v638,v11,v1,v2,v3,v5] (.node [v639,v9,v1,v2,v3,v4] (.node [v138,v2,v3,v4,v5,v423] .nil .nil) .nil) (.node [v640,v6,v1,v2,v4,v5] .nil .nil))) (.node [v420,v6,v9,v1,v2,v4] (.node [v420,v40,v0,v1,v4,v5] (.node [v145,v0,v42,v1,v4,v5] (.node [v145,v6,v9,v1,v2,v4] .nil .nil) .nil) (.node [v420,v6,v11,v1,v2,v5] .nil .nil)) (.node [v420,v0,v166,v1,v4,v5] (.node [v420,v0,v42,v1,v4,v5] .nil .nil) (.node [v641,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrl : everyKey (rowOK 4 tree_4) tree_5lrlrrl = true := by decide +kernel
def tree_5lrlrrr : BinaryTree (List W) := (.node [v55,v13,v0,v1,v3,v4] (.node [v642,v0,v1,v3,v4,v5] (.node [v87,v0,v144,v1,v3,v5] (.node [v87,v6,v11,v1,v2,v5] (.node [v87,v12,v0,v1,v3,v5] (.node [v143,v0,v144,v1,v3,v5] .nil .nil) .nil) (.node [v87,v6,v9,v1,v2,v4] .nil .nil)) (.node [v87,v0,v1,v3,v643,v5] (.node [v87,v0,v1,v171,v3,v5] (.node [v87,v0,v644,v1,v3,v5] .nil .nil) .nil) (.node [v87,v0,v1,v3,v186,v5] .nil .nil))) (.node [v142,v9,v0,v1,v3,v4] (.node [v142,v6,v0,v1,v4,v5] (.node [v146,v0,v1,v3,v4,v5] (.node [v146,v11,v0,v1,v3,v5] .nil .nil) .nil) (.node [v142,v11,v0,v1,v3,v5] .nil .nil)) (.node [v147,v6,v9,v1,v2,v4] (.node [v142,v0,v1,v3,v4,v5] (.node [v142,v0,v266,v3,v267,v5] .nil .nil) .nil) (.node [v147,v0,v148,v1,v3,v4] .nil .nil)))) (.node [v141,v6,v0,v1,v4,v5] (.node [v55,v0,v1,v168,v3,v4] (.node [v55,v0,v148,v1,v3,v4] (.node [v55,v6,v9,v1,v2,v4] (.node [v55,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v55,v0,v645,v1,v3,v4] .nil .nil)) (.node [v149,v9,v0,v1,v3,v4] (.node [v55,v0,v1,v3,v4,v182] (.node [v55,v0,v1,v3,v4,v646] .nil .nil) .nil) (.node [v149,v0,v1,v3,v4,v5] .nil .nil))) (.node [v421,v424,v211,v3,v4,v5] (.node [v141,v0,v218,v3,v4,v219] (.node [v141,v9,v0,v1,v3,v4] (.node [v141,v11,v0,v1,v3,v5] .nil .nil) .nil) (.node [v141,v0,v1,v3,v4,v5] .nil .nil)) (.node [v421,v6,v9,v1,v2,v4] (.node [v421,v6,v11,v1,v2,v5] .nil .nil) (.node [v421,v6,v422,v1,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrr : everyKey (rowOK 4 tree_4) tree_5lrlrrr = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := .node [v143,v6,v11,v1,v2,v5] tree_5lrlrrl tree_5lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by
  change (_ && everyKey _ tree_5lrlrrl && everyKey _ tree_5lrlrrr) = true
  rw [ok_tree_5lrlrrl, ok_tree_5lrlrrr]
  decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v130,v647,v0,v3,v4,v5] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v648,v0,v1,v2,v4,v5] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrlll : BinaryTree (List W) := (.node [v150,v0,v1,v3,v275,v5] (.node [v421,v422,v1,v3,v277,v5] (.node [v421,v207,v422,v1,v3,v4] (.node [v421,v245,v422,v1,v3,v5] (.node [v421,v11,v422,v1,v3,v5] (.node [v421,v11,v9,v1,v2,v3] .nil .nil) .nil) (.node [v421,v9,v422,v1,v3,v4] .nil .nil)) (.node [v421,v422,v1,v3,v4,v5] (.node [v421,v649,v1,v3,v4,v5] (.node [v421,v0,v152,v3,v4,v5] .nil .nil) .nil) (.node [v421,v422,v1,v3,v4,v234] .nil .nil))) (.node [v421,v1,v3,v4,v5,v187] (.node [v421,v1,v51,v3,v4,v5] (.node [v421,v650,v1,v3,v4,v5] (.node [v421,v422,v1,v388,v4,v5] .nil .nil) .nil) (.node [v421,v1,v139,v3,v4,v5] .nil .nil)) (.node [v150,v9,v0,v1,v3,v4] (.node [v150,v11,v0,v1,v3,v5] (.node [v150,v6,v0,v1,v4,v5] .nil .nil) .nil) (.node [v150,v0,v1,v244,v4,v5] .nil .nil)))) (.node [v13,v0,v1,v222,v3,v4] (.node [v651,v0,v1,v3,v4,v5] (.node [v652,v0,v1,v3,v4,v5] (.node [v150,v0,v1,v3,v4,v5] (.node [v150,v0,v1,v3,v4,v216] .nil .nil) .nil) (.node [v653,v0,v1,v3,v4,v5] .nil .nil)) (.node [v654,v0,v1,v3,v4,v5] (.node [v655,v0,v1,v3,v4,v5] (.node [v656,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v657,v9,v1,v2,v3,v4] .nil .nil))) (.node [v658,v11,v1,v2,v3,v5] (.node [v13,v0,v1,v3,v4,v5] (.node [v13,v0,v1,v3,v4] (.node [v13,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v13,v0,v1,v3,v4,v223] .nil .nil)) (.node [v12,v0,v1,v3,v4,v5] (.node [v12,v0,v1,v2,v3,v5] (.node [v12,v0,v1,v270,v3,v5] .nil .nil) .nil) (.node [v12,v0,v1,v3,v271,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlll : everyKey (rowOK 4 tree_4) tree_5lrrlll = true := by decide +kernel
def tree_5lrrllr : BinaryTree (List W) := (.node [v151,v163,v3,v4,v5,v426] (.node [v154,v6,v9,v1,v2,v4] (.node [v40,v0,v1,v436,v4,v5] (.node [v40,v0,v1,v2,v4,v5] (.node [v40,v0,v1,v435,v4,v5] (.node [v659,v6,v1,v2,v4,v5] .nil .nil) .nil) (.node [v40,v0,v1,v3,v4,v5] .nil .nil)) (.node [v660,v0,v1,v2,v3,v4] (.node [v661,v0,v1,v2,v3,v5] (.node [v40,v0,v1,v4,v5] .nil .nil) .nil) (.node [v154,v6,v11,v1,v2,v5] .nil .nil))) (.node [v131,v6,v11,v1,v2,v5] (.node [v157,v0,v1,v3,v158,v5] (.node [v157,v6,v11,v1,v2,v5] (.node [v154,v0,v1,v43,v4,v5] .nil .nil) .nil) (.node [v131,v8,v0,v3,v4,v5] .nil .nil)) (.node [v155,v6,v9,v1,v2,v4] (.node [v131,v0,v662,v3,v4,v5] (.node [v131,v6,v9,v1,v2,v4] .nil .nil) .nil) (.node [v155,v0,v1,v3,v4,v156] .nil .nil)))) (.node [v151,v1,v3,v276,v5,v426] (.node [v151,v9,v1,v3,v4,v426] (.node [v151,v6,v1,v4,v5,v426] (.node [v151,v6,v9,v1,v2,v4] (.node [v151,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v151,v11,v1,v3,v5,v426] .nil .nil)) (.node [v151,v1,v51,v3,v4,v5] (.node [v151,v152,v3,v4,v5,v426] (.node [v151,v0,v152,v3,v4,v5] .nil .nil) .nil) (.node [v151,v1,v153,v4,v5,v426] .nil .nil))) (.node [v663,v11,v1,v2,v3,v5] (.node [v151,v1,v3,v4,v5,v426] (.node [v151,v1,v3,v4,v5,v187] (.node [v151,v1,v3,v4,v229,v426] .nil .nil) .nil) (.node [v664,v9,v1,v2,v3,v4] .nil .nil)) (.node [v161,v6,v11,v1,v2,v5] (.node [v665,v6,v1,v2,v4,v5] .nil .nil) (.node [v161,v6,v9,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllr : everyKey (rowOK 4 tree_4) tree_5lrrllr = true := by decide +kernel
def tree_5lrrll : BinaryTree (List W) := .node [v12,v0,v1,v3,v5] tree_5lrrlll tree_5lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by
  change (_ && everyKey _ tree_5lrrlll && everyKey _ tree_5lrrllr) = true
  rw [ok_tree_5lrrlll, ok_tree_5lrrllr]
  decide +kernel
def tree_5lrrlrl : BinaryTree (List W) := (.node [v164,v6,v9,v1,v2,v4] (.node [v159,v0,v160,v2,v3,v5] (.node [v417,v0,v162,v2,v4,v5] (.node [v417,v6,v11,v1,v2,v5] (.node [v417,v30,v0,v2,v4,v5] (.node [v161,v0,v1,v43,v4,v5] .nil .nil) .nil) (.node [v417,v6,v9,v1,v2,v4] .nil .nil)) (.node [v666,v0,v1,v2,v4,v5] (.node [v417,v0,v1,v43,v4,v5] (.node [v417,v0,v667,v2,v4,v5] .nil .nil) .nil) (.node [v159,v6,v11,v1,v2,v5] .nil .nil))) (.node [v89,v0,v160,v2,v3,v5] (.node [v89,v6,v9,v1,v2,v4] (.node [v89,v6,v11,v1,v2,v5] (.node [v89,v14,v0,v2,v3,v5] .nil .nil) .nil) (.node [v89,v32,v1,v2,v3,v5] .nil .nil)) (.node [v89,v0,v1,v2,v3,v167] (.node [v89,v0,v668,v2,v3,v5] (.node [v89,v0,v669,v2,v3,v5] .nil .nil) .nil) (.node [v89,v0,v1,v2,v3,v128] .nil .nil)))) (.node [v57,v0,v1,v2,v3,v122] (.node [v57,v74,v1,v2,v3,v4] (.node [v57,v6,v11,v1,v2,v5] (.node [v57,v10,v0,v2,v3,v4] (.node [v164,v0,v165,v2,v3,v4] .nil .nil) .nil) (.node [v57,v6,v9,v1,v2,v4] .nil .nil)) (.node [v57,v0,v670,v2,v3,v4] (.node [v57,v0,v671,v2,v3,v4] (.node [v57,v0,v165,v2,v3,v4] .nil .nil) .nil) (.node [v57,v0,v1,v2,v3,v169] .nil .nil))) (.node [v424,v11,v425,v2,v3,v5] (.node [v424,v6,v425,v2,v4,v5] (.node [v424,v6,v9,v1,v2,v4] (.node [v424,v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v424,v324,v425,v2,v4,v5] .nil .nil)) (.node [v424,v9,v425,v2,v3,v4] (.node [v424,v250,v425,v2,v3,v5] .nil .nil) (.node [v424,v208,v425,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrl : everyKey (rowOK 4 tree_4) tree_5lrrlrl = true := by decide +kernel
def tree_5lrrlrr : BinaryTree (List W) := (.node [v672,v0,v2,v3,v4,v5] (.node [v163,v6,v0,v2,v4,v5] (.node [v424,v425,v2,v389,v4,v5] (.node [v424,v425,v2,v3,v4,v233] (.node [v424,v425,v2,v3,v4,v5] (.node [v424,v673,v2,v3,v4,v5] .nil .nil) .nil) (.node [v424,v425,v2,v3,v283,v5] .nil .nil)) (.node [v424,v2,v48,v3,v4,v5] (.node [v424,v152,v2,v3,v4,v5] (.node [v424,v674,v2,v3,v4,v5] .nil .nil) .nil) (.node [v424,v2,v3,v4,v5,v187] .nil .nil))) (.node [v163,v0,v2,v3,v4,v229] (.node [v163,v0,v2,v153,v4,v5] (.node [v163,v9,v0,v2,v3,v4] (.node [v163,v11,v0,v2,v3,v5] .nil .nil) .nil) (.node [v163,v0,v2,v3,v276,v5] .nil .nil)) (.node [v675,v0,v2,v3,v4,v5] (.node [v676,v0,v1,v2,v3,v296] (.node [v163,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v677,v0,v2,v3,v4,v5] .nil .nil)))) (.node [v14,v0,v266,v2,v3,v5] (.node [v10,v0,v1,v2,v3,v4] (.node [v678,v9,v1,v2,v3,v4] (.node [v679,v0,v2,v3,v4,v5] (.node [v680,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v10,v0,v218,v2,v3,v4] .nil .nil)) (.node [v10,v0,v2,v3,v4,v219] (.node [v10,v0,v2,v3,v4,v5] (.node [v10,v0,v2,v3,v4] .nil .nil) .nil) (.node [v681,v11,v1,v2,v3,v5] .nil .nil))) (.node [v682,v0,v1,v2,v3,v5] (.node [v14,v0,v2,v3,v267,v5] (.node [v14,v0,v2,v3,v4,v5] (.node [v14,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v14,v0,v2,v3,v5] .nil .nil)) (.node [v578,v0,v1,v2,v3,v5] (.node [v173,v0,v1,v2,v3,v5] .nil .nil) (.node [v683,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrr : everyKey (rowOK 4 tree_4) tree_5lrrlrr = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := .node [v424,v0,v139,v3,v4,v5] tree_5lrrlrl tree_5lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by
  change (_ && everyKey _ tree_5lrrlrl && everyKey _ tree_5lrrlrr) = true
  rw [ok_tree_5lrrlrl, ok_tree_5lrrlrr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v161,v0,v162,v2,v4,v5] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrll : BinaryTree (List W) := (.node [v176,v11,v0,v1,v2,v3] (.node [v172,v176,v0,v1,v2,v3] (.node [v30,v0,v2,v3,v4,v5] (.node [v30,v0,v433,v2,v4,v5] (.node [v684,v6,v1,v2,v4,v5] (.node [v577,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v30,v0,v1,v2,v4,v5] .nil .nil)) (.node [v685,v0,v1,v2,v3,v5] (.node [v30,v0,v2,v4,v5] (.node [v30,v0,v2,v434,v4,v5] .nil .nil) .nil) (.node [v686,v0,v1,v2,v3,v5] .nil .nil))) (.node [v172,v0,v1,v2,v3,v178] (.node [v172,v0,v433,v2,v434,v5] (.node [v172,v9,v0,v1,v2,v3] (.node [v172,v6,v0,v1,v2,v5] .nil .nil) .nil) (.node [v172,v0,v1,v2,v3,v5] .nil .nil)) (.node [v687,v0,v1,v2,v3,v4] (.node [v688,v0,v1,v2,v3,v4] (.node [v689,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v176,v6,v0,v1,v2,v4] .nil .nil)))) (.node [v243,v6,v1,v2,v4,v5] (.node [v8,v0,v211,v3,v4,v5] (.node [v176,v0,v1,v2,v3,v177] (.node [v176,v0,v1,v2,v3,v4] (.node [v176,v0,v433,v2,v434,v4] .nil .nil) .nil) (.node [v690,v0,v1,v2,v3,v4] .nil .nil)) (.node [v8,v0,v212,v3,v4,v5] (.node [v8,v0,v2,v3,v4,v5] (.node [v8,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v8,v0,v3,v4,v5] .nil .nil))) (.node [v191,v0,v1,v2,v192,v5] (.node [v191,v6,v9,v1,v2,v4] (.node [v191,v6,v11,v1,v2,v5] (.node [v243,v0,v211,v3,v4,v5] .nil .nil) .nil) (.node [v191,v0,v1,v2,v691,v5] .nil .nil)) (.node [v692,v0,v1,v2,v3,v4] (.node [v191,v0,v1,v2,v439,v5] .nil .nil) (.node [v189,v6,v11,v1,v2,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrll : everyKey (rowOK 4 tree_4) tree_5lrrrll = true := by decide +kernel
def tree_5lrrrlr : BinaryTree (List W) := (.node [v6,v6,v11,v1,v2,v5] (.node [v180,v184,v0,v1,v2,v4] (.node [v188,v0,v1,v2,v4,v5] (.node [v189,v0,v1,v2,v4,v511] (.node [v189,v0,v1,v2,v4,v193] (.node [v189,v0,v1,v2,v693,v4] .nil .nil) .nil) (.node [v188,v183,v1,v2,v4,v5] .nil .nil)) (.node [v180,v181,v0,v1,v2,v5] (.node [v694,v0,v1,v2,v4,v5] (.node [v695,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v180,v11,v0,v1,v2,v5] .nil .nil))) (.node [v180,v0,v1,v2,v4,v5] (.node [v180,v0,v211,v212,v4,v5] (.node [v180,v9,v0,v1,v2,v4] (.node [v180,v183,v1,v2,v4,v5] .nil .nil) .nil) (.node [v180,v0,v166,v1,v4,v5] .nil .nil)) (.node [v180,v0,v1,v436,v4,v5] (.node [v180,v0,v1,v2,v186,v5] (.node [v180,v0,v1,v2,v4,v182] .nil .nil) .nil) (.node [v180,v1,v2,v4,v5,v187] .nil .nil)))) (.node [v6,v11,v9,v1,v2,v3] (.node [v6,v181,v0,v1,v2,v5] (.node [v6,v198,v9,v1,v2,v4] (.node [v6,v198,v11,v1,v2,v5] (.node [v6,v6,v9,v1,v2,v4] .nil .nil) .nil) (.node [v6,v198,v1,v2,v4,v5] .nil .nil)) (.node [v6,v11,v9,v0,v1,v2] (.node [v6,v11,v32,v1,v2,v5] (.node [v6,v11,v11,v1,v2,v5] .nil .nil) .nil) (.node [v6,v11,v9,v1,v2] .nil .nil))) (.node [v6,v11,v0,v1,v43,v5] (.node [v6,v11,v0,v42,v1,v5] (.node [v6,v11,v9,v1,v2,v5] (.node [v6,v11,v9,v1,v2,v4] .nil .nil) .nil) (.node [v6,v11,v0,v1,v2,v5] .nil .nil)) (.node [v6,v11,v573,v1,v2,v5] (.node [v6,v11,v418,v1,v2,v5] .nil .nil) (.node [v6,v11,v413,v1,v2,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrlr : everyKey (rowOK 4 tree_4) tree_5lrrrlr = true := by decide +kernel
def tree_5lrrrl : BinaryTree (List W) := .node [v189,v6,v9,v1,v2,v4] tree_5lrrrll tree_5lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by
  change (_ && everyKey _ tree_5lrrrll && everyKey _ tree_5lrrrlr) = true
  rw [ok_tree_5lrrrll, ok_tree_5lrrrlr]
  decide +kernel
def tree_5lrrrrl : BinaryTree (List W) := (.node [v6,v11,v1,v2,v212,v5] (.node [v6,v11,v42,v1,v4,v5] (.node [v6,v11,v144,v1,v2,v5] (.node [v6,v11,v211,v1,v2,v5] (.node [v6,v11,v425,v1,v2,v5] (.node [v6,v11,v422,v1,v2,v5] .nil .nil) .nil) (.node [v6,v11,v160,v1,v2,v5] .nil .nil)) (.node [v6,v11,v42,v1,v2,v5] (.node [v6,v11,v162,v1,v2,v5] (.node [v6,v11,v35,v1,v2,v5] .nil .nil) .nil) (.node [v6,v11,v42,v1,v3,v5] .nil .nil))) (.node [v6,v11,v266,v1,v2,v5] (.node [v6,v11,v37,v1,v2,v5] (.node [v6,v11,v69,v1,v2,v5] (.node [v6,v11,v42,v1,v5] .nil .nil) .nil) (.node [v6,v11,v433,v1,v2,v5] .nil .nil)) (.node [v6,v11,v1,v270,v2,v5] (.node [v6,v11,v1,v435,v2,v5] (.node [v6,v11,v218,v1,v2,v5] .nil .nil) .nil) (.node [v6,v11,v1,v222,v2,v5] .nil .nil)))) (.node [v6,v11,v1,v2,v296,v5] (.node [v6,v11,v1,v2,v427,v5] (.node [v6,v11,v1,v2,v3,v5] (.node [v6,v11,v1,v2,v75,v5] (.node [v6,v11,v1,v2,v33,v5] .nil .nil) .nil) (.node [v6,v11,v1,v2,v691,v5] .nil .nil)) (.node [v6,v11,v1,v2,v43,v5] (.node [v6,v11,v1,v2,v434,v5] (.node [v6,v11,v1,v2,v133,v5] .nil .nil) .nil) (.node [v6,v11,v1,v2,v436,v5] .nil .nil))) (.node [v6,v11,v1,v2,v267,v5] (.node [v6,v11,v1,v2,v428,v5] (.node [v6,v11,v1,v2,v192,v5] (.node [v6,v11,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v11,v1,v2,v135,v5] .nil .nil)) (.node [v6,v11,v1,v2,v271,v5] (.node [v6,v11,v1,v2,v158,v5] .nil .nil) (.node [v6,v11,v1,v2,v439,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrrl = true := by decide +kernel
def tree_5lrrrrr : BinaryTree (List W) := (.node [v6,v41,v1,v2,v5] (.node [v6,v11,v1,v3,v43,v5] (.node [v6,v11,v1,v2,v5,v223] (.node [v6,v11,v1,v2,v5,v509] (.node [v6,v11,v1,v2,v5,v200] (.node [v6,v11,v1,v2,v5,v193] .nil .nil) .nil) (.node [v6,v11,v1,v2,v5,v219] .nil .nil)) (.node [v6,v11,v1,v2,v5,v426] (.node [v6,v11,v1,v2,v5,v199] (.node [v6,v11,v1,v2,v5,v511] .nil .nil) .nil) (.node [v6,v11,v1,v2,v5,v423] .nil .nil))) (.node [v6,v61,v1,v2,v4,v5] (.node [v6,v250,v0,v1,v2,v5] (.node [v6,v11,v1,v43,v5] (.node [v6,v11,v1,v43,v4,v5] .nil .nil) .nil) (.node [v6,v245,v0,v1,v2,v5] .nil .nil)) (.node [v6,v41,v1,v2,v3,v5] (.node [v6,v41,v412,v1,v2,v5] (.node [v6,v41,v0,v1,v2,v5] .nil .nil) .nil) (.node [v6,v41,v1,v2,v4,v5] .nil .nil)))) (.node [v6,v9,v74,v1,v2,v4] (.node [v6,v507,v1,v2,v4,v5] (.node [v6,v505,v1,v2,v4,v5] (.node [v6,v506,v1,v2,v4,v5] (.node [v6,v335,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v508,v1,v2,v4,v5] .nil .nil)) (.node [v6,v32,v1,v2,v4,v5] (.node [v6,v183,v1,v2,v4,v5] (.node [v6,v184,v0,v1,v2,v4] .nil .nil) .nil) (.node [v6,v9,v9,v1,v2,v4] .nil .nil))) (.node [v6,v9,v575,v1,v2,v4] (.node [v6,v9,v0,v1,v43,v4] (.node [v6,v9,v0,v1,v2,v4] (.node [v6,v9,v0,v42,v1,v4] .nil .nil) .nil) (.node [v6,v9,v418,v1,v2,v4] .nil .nil)) (.node [v6,v9,v73,v1,v2,v4] (.node [v6,v9,v413,v1,v2,v4] .nil .nil) (.node [v6,v9,v412,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrrr = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := .node [v6,v11,v1,v2,v5] tree_5lrrrrl tree_5lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by
  change (_ && everyKey _ tree_5lrrrrl && everyKey _ tree_5lrrrrr) = true
  rw [ok_tree_5lrrrrl, ok_tree_5lrrrrr]
  decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v6,v11,v412,v1,v2,v5] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v175,v0,v1,v2,v3,v4] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v421,v331,v422,v1,v4,v5] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v102,v6,v1,v2,v4,v5] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rlllll : BinaryTree (List W) := (.node [v6,v9,v1,v2,v75,v4] (.node [v6,v9,v69,v1,v2,v4] (.node [v6,v9,v162,v1,v2,v4] (.node [v6,v9,v148,v1,v2,v4] (.node [v6,v9,v165,v1,v2,v4] (.node [v6,v9,v425,v1,v2,v4] .nil .nil) .nil) (.node [v6,v9,v211,v1,v2,v4] .nil .nil)) (.node [v6,v9,v42,v1,v4] (.node [v6,v9,v42,v1,v3,v4] (.node [v6,v9,v42,v1,v2,v4] .nil .nil) .nil) (.node [v6,v9,v42,v1,v4,v5] .nil .nil))) (.node [v6,v9,v1,v435,v2,v4] (.node [v6,v9,v266,v1,v2,v4] (.node [v6,v9,v433,v1,v2,v4] (.node [v6,v9,v37,v1,v2,v4] .nil .nil) .nil) (.node [v6,v9,v218,v1,v2,v4] .nil .nil)) (.node [v6,v9,v1,v2,v212,v4] (.node [v6,v9,v1,v222,v2,v4] (.node [v6,v9,v1,v270,v2,v4] .nil .nil) .nil) (.node [v6,v9,v1,v2,v33,v4] .nil .nil)))) (.node [v6,v9,v1,v2,v4,v192] (.node [v6,v9,v1,v2,v434,v4] (.node [v6,v9,v1,v2,v427,v4] (.node [v6,v9,v1,v2,v693,v4] (.node [v6,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v6,v9,v1,v2,v133,v4] .nil .nil)) (.node [v6,v9,v1,v2,v296,v4] (.node [v6,v9,v1,v2,v436,v4] (.node [v6,v9,v1,v2,v43,v4] .nil .nil) .nil) (.node [v6,v9,v1,v2,v4] .nil .nil))) (.node [v6,v9,v1,v2,v4,v439] (.node [v6,v9,v1,v2,v4,v267] (.node [v6,v9,v1,v2,v4,v428] (.node [v6,v9,v1,v2,v4,v201] .nil .nil) .nil) (.node [v6,v9,v1,v2,v4,v271] .nil .nil)) (.node [v6,v9,v1,v2,v4,v509] (.node [v6,v9,v1,v2,v4,v193] (.node [v6,v9,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v9,v1,v2,v4,v137] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllll : everyKey (rowOK 4 tree_4) tree_5rlllll = true := by decide +kernel
def tree_5rllllr : BinaryTree (List W) := (.node [v6,v0,v78,v1,v2,v4] (.node [v6,v208,v0,v1,v2,v4] (.node [v6,v9,v1,v2,v4,v426] (.node [v6,v9,v1,v2,v4,v511] (.node [v6,v9,v1,v2,v4,v223] (.node [v6,v9,v1,v2,v4,v156] .nil .nil) .nil) (.node [v6,v9,v1,v2,v4,v199] .nil .nil)) (.node [v6,v9,v1,v43,v4] (.node [v6,v9,v1,v3,v43,v4] (.node [v6,v9,v1,v2,v4,v423] .nil .nil) .nil) (.node [v6,v9,v1,v43,v4,v5] .nil .nil))) (.node [v6,v432,v1,v2,v4,v5] (.node [v6,v323,v1,v2,v4,v5] (.node [v6,v96,v1,v2,v4,v5] (.node [v6,v207,v0,v1,v2,v4] .nil .nil) .nil) (.node [v6,v429,v1,v2,v4,v5] .nil .nil)) (.node [v6,v74,v1,v2,v4,v5] (.node [v6,v430,v1,v2,v4,v5] (.node [v6,v431,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v85,v1,v2,v4,v5] .nil .nil)))) (.node [v6,v0,v215,v1,v4,v5] (.node [v6,v0,v209,v2,v4,v5] (.node [v6,v0,v211,v212,v4,v5] (.node [v6,v0,v204,v1,v2,v4] (.node [v6,v0,v264,v1,v2,v5] .nil .nil) .nil) (.node [v6,v0,v210,v2,v4,v5] .nil .nil)) (.node [v6,v0,v214,v1,v4,v5] (.node [v6,v0,v166,v1,v4,v5] (.node [v6,v0,v42,v1,v4,v5] .nil .nil) .nil) (.node [v6,v0,v213,v1,v4,v5] .nil .nil))) (.node [v6,v0,v152,v2,v4,v5] (.node [v6,v0,v266,v2,v267,v5] (.node [v6,v0,v242,v1,v2,v4] (.node [v6,v0,v265,v1,v2,v5] .nil .nil) .nil) (.node [v6,v0,v218,v2,v4,v219] .nil .nil)) (.node [v6,v0,v1,v217,v4,v5] (.node [v6,v0,v1,v270,v271,v5] .nil .nil) (.node [v6,v0,v1,v171,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllr : everyKey (rowOK 4 tree_4) tree_5rllllr = true := by decide +kernel
def tree_5rllll : BinaryTree (List W) := .node [v6,v9,v1,v2,v4,v219] tree_5rlllll tree_5rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by
  change (_ && everyKey _ tree_5rlllll && everyKey _ tree_5rllllr) = true
  rw [ok_tree_5rlllll, ok_tree_5rllllr]
  decide +kernel
def tree_5rlllrl : BinaryTree (List W) := (.node [v6,v0,v1,v2,v4,v229] (.node [v6,v0,v1,v2,v169,v5] (.node [v6,v0,v1,v2,v272,v5] (.node [v6,v0,v1,v224,v4,v5] (.node [v6,v0,v1,v168,v4,v5] (.node [v6,v0,v1,v221,v4,v5] .nil .nil) .nil) (.node [v6,v0,v1,v139,v4,v5] .nil .nil)) (.node [v6,v0,v1,v2,v79,v4] (.node [v6,v0,v1,v2,v45,v5] (.node [v6,v0,v1,v2,v227,v4] .nil .nil) .nil) (.node [v6,v0,v1,v2,v296,v199] .nil .nil))) (.node [v6,v0,v1,v2,v275,v5] (.node [v6,v0,v1,v2,v122,v5] (.node [v6,v0,v1,v2,v274,v5] (.node [v6,v0,v1,v2,v273,v5] .nil .nil) .nil) (.node [v6,v0,v1,v2,v276,v5] .nil .nil)) (.node [v6,v0,v1,v2,v4,v228] (.node [v6,v0,v1,v2,v4,v225] (.node [v6,v0,v1,v2,v4,v167] .nil .nil) .nil) (.node [v6,v0,v1,v2,v4,v128] .nil .nil)))) (.node [v6,v0,v1,v2,v4,v182] (.node [v6,v0,v1,v2,v4,v232] (.node [v6,v0,v1,v2,v4,v174] (.node [v6,v0,v1,v2,v4,v5] (.node [v6,v0,v1,v2,v4,v216] .nil .nil) .nil) (.node [v6,v0,v1,v2,v4,v231] .nil .nil)) (.node [v6,v0,v1,v2,v4,v234] (.node [v6,v0,v1,v2,v4,v235] (.node [v6,v0,v1,v2,v4,v230] .nil .nil) .nil) (.node [v6,v0,v1,v2,v4,v233] .nil .nil))) (.node [v6,v0,v1,v2,v279,v5] (.node [v6,v0,v1,v2,v170,v5] (.node [v6,v0,v1,v2,v4,v127] (.node [v6,v0,v1,v2,v4,v178] .nil .nil) .nil) (.node [v6,v0,v1,v2,v280,v5] .nil .nil)) (.node [v6,v0,v1,v2,v281,v5] (.node [v6,v0,v1,v2,v278,v5] .nil .nil) (.node [v6,v0,v1,v2,v277,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrl : everyKey (rowOK 4 tree_4) tree_5rlllrl = true := by decide +kernel
def tree_5rlllrr : BinaryTree (List W) := (.node [v6,v516,v1,v2,v4,v5] (.node [v6,v0,v1,v284,v4,v5] (.node [v6,v0,v1,v239,v4,v5] (.node [v6,v0,v1,v2,v123,v5] (.node [v6,v0,v1,v2,v177,v5] (.node [v6,v0,v1,v2,v186,v5] .nil .nil) .nil) (.node [v6,v0,v1,v238,v4,v5] .nil .nil)) (.node [v6,v0,v1,v240,v4,v5] (.node [v6,v0,v1,v179,v4,v5] (.node [v6,v0,v1,v237,v4,v5] .nil .nil) .nil) (.node [v6,v0,v1,v241,v4,v5] .nil .nil))) (.node [v6,v696,v1,v2,v4,v5] (.node [v6,v0,v2,v247,v4,v5] (.node [v6,v0,v2,v248,v4,v5] (.node [v6,v0,v1,v43,v4,v5] .nil .nil) .nil) (.node [v6,v697,v1,v2,v4,v5] .nil .nil)) (.node [v6,v446,v1,v2,v4,v5] (.node [v6,v447,v1,v2,v4,v5] (.node [v6,v448,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v449,v1,v2,v4,v5] .nil .nil)))) (.node [v6,v413,v42,v1,v4,v5] (.node [v6,v519,v1,v2,v4,v5] (.node [v6,v78,v1,v2,v4] (.node [v6,v78,v1,v2,v3,v4] (.node [v6,v78,v413,v1,v2,v4] .nil .nil) .nil) (.node [v6,v78,v1,v2,v4,v5] .nil .nil)) (.node [v6,v50,v1,v2,v4,v5] (.node [v6,v520,v1,v2,v4,v5] (.node [v6,v518,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v698,v1,v2,v4,v5] .nil .nil))) (.node [v6,v129,v1,v2,v4,v5] (.node [v6,v413,v1,v43,v4,v5] (.node [v6,v413,v1,v2,v4,v235] (.node [v6,v413,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v73,v1,v2,v4,v5] .nil .nil)) (.node [v6,v412,v1,v2,v4,v5] (.node [v6,v412,v42,v1,v4,v5] .nil .nil) (.node [v6,v412,v1,v2,v281,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrr : everyKey (rowOK 4 tree_4) tree_5rlllrr = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := .node [v6,v0,v1,v2,v283,v5] tree_5rlllrl tree_5rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by
  change (_ && everyKey _ tree_5rlllrl && everyKey _ tree_5rlllrr) = true
  rw [ok_tree_5rlllrl, ok_tree_5rlllrr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v6,v0,v1,v222,v4,v223] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrll : BinaryTree (List W) := (.node [v6,v1,v2,v699,v4,v5] (.node [v6,v1,v2,v3,v45,v5] (.node [v6,v523,v1,v2,v4,v5] (.node [v6,v700,v1,v2,v4,v5] (.node [v6,v453,v1,v2,v4,v5] (.node [v6,v110,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v524,v1,v2,v4,v5] .nil .nil)) (.node [v6,v35,v1,v2,v4,v5] (.node [v6,v451,v1,v2,v4,v5] (.node [v6,v452,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v42,v1,v427,v4,v5] .nil .nil))) (.node [v6,v1,v2,v701,v4,v5] (.node [v6,v1,v2,v45,v4,v5] (.node [v6,v1,v2,v45,v427,v5] (.node [v6,v1,v2,v3,v79,v4] .nil .nil) .nil) (.node [v6,v1,v2,v45,v5] .nil .nil)) (.node [v6,v1,v2,v79,v4] (.node [v6,v1,v2,v79,v427,v4] (.node [v6,v1,v2,v691,v4,v5] .nil .nil) .nil) (.node [v6,v1,v2,v79,v4,v5] .nil .nil)))) (.node [v6,v1,v2,v386,v4,v5] (.node [v6,v1,v2,v349,v4,v5] (.node [v6,v1,v2,v702,v4,v5] (.node [v6,v1,v2,v703,v4,v5] (.node [v6,v1,v2,v693,v4,v5] .nil .nil) .nil) (.node [v6,v1,v2,v427,v4,v5] .nil .nil)) (.node [v6,v1,v2,v357,v4,v5] (.node [v6,v1,v2,v387,v4,v5] (.node [v6,v1,v2,v343,v4,v5] .nil .nil) .nil) (.node [v6,v1,v2,v352,v4,v5] .nil .nil))) (.node [v326,v0,v1,v2,v4,v5] (.node [v327,v0,v1,v2,v4,v5] (.node [v6,v1,v427,v43,v4,v5] (.node [v6,v1,v2,v4,v5,v187] .nil .nil) .nil) (.node [v704,v0,v1,v2,v4,v5] .nil .nil)) (.node [v705,v0,v1,v2,v4,v5] (.node [v706,v0,v1,v2,v4,v5] (.node [v707,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v325,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrll : everyKey (rowOK 4 tree_4) tree_5rllrll = true := by decide +kernel
def tree_5rllrlr : BinaryTree (List W) := (.node [v331,v0,v1,v2,v277,v5] (.node [v708,v0,v1,v2,v4,v5] (.node [v324,v0,v709,v1,v4,v5] (.node [v324,v9,v0,v1,v2,v4] (.node [v324,v250,v0,v1,v2,v5] (.node [v324,v11,v0,v1,v2,v5] .nil .nil) .nil) (.node [v324,v208,v0,v1,v2,v4] .nil .nil)) (.node [v324,v0,v1,v2,v283,v5] (.node [v324,v0,v1,v2,v4,v233] (.node [v324,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v324,v0,v1,v710,v4,v5] .nil .nil))) (.node [v331,v9,v0,v1,v2,v4] (.node [v331,v11,v0,v1,v2,v5] (.node [v329,v0,v1,v2,v4,v5] (.node [v330,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v331,v245,v0,v1,v2,v5] .nil .nil)) (.node [v331,v0,v1,v2,v4,v5] (.node [v331,v0,v42,v1,v4,v5] (.node [v331,v207,v0,v1,v2,v4] .nil .nil) .nil) (.node [v331,v0,v1,v2,v4,v234] .nil .nil)))) (.node [v44,v41,v0,v1,v2,v5] (.node [v53,v9,v1,v2,v3,v4] (.node [v711,v0,v1,v2,v4,v5] (.node [v712,v0,v1,v2,v4,v5] (.node [v331,v0,v1,v436,v4,v5] .nil .nil) .nil) (.node [v53,v11,v1,v2,v3,v5] .nil .nil)) (.node [v713,v0,v1,v2,v4,v5] (.node [v333,v0,v1,v2,v4,v5] (.node [v334,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v44,v11,v0,v1,v2,v5] .nil .nil))) (.node [v714,v0,v1,v2,v4,v5] (.node [v44,v0,v1,v2,v281,v5] (.node [v44,v0,v1,v2,v4,v5] (.node [v44,v9,v0,v1,v2,v4] .nil .nil) .nil) (.node [v715,v0,v1,v2,v4,v5] .nil .nil)) (.node [v716,v0,v1,v2,v3,v5] (.node [v717,v0,v1,v2,v4,v5] .nil .nil) (.node [v91,v11,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlr : everyKey (rowOK 4 tree_4) tree_5rllrlr = true := by decide +kernel
def tree_5rllrl : BinaryTree (List W) := .node [v328,v0,v1,v2,v4,v5] tree_5rllrll tree_5rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by
  change (_ && everyKey _ tree_5rllrll && everyKey _ tree_5rllrlr) = true
  rw [ok_tree_5rllrll, ok_tree_5rllrlr]
  decide +kernel
def tree_5rllrrl : BinaryTree (List W) := (.node [v584,v9,v1,v2,v3,v4] (.node [v718,v0,v1,v2,v4,v5] (.node [v77,v11,v0,v1,v2,v5] (.node [v337,v0,v1,v2,v4,v5] (.node [v336,v0,v1,v2,v4,v5] (.node [v332,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v719,v0,v1,v2,v4,v5] .nil .nil)) (.node [v77,v0,v1,v2,v4,v5] (.node [v77,v0,v78,v1,v2,v4] (.node [v77,v9,v0,v1,v2,v4] .nil .nil) .nil) (.node [v77,v0,v1,v2,v4,v235] .nil .nil))) (.node [v583,v9,v1,v2,v3,v4] (.node [v720,v0,v1,v2,v4,v5] (.node [v721,v0,v1,v2,v4,v5] (.node [v722,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v583,v11,v1,v2,v3,v5] .nil .nil)) (.node [v582,v9,v1,v2,v3,v4] (.node [v582,v11,v1,v2,v3,v5] (.node [v583,v422,v1,v3,v4,v5] .nil .nil) .nil) (.node [v584,v11,v1,v2,v3,v5] .nil .nil)))) (.node [v723,v0,v1,v2,v3,v5] (.node [v198,v0,v1,v2,v3,v200] (.node [v339,v1,v3,v4,v5,v426] (.node [v339,v9,v1,v2,v3,v4] (.node [v339,v11,v1,v2,v3,v5] .nil .nil) .nil) (.node [v198,v0,v1,v2,v3,v201] .nil .nil)) (.node [v197,v9,v0,v1,v2,v3] (.node [v202,v0,v1,v2,v3,v5] (.node [v198,v0,v1,v2,v3,v199] .nil .nil) .nil) (.node [v197,v0,v1,v2,v3,v5] .nil .nil))) (.node [v724,v0,v1,v2,v3,v5] (.node [v194,v183,v1,v2,v3,v5] (.node [v203,v0,v1,v2,v3,v5] (.node [v203,v74,v1,v2,v3,v5] .nil .nil) .nil) (.node [v194,v0,v1,v2,v3,v5] .nil .nil)) (.node [v181,v184,v0,v1,v2,v3] (.node [v725,v0,v1,v2,v3,v5] .nil .nil) (.node [v181,v183,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrl : everyKey (rowOK 4 tree_4) tree_5rllrrl = true := by decide +kernel
def tree_5rllrrr : BinaryTree (List W) := (.node [v11,v432,v1,v2,v3,v5] (.node [v11,v9,v0,v1,v2,v3] (.node [v181,v1,v2,v3,v5,v187] (.node [v181,v0,v1,v2,v3,v182] (.node [v181,v0,v1,v2,v3,v5] (.node [v181,v0,v211,v212,v3,v5] .nil .nil) .nil) (.node [v181,v0,v1,v2,v185,v5] .nil .nil)) (.node [v11,v183,v1,v2,v3,v5] (.node [v11,v184,v0,v1,v2,v3] (.node [v11,v206,v0,v1,v2,v3] .nil .nil) .nil) (.node [v11,v32,v1,v2,v3,v5] .nil .nil))) (.node [v11,v9,v1,v2,v3,v426] (.node [v11,v9,v1,v2,v3,v428] (.node [v11,v9,v425,v1,v2,v3] (.node [v11,v9,v418,v1,v2,v3] .nil .nil) .nil) (.node [v11,v9,v1,v2,v3,v509] .nil .nil)) (.node [v11,v96,v1,v2,v3,v5] (.node [v11,v207,v0,v1,v2,v3] (.node [v11,v208,v0,v1,v2,v3] .nil .nil) .nil) (.node [v11,v429,v1,v2,v3,v5] .nil .nil)))) (.node [v11,v0,v433,v2,v434,v5] (.node [v11,v0,v209,v2,v3,v5] (.node [v11,v0,v204,v1,v2,v3] (.node [v11,v0,v78,v1,v2,v3] (.node [v11,v74,v1,v2,v3,v5] .nil .nil) .nil) (.node [v11,v0,v211,v212,v3,v5] .nil .nil)) (.node [v11,v0,v215,v1,v3,v5] (.node [v11,v0,v166,v1,v3,v5] (.node [v11,v0,v42,v1,v3,v5] .nil .nil) .nil) (.node [v11,v0,v242,v1,v2,v3] .nil .nil))) (.node [v11,v0,v1,v171,v3,v5] (.node [v11,v0,v1,v435,v436,v5] (.node [v11,v0,v152,v2,v3,v5] (.node [v11,v0,v218,v2,v3,v219] .nil .nil) .nil) (.node [v11,v0,v1,v220,v3,v5] .nil .nil)) (.node [v11,v0,v1,v168,v3,v5] (.node [v11,v0,v1,v222,v3,v223] .nil .nil) (.node [v11,v0,v1,v139,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrr : everyKey (rowOK 4 tree_4) tree_5rllrrr = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := .node [v181,v9,v0,v1,v2,v3] tree_5rllrrl tree_5rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by
  change (_ && everyKey _ tree_5rllrrl && everyKey _ tree_5rllrrr) = true
  rw [ok_tree_5rllrrl, ok_tree_5rllrrr]
  decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v91,v9,v1,v2,v3,v4] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v6,v412,v1,v43,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrlll : BinaryTree (List W) := (.node [v11,v0,v1,v2,v3,v182] (.node [v11,v0,v1,v2,v3,v229] (.node [v11,v0,v1,v2,v3,v226] (.node [v11,v0,v1,v2,v153,v5] (.node [v11,v0,v1,v2,v81,v5] (.node [v11,v0,v1,v2,v75,v511] .nil .nil) .nil) (.node [v11,v0,v1,v2,v244,v5] .nil .nil)) (.node [v11,v0,v1,v2,v3,v228] (.node [v11,v0,v1,v2,v3,v167] (.node [v11,v0,v1,v2,v3,v79] .nil .nil) .nil) (.node [v11,v0,v1,v2,v3,v128] .nil .nil))) (.node [v11,v0,v1,v2,v3,v230] (.node [v11,v0,v1,v2,v3,v174] (.node [v11,v0,v1,v2,v3,v5] (.node [v11,v0,v1,v2,v3,v216] .nil .nil) .nil) (.node [v11,v0,v1,v2,v3,v232] .nil .nil)) (.node [v11,v0,v1,v2,v3,v233] (.node [v11,v0,v1,v2,v3,v234] (.node [v11,v0,v1,v2,v3,v235] .nil .nil) .nil) (.node [v11,v0,v1,v2,v3,v236] .nil .nil)))) (.node [v11,v0,v1,v3,v43,v5] (.node [v11,v0,v1,v2,v388,v5] (.node [v11,v0,v1,v2,v387,v5] (.node [v11,v0,v1,v2,v3,v127] (.node [v11,v0,v1,v2,v3,v178] .nil .nil) .nil) (.node [v11,v0,v1,v2,v386,v5] .nil .nil)) (.node [v11,v0,v1,v179,v3,v5] (.node [v11,v0,v1,v2,v185,v5] (.node [v11,v0,v1,v2,v389,v5] .nil .nil) .nil) (.node [v11,v0,v1,v3,v241,v5] .nil .nil))) (.node [v11,v446,v1,v2,v3,v5] (.node [v11,v726,v1,v2,v3,v5] (.node [v11,v727,v1,v2,v3,v5] (.node [v11,v0,v2,v3,v248,v5] .nil .nil) .nil) (.node [v11,v447,v1,v2,v3,v5] .nil .nil)) (.node [v11,v593,v1,v2,v3,v5] (.node [v11,v204,v418,v1,v2,v3] (.node [v11,v592,v1,v2,v3,v5] .nil .nil) .nil) (.node [v11,v591,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlll : everyKey (rowOK 4 tree_4) tree_5rlrlll = true := by decide +kernel
def tree_5rlrllr : BinaryTree (List W) := (.node [v11,v1,v2,v3,v728,v5] (.node [v11,v1,v2,v46,v4,v5] (.node [v11,v110,v1,v2,v3,v5] (.node [v11,v49,v1,v2,v3,v5] (.node [v11,v418,v1,v2,v3,v230] (.node [v11,v418,v1,v2,v3,v5] .nil .nil) .nil) (.node [v11,v129,v1,v2,v3,v5] .nil .nil)) (.node [v11,v451,v1,v2,v3,v5] (.node [v11,v596,v1,v2,v3,v5] (.node [v11,v595,v1,v2,v3,v5] .nil .nil) .nil) (.node [v11,v1,v2,v46,v3,v5] .nil .nil))) (.node [v11,v1,v2,v3,v310,v5] (.node [v11,v1,v2,v347,v3,v5] (.node [v11,v1,v2,v46,v5] (.node [v11,v1,v2,v46,v428,v5] .nil .nil) .nil) (.node [v11,v1,v2,v3,v701,v5] .nil .nil)) (.node [v11,v1,v2,v3,v729,v5] (.node [v11,v1,v2,v3,v228,v428] (.node [v11,v1,v2,v3,v192,v5] .nil .nil) .nil) (.node [v11,v1,v2,v3,v730,v5] .nil .nil)))) (.node [v251,v0,v1,v2,v3,v5] (.node [v246,v0,v1,v2,v3,v5] (.node [v11,v1,v2,v3,v5,v187] (.node [v11,v1,v2,v3,v278,v5] (.node [v11,v1,v2,v3,v428,v5] .nil .nil) .nil) (.node [v249,v0,v1,v2,v3,v5] .nil .nil)) (.node [v252,v0,v1,v2,v3,v5] (.node [v731,v0,v1,v2,v3,v5] (.node [v732,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v733,v0,v1,v2,v3,v5] .nil .nil))) (.node [v250,v0,v1,v2,v3,v233] (.node [v250,v208,v0,v1,v2,v3] (.node [v250,v9,v0,v1,v2,v3] (.node [v734,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v250,v0,v1,v2,v3,v5] .nil .nil)) (.node [v735,v0,v1,v2,v3,v5] (.node [v250,v0,v1,v2,v389,v5] .nil .nil) (.node [v253,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllr : everyKey (rowOK 4 tree_4) tree_5rlrllr = true := by decide +kernel
def tree_5rlrll : BinaryTree (List W) := .node [v11,v594,v1,v2,v3,v5] tree_5rlrlll tree_5rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by
  change (_ && everyKey _ tree_5rlrlll && everyKey _ tree_5rlrllr) = true
  rw [ok_tree_5rlrlll, ok_tree_5rlrllr]
  decide +kernel
def tree_5rlrlrl : BinaryTree (List W) := (.node [v736,v0,v1,v2,v3,v5] (.node [v255,v0,v1,v2,v3,v5] (.node [v245,v0,v1,v2,v388,v5] (.node [v245,v0,v1,v2,v3,v5] (.node [v245,v207,v0,v1,v2,v3] (.node [v245,v9,v0,v1,v2,v3] .nil .nil) .nil) (.node [v245,v0,v1,v2,v3,v234] .nil .nil)) (.node [v256,v0,v1,v2,v3,v5] (.node [v257,v0,v1,v2,v3,v5] (.node [v737,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v61,v9,v1,v2,v3,v4] .nil .nil))) (.node [v41,v9,v0,v1,v2,v3] (.node [v254,v0,v1,v2,v3,v5] (.node [v258,v0,v1,v2,v3,v5] (.node [v255,v110,v1,v2,v3,v5] .nil .nil) .nil) (.node [v259,v0,v1,v2,v3,v5] .nil .nil)) (.node [v41,v418,v1,v2,v3,v5] (.node [v41,v0,v1,v2,v386,v5] (.node [v41,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v738,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v205,v32,v1,v2,v3,v4] (.node [v506,v9,v1,v2,v3,v4] (.node [v261,v0,v1,v2,v3,v5] (.node [v262,v0,v1,v2,v3,v5] (.node [v739,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v260,v0,v1,v2,v3,v5] .nil .nil)) (.node [v206,v0,v1,v2,v3,v4] (.node [v263,v0,v1,v2,v3,v4] (.node [v505,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v740,v0,v1,v2,v3,v4] .nil .nil))) (.node [v741,v0,v1,v2,v3,v4] (.node [v196,v0,v1,v2,v3,v4] (.node [v196,v183,v1,v2,v3,v4] (.node [v205,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v742,v0,v1,v2,v3,v4] .nil .nil)) (.node [v184,v0,v211,v212,v3,v4] (.node [v184,v183,v1,v2,v3,v4] .nil .nil) (.node [v184,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrl : everyKey (rowOK 4 tree_4) tree_5rlrlrl = true := by decide +kernel
def tree_5rlrlrr : BinaryTree (List W) := (.node [v32,v1,v2,v3,v4,v5] (.node [v743,v1,v2,v3,v4,v5] (.node [v183,v1,v2,v3,v4,v5] (.node [v183,v9,v1,v2,v3,v4] (.node [v184,v1,v2,v3,v4,v187] (.node [v184,v0,v1,v2,v185,v4] .nil .nil) .nil) (.node [v183,v211,v212,v3,v4,v5] .nil .nil)) (.node [v183,v1,v2,v185,v4,v5] (.node [v183,v1,v2,v3,v186,v5] (.node [v183,v1,v2,v3,v4,v182] .nil .nil) .nil) (.node [v26,v1,v2,v3,v4,v5] .nil .nil))) (.node [v32,v1,v2,v33,v3,v5] (.node [v32,v9,v1,v2,v3,v4] (.node [v744,v1,v2,v3,v4,v5] (.node [v29,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v32,v0,v1,v2,v33,v5] .nil .nil)) (.node [v32,v1,v2,v33,v5] (.node [v32,v1,v2,v33,v439,v5] (.node [v32,v1,v2,v33,v4,v5] .nil .nil) .nil) (.node [v32,v1,v2,v3,v4,v128] .nil .nil)))) (.node [v9,v0,v210,v2,v3,v4] (.node [v745,v1,v2,v3,v4,v5] (.node [v746,v1,v2,v3,v4,v5] (.node [v32,v1,v2,v3,v5,v199] (.node [v32,v1,v2,v3,v267,v5] .nil .nil) .nil) (.node [v747,v1,v2,v3,v4,v5] .nil .nil)) (.node [v9,v0,v264,v1,v2,v3] (.node [v9,v74,v1,v2,v3,v4] (.node [v748,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v9,v0,v211,v212,v3,v4] .nil .nil))) (.node [v9,v0,v433,v2,v434,v4] (.node [v9,v0,v213,v1,v3,v4] (.node [v9,v0,v166,v1,v3,v4] (.node [v9,v0,v42,v1,v3,v4] .nil .nil) .nil) (.node [v9,v0,v265,v1,v2,v3] .nil .nil)) (.node [v9,v0,v152,v2,v3,v4] (.node [v9,v0,v266,v2,v3,v267] .nil .nil) (.node [v9,v0,v1,v435,v436,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrr : everyKey (rowOK 4 tree_4) tree_5rlrlrr = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := .node [v184,v0,v1,v2,v3,v186] tree_5rlrlrl tree_5rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by
  change (_ && everyKey _ tree_5rlrlrl && everyKey _ tree_5rlrlrr) = true
  rw [ok_tree_5rlrlrl, ok_tree_5rlrlrr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v749,v0,v1,v2,v3,v5] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrll : BinaryTree (List W) := (.node [v9,v0,v1,v2,v3,v278] (.node [v9,v0,v1,v2,v3,v268] (.node [v9,v0,v1,v2,v33,v439] (.node [v9,v0,v1,v168,v3,v4] (.node [v9,v0,v1,v269,v3,v4] (.node [v9,v0,v1,v171,v3,v4] .nil .nil) .nil) (.node [v9,v0,v1,v139,v3,v4] .nil .nil)) (.node [v9,v0,v1,v2,v153,v4] (.node [v9,v0,v1,v2,v81,v4] (.node [v9,v0,v1,v2,v46,v4] .nil .nil) .nil) (.node [v9,v0,v1,v2,v244,v4] .nil .nil))) (.node [v9,v0,v1,v2,v3,v276] (.node [v9,v0,v1,v2,v3,v274] (.node [v9,v0,v1,v2,v3,v169] (.node [v9,v0,v1,v2,v3,v45] .nil .nil) .nil) (.node [v9,v0,v1,v2,v3,v122] .nil .nil)) (.node [v9,v0,v1,v2,v3,v170] (.node [v9,v0,v1,v2,v3,v4] (.node [v9,v0,v1,v2,v3,v275] .nil .nil) .nil) (.node [v9,v0,v1,v2,v3,v279] .nil .nil)))) (.node [v9,v0,v1,v2,v388,v4] (.node [v9,v0,v1,v2,v3,v186] (.node [v9,v0,v1,v2,v3,v283] (.node [v9,v0,v1,v2,v3,v277] (.node [v9,v0,v1,v2,v3,v281] .nil .nil) .nil) (.node [v9,v0,v1,v2,v3,v282] .nil .nil)) (.node [v9,v0,v1,v2,v387,v4] (.node [v9,v0,v1,v2,v3,v123] (.node [v9,v0,v1,v2,v3,v177] .nil .nil) .nil) (.node [v9,v0,v1,v2,v386,v4] .nil .nil))) (.node [v9,v0,v1,v3,v43,v4] (.node [v9,v0,v1,v179,v3,v4] (.node [v9,v0,v1,v2,v185,v4] (.node [v9,v0,v1,v2,v389,v4] .nil .nil) .nil) (.node [v9,v0,v1,v3,v284,v4] .nil .nil)) (.node [v9,v750,v1,v2,v3,v4] (.node [v9,v0,v2,v3,v247,v4] .nil .nil) (.node [v9,v751,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrll : everyKey (rowOK 4 tree_4) tree_5rlrrll = true := by decide +kernel
def tree_5rlrrlr : BinaryTree (List W) := (.node [v9,v1,v2,v3,v699,v4] (.node [v9,v76,v1,v2,v3,v4] (.node [v9,v591,v1,v2,v3,v4] (.node [v9,v592,v1,v2,v3,v4] (.node [v9,v264,v418,v1,v2,v3] (.node [v9,v518,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v593,v1,v2,v3,v4] .nil .nil)) (.node [v9,v418,v1,v2,v3,v278] (.node [v9,v418,v1,v2,v3,v4] (.node [v9,v594,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v129,v1,v2,v3,v4] .nil .nil))) (.node [v9,v1,v2,v81,v3,v4] (.node [v9,v596,v1,v2,v3,v4] (.node [v9,v595,v1,v2,v3,v4] (.node [v9,v110,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v523,v1,v2,v3,v4] .nil .nil)) (.node [v9,v1,v2,v81,v4,v509] (.node [v9,v1,v2,v81,v4,v5] (.node [v9,v1,v2,v81,v4] .nil .nil) .nil) (.node [v9,v1,v2,v355,v3,v4] .nil .nil)))) (.node [v288,v0,v1,v2,v3,v4] (.node [v9,v1,v2,v3,v4,v752] (.node [v9,v1,v2,v3,v4,v729] (.node [v9,v1,v2,v3,v274,v509] (.node [v9,v1,v2,v3,v309,v4] .nil .nil) .nil) (.node [v9,v1,v2,v3,v4,v193] .nil .nil)) (.node [v9,v1,v2,v3,v4,v230] (.node [v9,v1,v2,v3,v4,v509] (.node [v9,v1,v2,v3,v4,v753] .nil .nil) .nil) (.node [v9,v1,v2,v3,v4,v187] .nil .nil))) (.node [v754,v0,v1,v2,v3,v4] (.node [v755,v0,v1,v2,v3,v4] (.node [v756,v0,v1,v2,v3,v4] (.node [v287,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v289,v0,v1,v2,v3,v4] .nil .nil)) (.node [v757,v0,v1,v2,v3,v4] (.node [v286,v0,v1,v2,v3,v4] .nil .nil) (.node [v208,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrlr : everyKey (rowOK 4 tree_4) tree_5rlrrlr = true := by decide +kernel
def tree_5rlrrl : BinaryTree (List W) := .node [v9,v519,v1,v2,v3,v4] tree_5rlrrll tree_5rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by
  change (_ && everyKey _ tree_5rlrrll && everyKey _ tree_5rlrrlr) = true
  rw [ok_tree_5rlrrll, ok_tree_5rlrrlr]
  decide +kernel
def tree_5rlrrrl : BinaryTree (List W) := (.node [v74,v1,v2,v3,v122,v5] (.node [v290,v0,v1,v2,v3,v4] (.node [v207,v0,v1,v2,v3,v4] (.node [v292,v0,v1,v2,v3,v4] (.node [v758,v0,v1,v2,v3,v4] (.node [v208,v0,v1,v2,v389,v4] .nil .nil) .nil) (.node [v759,v0,v1,v2,v3,v4] .nil .nil)) (.node [v760,v0,v1,v2,v3,v4] (.node [v207,v0,v1,v2,v388,v4] (.node [v207,v0,v1,v2,v3,v277] .nil .nil) .nil) (.node [v291,v0,v1,v2,v3,v4] .nil .nil))) (.node [v74,v0,v1,v2,v75,v4] (.node [v80,v0,v1,v2,v3,v4] (.node [v285,v0,v1,v2,v3,v4] (.node [v293,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v761,v1,v2,v3,v4,v5] .nil .nil)) (.node [v74,v1,v2,v75,v4,v5] (.node [v74,v1,v2,v75,v4] (.node [v74,v1,v2,v75,v3,v4] .nil .nil) .nil) (.node [v74,v1,v2,v75,v4,v511] .nil .nil)))) (.node [v762,v1,v2,v3,v4,v5] (.node [v763,v1,v2,v3,v4,v5] (.node [v74,v1,v2,v3,v4,v199] (.node [v74,v1,v2,v3,v4,v219] (.node [v74,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v764,v1,v2,v3,v4,v5] .nil .nil)) (.node [v85,v0,v1,v2,v3,v296] (.node [v765,v1,v2,v3,v4,v5] (.node [v766,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v767,v1,v2,v3,v4,v5] .nil .nil))) (.node [v768,v1,v2,v3,v4,v5] (.node [v769,v1,v2,v3,v4,v5] (.node [v770,v1,v2,v3,v4,v5] (.node [v771,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v772,v1,v2,v3,v4,v5] .nil .nil)) (.node [v358,v1,v2,v3,v4,v5] (.node [v773,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v295,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrl : everyKey (rowOK 4 tree_4) tree_5rlrrrl = true := by decide +kernel
def tree_5rlrrrr : BinaryTree (List W) := (.node [v0,v774,v1,v2,v3,v4] (.node [v0,v775,v1,v2,v3,v5] (.node [v0,v776,v1,v2,v3,v4] (.node [v0,v78,v1,v2,v3,v4] (.node [v0,v298,v1,v2,v3,v4] (.node [v0,v294,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v78,v1,v2,v387,v4] .nil .nil)) (.node [v0,v302,v1,v2,v3,v4] (.node [v0,v777,v1,v2,v3,v4] (.node [v0,v778,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v779,v1,v2,v3,v5] .nil .nil))) (.node [v0,v780,v1,v2,v3,v5] (.node [v0,v264,v1,v2,v3,v5] (.node [v0,v264,v204,v1,v2,v3] (.node [v0,v781,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v264,v1,v2,v3,v230] .nil .nil)) (.node [v0,v782,v1,v2,v3,v5] (.node [v0,v783,v1,v2,v3,v5] (.node [v0,v784,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v785,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v50,v1,v2,v4,v5] (.node [v0,v786,v1,v2,v3,v4] (.node [v0,v204,v1,v2,v3,v278] (.node [v0,v204,v1,v2,v3,v4] (.node [v0,v787,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v788,v1,v2,v3,v4] .nil .nil)) (.node [v0,v789,v1,v2,v3,v4] (.node [v0,v790,v1,v2,v3,v4] (.node [v0,v791,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v792,v1,v2,v3,v5] .nil .nil))) (.node [v0,v793,v1,v2,v3,v4] (.node [v0,v299,v1,v2,v3,v4] (.node [v0,v49,v1,v2,v3,v5] (.node [v0,v300,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v76,v1,v2,v3,v4] .nil .nil)) (.node [v0,v211,v794,v3,v4,v5] (.node [v0,v795,v1,v2,v3,v4] .nil .nil) (.node [v0,v211,v796,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrr : everyKey (rowOK 4 tree_4) tree_5rlrrrr = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := .node [v0,v297,v1,v2,v3,v4] tree_5rlrrrl tree_5rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by
  change (_ && everyKey _ tree_5rlrrrl && everyKey _ tree_5rlrrrr) = true
  rw [ok_tree_5rlrrrl, ok_tree_5rlrrrr]
  decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v208,v0,v1,v2,v3,v283] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v9,v0,v1,v270,v3,v271] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v11,v0,v1,v2,v46,v5] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrllll : BinaryTree (List W) := (.node [v0,v42,v1,v436,v4,v5] (.node [v0,v797,v1,v2,v3,v5] (.node [v0,v211,v212,v3,v186,v5] (.node [v0,v211,v212,v3,v4,v5] (.node [v0,v211,v798,v3,v4,v5] (.node [v0,v211,v799,v3,v4,v5] .nil .nil) .nil) (.node [v0,v211,v212,v3,v4,v182] .nil .nil)) (.node [v0,v303,v1,v2,v3,v5] (.node [v0,v800,v1,v2,v3,v4] (.node [v0,v211,v212,v185,v4,v5] .nil .nil) .nil) (.node [v0,v305,v1,v2,v3,v5] .nil .nil))) (.node [v0,v801,v2,v3,v4,v5] (.node [v0,v802,v2,v3,v4,v5] (.node [v0,v803,v1,v2,v3,v5] (.node [v0,v804,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v210,v2,v3,v4,v5] .nil .nil)) (.node [v0,v42,v1,v3,v4,v5] (.node [v0,v709,v1,v3,v4,v5] (.node [v0,v209,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v42,v1,v43,v4,v5] .nil .nil)))) (.node [v0,v215,v1,v3,v4,v5] (.node [v0,v166,v1,v436,v4,v5] (.node [v0,v805,v1,v3,v4,v5] (.node [v0,v806,v1,v3,v4,v5] (.node [v0,v585,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v166,v1,v3,v4,v5] .nil .nil)) (.node [v0,v213,v1,v3,v4,v5] (.node [v0,v807,v1,v3,v4,v5] (.node [v0,v214,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v808,v1,v3,v4,v5] .nil .nil))) (.node [v0,v809,v1,v2,v4,v5] (.node [v0,v810,v1,v2,v4,v5] (.node [v0,v811,v1,v2,v4,v5] (.node [v0,v265,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v812,v1,v2,v4,v5] .nil .nil)) (.node [v0,v433,v2,v133,v4,v5] (.node [v0,v242,v1,v2,v3,v4] (.node [v0,v813,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v433,v2,v434,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllll : everyKey (rowOK 4 tree_4) tree_5rrllll = true := by decide +kernel
def tree_5rrlllr : BinaryTree (List W) := (.node [v0,v814,v2,v3,v4,v5] (.node [v0,v500,v2,v3,v267,v5] (.node [v0,v815,v2,v434,v4,v5] (.node [v0,v816,v1,v2,v3,v5] (.node [v0,v817,v1,v2,v3,v4] (.node [v0,v433,v2,v434,v177,v5] .nil .nil) .nil) (.node [v0,v570,v2,v434,v4,v5] .nil .nil)) (.node [v0,v266,v2,v3,v267,v5] (.node [v0,v266,v2,v3,v135,v5] (.node [v0,v266,v171,v3,v267,v5] .nil .nil) .nil) (.node [v0,v818,v2,v3,v267,v5] .nil .nil))) (.node [v0,v218,v2,v3,v4,v137] (.node [v0,v819,v2,v3,v267,v5] (.node [v0,v820,v2,v3,v4,v5] (.node [v0,v821,v2,v3,v267,v5] .nil .nil) .nil) (.node [v0,v218,v168,v3,v4,v219] .nil .nil)) (.node [v0,v406,v2,v3,v4,v219] (.node [v0,v822,v2,v3,v4,v219] (.node [v0,v218,v2,v3,v4,v219] .nil .nil) .nil) (.node [v0,v823,v2,v3,v4,v219] .nil .nil)))) (.node [v0,v824,v2,v3,v4,v5] (.node [v0,v152,v2,v3,v4,v5] (.node [v0,v152,v2,v3,v276,v5] (.node [v0,v152,v2,v153,v4,v5] (.node [v0,v825,v2,v3,v4,v219] .nil .nil) .nil) (.node [v0,v152,v2,v3,v4,v229] .nil .nil)) (.node [v0,v826,v2,v3,v4,v5] (.node [v0,v827,v2,v3,v4,v5] (.node [v0,v152,v3,v436,v4,v5] .nil .nil) .nil) (.node [v0,v828,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v829,v2,v3,v5] (.node [v0,v830,v2,v3,v4,v5] (.node [v0,v831,v2,v3,v4,v5] (.node [v0,v832,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v833,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v51,v3,v4,v5] (.node [v0,v1,v834,v2,v3,v4] .nil .nil) (.node [v0,v1,v435,v43,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllr : everyKey (rowOK 4 tree_4) tree_5rrlllr = true := by decide +kernel
def tree_5rrlll : BinaryTree (List W) := .node [v0,v433,v2,v434,v4,v178] tree_5rrllll tree_5rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by
  change (_ && everyKey _ tree_5rrllll && everyKey _ tree_5rrlllr) = true
  rw [ok_tree_5rrllll, ok_tree_5rrlllr]
  decide +kernel
def tree_5rrllrl : BinaryTree (List W) := (.node [v0,v1,v221,v3,v4,v5] (.node [v0,v1,v171,v3,v4,v5] (.node [v0,v1,v270,v3,v271,v5] (.node [v0,v1,v270,v3,v186,v5] (.node [v0,v1,v835,v436,v4,v5] (.node [v0,v1,v580,v436,v4,v5] .nil .nil) .nil) (.node [v0,v1,v270,v3,v158,v5] .nil .nil)) (.node [v0,v1,v217,v3,v4,v5] (.node [v0,v1,v836,v3,v4,v5] (.node [v0,v1,v496,v3,v271,v5] .nil .nil) .nil) (.node [v0,v1,v220,v3,v4,v5] .nil .nil))) (.node [v0,v1,v837,v3,v4,v5] (.node [v0,v1,v838,v3,v4,v5] (.node [v0,v1,v171,v3,v271,v5] (.node [v0,v1,v171,v3,v186,v5] .nil .nil) .nil) (.node [v0,v1,v510,v3,v4,v5] .nil .nil)) (.node [v0,v1,v222,v3,v4,v223] (.node [v0,v1,v222,v3,v4,v156] (.node [v0,v1,v222,v3,v4,v182] .nil .nil) .nil) (.node [v0,v1,v402,v3,v4,v223] .nil .nil)))) (.node [v0,v1,v139,v3,v275,v5] (.node [v0,v1,v438,v3,v4,v5] (.node [v0,v1,v168,v3,v4,v182] (.node [v0,v1,v168,v3,v4,v5] (.node [v0,v1,v269,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v168,v3,v4,v223] .nil .nil)) (.node [v0,v1,v224,v3,v4,v5] (.node [v0,v1,v839,v3,v4,v5] (.node [v0,v1,v840,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v139,v244,v4,v5] .nil .nil))) (.node [v0,v1,v841,v3,v4,v5] (.node [v0,v1,v842,v3,v4,v5] (.node [v0,v1,v139,v3,v4,v5] (.node [v0,v1,v139,v3,v4,v216] .nil .nil) .nil) (.node [v0,v1,v843,v3,v4,v5] .nil .nil)) (.node [v0,v1,v844,v3,v4,v5] (.node [v0,v1,v845,v3,v4,v5] .nil .nil) (.node [v0,v1,v846,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrl : everyKey (rowOK 4 tree_4) tree_5rrllrl = true := by decide +kernel
def tree_5rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v847,v4,v5] (.node [v0,v1,v2,v848,v3,v4] (.node [v0,v1,v2,v849,v3,v5] (.node [v0,v1,v2,v850,v3,v5] (.node [v0,v1,v851,v3,v4,v5] (.node [v0,v1,v852,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v853,v3,v4] .nil .nil)) (.node [v0,v1,v2,v227,v3,v4] (.node [v0,v1,v2,v854,v3,v4] (.node [v0,v1,v2,v272,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v855,v3,v5] .nil .nil))) (.node [v0,v1,v2,v33,v371,v5] (.node [v0,v1,v2,v33,v192,v5] (.node [v0,v1,v2,v33,v691,v5] (.node [v0,v1,v2,v33,v3,v128] .nil .nil) .nil) (.node [v0,v1,v2,v33,v128,v439] .nil .nil)) (.node [v0,v1,v2,v856,v3,v4] (.node [v0,v1,v2,v33,v439,v127] (.node [v0,v1,v2,v33,v439,v5] .nil .nil) .nil) (.node [v0,v1,v2,v341,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v75,v3,v122] (.node [v0,v1,v2,v857,v4,v5] (.node [v0,v1,v2,v46,v4,v228] (.node [v0,v1,v2,v342,v4,v5] (.node [v0,v1,v2,v340,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v46,v4,v5] .nil .nil)) (.node [v0,v1,v2,v347,v439,v5] (.node [v0,v1,v2,v858,v4,v5] (.node [v0,v1,v2,v859,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v348,v439,v5] .nil .nil))) (.node [v0,v1,v2,v75,v4,v511] (.node [v0,v1,v2,v75,v4,v371] (.node [v0,v1,v2,v75,v122,v511] (.node [v0,v1,v2,v75,v693,v4] .nil .nil) .nil) (.node [v0,v1,v2,v75,v4,v193] .nil .nil)) (.node [v0,v1,v2,v860,v4,v5] (.node [v0,v1,v2,v75,v123,v511] .nil .nil) (.node [v0,v1,v2,v350,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrr : everyKey (rowOK 4 tree_4) tree_5rrllrr = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := .node [v0,v1,v861,v3,v4,v5] tree_5rrllrl tree_5rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by
  change (_ && everyKey _ tree_5rrllrl && everyKey _ tree_5rrllrr) = true
  rw [ok_tree_5rrllrl, ok_tree_5rrllrr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v435,v436,v4,v5] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v862,v4,v5] (.node [v0,v1,v2,v27,v439,v5] (.node [v0,v1,v2,v863,v4,v5] (.node [v0,v1,v2,v864,v4,v5] (.node [v0,v1,v2,v81,v4,v5] (.node [v0,v1,v2,v81,v274,v5] .nil .nil) .nil) (.node [v0,v1,v2,v865,v4,v5] .nil .nil)) (.node [v0,v1,v2,v27,v3,v296] (.node [v0,v1,v2,v353,v4,v511] (.node [v0,v1,v2,v355,v4,v511] .nil .nil) .nil) (.node [v0,v1,v2,v27,v4,v511] .nil .nil))) (.node [v0,v1,v2,v153,v276,v5] (.node [v0,v1,v2,v866,v4,v5] (.node [v0,v1,v2,v867,v4,v5] (.node [v0,v1,v2,v868,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v344,v4,v5] .nil .nil)) (.node [v0,v1,v2,v869,v4,v5] (.node [v0,v1,v2,v153,v4,v5] (.node [v0,v1,v2,v153,v4,v229] .nil .nil) .nil) (.node [v0,v1,v2,v870,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v360,v4,v5] (.node [v0,v1,v2,v871,v4,v5] (.node [v0,v1,v2,v244,v4,v5] (.node [v0,v1,v2,v244,v4,v216] (.node [v0,v1,v2,v244,v275,v5] .nil .nil) .nil) (.node [v0,v1,v2,v872,v4,v5] .nil .nil)) (.node [v0,v1,v2,v873,v4,v5] (.node [v0,v1,v2,v874,v4,v5] (.node [v0,v1,v2,v875,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v876,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v877,v5] (.node [v0,v1,v2,v3,v878,v4] (.node [v0,v1,v2,v879,v4,v5] (.node [v0,v1,v2,v880,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v881,v5] .nil .nil)) (.node [v0,v1,v2,v3,v268,v5] (.node [v0,v1,v2,v3,v307,v5] .nil .nil) (.node [v0,v1,v2,v3,v882,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrll : everyKey (rowOK 4 tree_4) tree_5rrlrll = true := by decide +kernel
def tree_5rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v320,v4] (.node [v0,v1,v2,v3,v313,v5] (.node [v0,v1,v2,v3,v883,v5] (.node [v0,v1,v2,v3,v45,v5] (.node [v0,v1,v2,v3,v45,v79] (.node [v0,v1,v2,v3,v308,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v884,v5] .nil .nil)) (.node [v0,v1,v2,v3,v311,v4] (.node [v0,v1,v2,v3,v312,v4] (.node [v0,v1,v2,v3,v338,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v310,v5] .nil .nil))) (.node [v0,v1,v2,v3,v314,v4] (.node [v0,v1,v2,v3,v316,v5] (.node [v0,v1,v2,v3,v885,v4] (.node [v0,v1,v2,v3,v226,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v315,v4] .nil .nil)) (.node [v0,v1,v2,v3,v886,v4] (.node [v0,v1,v2,v3,v887,v4] (.node [v0,v1,v2,v3,v79,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v309,v4] .nil .nil)))) (.node [v0,v1,v2,v3,v888,v5] (.node [v0,v1,v2,v3,v296,v889] (.node [v0,v1,v2,v3,v296,v201] (.node [v0,v1,v2,v3,v296,v890] (.node [v0,v1,v2,v3,v319,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v296,v123] .nil .nil)) (.node [v0,v1,v2,v3,v296,v199] (.node [v0,v1,v2,v3,v296,v127] (.node [v0,v1,v2,v3,v296,v200] .nil .nil) .nil) (.node [v0,v1,v2,v3,v296,v891] .nil .nil))) (.node [v0,v1,v2,v3,v273,v5] (.node [v0,v1,v2,v3,v169,v219] (.node [v0,v1,v2,v3,v169,v5] (.node [v0,v1,v2,v3,v892,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v893,v5] .nil .nil)) (.node [v0,v1,v2,v3,v894,v5] (.node [v0,v1,v2,v3,v895,v5] .nil .nil) (.node [v0,v1,v2,v3,v896,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlr : everyKey (rowOK 4 tree_4) tree_5rrlrlr = true := by decide +kernel
def tree_5rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v306,v5] tree_5rrlrll tree_5rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by
  change (_ && everyKey _ tree_5rrlrll && everyKey _ tree_5rrlrlr) = true
  rw [ok_tree_5rrlrll, ok_tree_5rrlrlr]
  decide +kernel
def tree_5rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v897,v5] (.node [v0,v1,v2,v3,v122,v199] (.node [v0,v1,v2,v3,v440,v5] (.node [v0,v1,v2,v3,v898,v5] (.node [v0,v1,v2,v3,v899,v5] (.node [v0,v1,v2,v3,v900,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v395,v199] .nil .nil)) (.node [v0,v1,v2,v3,v122,v219] (.node [v0,v1,v2,v3,v122,v5] (.node [v0,v1,v2,v3,v901,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v122,v127] .nil .nil))) (.node [v0,v1,v2,v3,v902,v5] (.node [v0,v1,v2,v3,v903,v4] (.node [v0,v1,v2,v3,v904,v5] (.node [v0,v1,v2,v3,v905,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v441,v5] .nil .nil)) (.node [v0,v1,v2,v3,v276,v229] (.node [v0,v1,v2,v3,v318,v5] (.node [v0,v1,v2,v3,v906,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v276,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v907,v5] (.node [v0,v1,v2,v3,v908,v5] (.node [v0,v1,v2,v3,v275,v216] (.node [v0,v1,v2,v3,v909,v5] (.node [v0,v1,v2,v3,v910,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v275,v5] .nil .nil)) (.node [v0,v1,v2,v3,v911,v5] (.node [v0,v1,v2,v3,v912,v5] (.node [v0,v1,v2,v3,v913,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v914,v5] .nil .nil))) (.node [v0,v1,v2,v3,v915,v5] (.node [v0,v1,v2,v3,v916,v5] (.node [v0,v1,v2,v3,v917,v5] (.node [v0,v1,v2,v3,v918,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v919,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v920] (.node [v0,v1,v2,v3,v4,v921] .nil .nil) (.node [v0,v1,v2,v3,v4,v167] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrl : everyKey (rowOK 4 tree_4) tree_5rrlrrl = true := by decide +kernel
def tree_5rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v229] (.node [v0,v1,v2,v3,v4,v514] (.node [v0,v1,v2,v3,v4,v228] (.node [v0,v1,v2,v3,v4,v922] (.node [v0,v1,v2,v3,v4,v923] (.node [v0,v1,v2,v3,v4,v225] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v924] .nil .nil)) (.node [v0,v1,v2,v3,v4,v925] (.node [v0,v1,v2,v3,v4,v926] (.node [v0,v1,v2,v3,v4,v927] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v928] .nil .nil))) (.node [v0,v1,v2,v3,v4,v929] (.node [v0,v1,v2,v3,v4,v930] (.node [v0,v1,v2,v3,v4,v128] (.node [v0,v1,v2,v3,v4,v931] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v932] .nil .nil)) (.node [v0,v1,v2,v3,v4,v933] (.node [v0,v1,v2,v3,v4,v934] (.node [v0,v1,v2,v3,v4,v513] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v321] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v935] (.node [v0,v1,v2,v3,v4,v936] (.node [v0,v1,v2,v3,v4,v937] (.node [v0,v1,v2,v3,v4,v938] (.node [v0,v1,v2,v3,v4,v939] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v216] .nil .nil)) (.node [v0,v1,v2,v3,v4,v940] (.node [v0,v1,v2,v3,v4,v941] (.node [v0,v1,v2,v3,v4,v942] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v943] .nil .nil))) (.node [v0,v1,v2,v3,v4,v944] (.node [v0,v1,v2,v3,v4,v945] (.node [v0,v1,v2,v3,v4,v946] (.node [v0,v1,v2,v3,v4,v947] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v948] .nil .nil)) (.node [v0,v1,v2,v3,v4,v949] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v950] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrr : everyKey (rowOK 4 tree_4) tree_5rrlrrr = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v951] tree_5rrlrrl tree_5rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by
  change (_ && everyKey _ tree_5rrlrrl && everyKey _ tree_5rrlrrr) = true
  rw [ok_tree_5rrlrrl, ok_tree_5rrlrrr]
  decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v274,v5] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v351,v4,v5] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v952] (.node [v0,v1,v2,v3,v4,v953] (.node [v0,v1,v2,v3,v4,v954] (.node [v0,v1,v2,v3,v4,v955] (.node [v0,v1,v2,v3,v4,v956] (.node [v0,v1,v2,v3,v4,v957] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v515] .nil .nil)) (.node [v0,v1,v2,v3,v4,v958] (.node [v0,v1,v2,v3,v4,v959] (.node [v0,v1,v2,v3,v4,v960] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v961] .nil .nil))) (.node [v0,v1,v2,v3,v4,v962] (.node [v0,v1,v2,v3,v4,v963] (.node [v0,v1,v2,v3,v4,v964] (.node [v0,v1,v2,v3,v4,v512] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v174] .nil .nil)) (.node [v0,v1,v2,v3,v4,v965] (.node [v0,v1,v2,v3,v4,v966] (.node [v0,v1,v2,v3,v4,v967] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v968] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v969] (.node [v0,v1,v2,v3,v4,v232] (.node [v0,v1,v2,v3,v4,v970] (.node [v0,v1,v2,v3,v4,v231] (.node [v0,v1,v2,v3,v4,v971] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v972] .nil .nil)) (.node [v0,v1,v2,v3,v4,v973] (.node [v0,v1,v2,v3,v4,v974] (.node [v0,v1,v2,v3,v4,v975] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v230] .nil .nil))) (.node [v0,v1,v2,v3,v4,v976] (.node [v0,v1,v2,v3,v4,v235] (.node [v0,v1,v2,v3,v4,v977] (.node [v0,v1,v2,v3,v4,v978] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v979] .nil .nil)) (.node [v0,v1,v2,v3,v4,v234] (.node [v0,v1,v2,v3,v4,v980] (.node [v0,v1,v2,v3,v4,v981] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v233] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlll : everyKey (rowOK 4 tree_4) tree_5rrrlll = true := by decide +kernel
def tree_5rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v535] (.node [v0,v1,v2,v3,v4,v982] (.node [v0,v1,v2,v3,v4,v236] (.node [v0,v1,v2,v3,v4,v983] (.node [v0,v1,v2,v3,v4,v984] (.node [v0,v1,v2,v3,v4,v985] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v986] .nil .nil)) (.node [v0,v1,v2,v3,v4,v182] (.node [v0,v1,v2,v3,v4,v317] (.node [v0,v1,v2,v3,v4,v987] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v988] .nil .nil))) (.node [v0,v1,v2,v3,v4,v989] (.node [v0,v1,v2,v3,v4,v178] (.node [v0,v1,v2,v3,v4,v990] (.node [v0,v1,v2,v3,v4,v991] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v992] .nil .nil)) (.node [v0,v1,v2,v3,v4,v993] (.node [v0,v1,v2,v3,v4,v994] (.node [v0,v1,v2,v3,v4,v586] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v127] .nil .nil)))) (.node [v0,v1,v2,v3,v995,v5] (.node [v0,v1,v2,v3,v996,v5] (.node [v0,v1,v2,v3,v997,v5] (.node [v0,v1,v2,v3,v4,v587] (.node [v0,v1,v2,v3,v4,v998] .nil .nil) .nil) (.node [v0,v1,v2,v3,v999,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1000,v5] (.node [v0,v1,v2,v3,v1001,v5] (.node [v0,v1,v2,v3,v1002,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v437,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1003,v5] (.node [v0,v1,v2,v3,v1004,v5] (.node [v0,v1,v2,v3,v1005,v5] (.node [v0,v1,v2,v3,v1006,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1007,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1008,v5] (.node [v0,v1,v2,v3,v443,v5] .nil .nil) (.node [v0,v1,v2,v3,v1009,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllr : everyKey (rowOK 4 tree_4) tree_5rrrllr = true := by decide +kernel
def tree_5rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1010] tree_5rrrlll tree_5rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by
  change (_ && everyKey _ tree_5rrrlll && everyKey _ tree_5rrrllr) = true
  rw [ok_tree_5rrrlll, ok_tree_5rrrllr]
  decide +kernel
def tree_5rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1011,v5] (.node [v0,v1,v2,v3,v167,v267] (.node [v0,v1,v2,v3,v1012,v5] (.node [v0,v1,v2,v3,v1013,v5] (.node [v0,v1,v2,v3,v1014,v5] (.node [v0,v1,v2,v3,v1015,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1016,v5] .nil .nil)) (.node [v0,v1,v2,v3,v280,v5] (.node [v0,v1,v2,v3,v1017,v5] (.node [v0,v1,v2,v3,v1018,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1019,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1020,v5] (.node [v0,v1,v2,v3,v1021,v5] (.node [v0,v1,v2,v3,v279,v5] (.node [v0,v1,v2,v3,v1022,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1023,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1024,v5] (.node [v0,v1,v2,v3,v278,v230] (.node [v0,v1,v2,v3,v278,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v393,v199] .nil .nil)))) (.node [v0,v1,v2,v3,v277,v234] (.node [v0,v1,v2,v3,v1025,v5] (.node [v0,v1,v2,v3,v1026,v5] (.node [v0,v1,v2,v3,v1027,v5] (.node [v0,v1,v2,v3,v1028,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v281,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1029,v5] (.node [v0,v1,v2,v3,v1030,v5] (.node [v0,v1,v2,v3,v1031,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v277,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1032,v5] (.node [v0,v1,v2,v3,v1033,v5] (.node [v0,v1,v2,v3,v283,v233] (.node [v0,v1,v2,v3,v283,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1034,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1035,v5] (.node [v0,v1,v2,v3,v1036,v5] .nil .nil) (.node [v0,v1,v2,v3,v282,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrl : everyKey (rowOK 4 tree_4) tree_5rrrlrl = true := by decide +kernel
def tree_5rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v123,v5] (.node [v0,v1,v2,v3,v1037,v5] (.node [v0,v1,v2,v3,v1038,v5] (.node [v0,v1,v2,v3,v186,v182] (.node [v0,v1,v2,v3,v186,v5] (.node [v0,v1,v2,v3,v322,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1039,v5] .nil .nil)) (.node [v0,v1,v2,v3,v177,v5] (.node [v0,v1,v2,v3,v1040,v5] (.node [v0,v1,v2,v3,v1041,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v177,v178] .nil .nil))) (.node [v0,v1,v2,v3,v1042,v5] (.node [v0,v1,v2,v3,v1043,v5] (.node [v0,v1,v2,v3,v588,v5] (.node [v0,v1,v2,v3,v1044,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v267,v128] .nil .nil)) (.node [v0,v1,v2,v3,v1045,v5] (.node [v0,v1,v2,v3,v128,v199] (.node [v0,v1,v2,v3,v128,v123] .nil .nil) .nil) (.node [v0,v1,v2,v3,v371,v199] .nil .nil)))) (.node [v0,v1,v2,v1046,v4,v5] (.node [v0,v1,v2,v3,v589,v5] (.node [v0,v1,v2,v3,v1047,v5] (.node [v0,v1,v2,v3,v442,v5] (.node [v0,v1,v2,v3,v123,v511] .nil .nil) .nil) (.node [v0,v1,v2,v3,v439,v127] .nil .nil)) (.node [v0,v1,v2,v1048,v4,v5] (.node [v0,v1,v2,v1049,v4,v5] (.node [v0,v1,v2,v1050,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1051,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1052,v4,v5] (.node [v0,v1,v2,v1053,v4,v5] (.node [v0,v1,v2,v1054,v4,v5] (.node [v0,v1,v2,v1055,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1056,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1057,v4,v5] (.node [v0,v1,v2,v1058,v4,v5] .nil .nil) (.node [v0,v1,v2,v1059,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrr : everyKey (rowOK 4 tree_4) tree_5rrrlrr = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1060,v5] tree_5rrrlrl tree_5rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by
  change (_ && everyKey _ tree_5rrrlrl && everyKey _ tree_5rrrlrr) = true
  rw [ok_tree_5rrrlrl, ok_tree_5rrrlrr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v170,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrll : BinaryTree (List W) := (.node [v0,v1,v2,v1061,v4,v5] (.node [v0,v1,v2,v1062,v4,v5] (.node [v0,v1,v2,v1063,v4,v5] (.node [v0,v1,v2,v349,v439,v5] (.node [v0,v1,v2,v1064,v4,v5] (.node [v0,v1,v2,v1065,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v343,v4,v5] .nil .nil)) (.node [v0,v1,v2,v387,v4,v5] (.node [v0,v1,v2,v1066,v4,v5] (.node [v0,v1,v2,v1067,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v387,v4,v235] .nil .nil))) (.node [v0,v1,v2,v386,v4,v5] (.node [v0,v1,v2,v1068,v4,v5] (.node [v0,v1,v2,v352,v4,v5] (.node [v0,v1,v2,v357,v4,v511] .nil .nil) .nil) (.node [v0,v1,v2,v1069,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1070,v4,v5] (.node [v0,v1,v2,v1071,v4,v5] (.node [v0,v1,v2,v386,v281,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1072,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1073,v4,v5] (.node [v0,v1,v2,v389,v4,v233] (.node [v0,v1,v2,v388,v277,v5] (.node [v0,v1,v2,v388,v4,v234] (.node [v0,v1,v2,v388,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v389,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1074,v4,v5] (.node [v0,v1,v2,v1075,v4,v5] (.node [v0,v1,v2,v389,v283,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1076,v4,v5] .nil .nil))) (.node [v0,v1,v2,v185,v4,v182] (.node [v0,v1,v2,v345,v4,v5] (.node [v0,v1,v2,v1077,v4,v5] (.node [v0,v1,v2,v1078,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v185,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1079,v4,v5] (.node [v0,v1,v2,v185,v186,v5] .nil .nil) (.node [v0,v1,v2,v1080,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrll : everyKey (rowOK 4 tree_4) tree_5rrrrll = true := by decide +kernel
def tree_5rrrrlr : BinaryTree (List W) := (.node [v0,v1,v153,v436,v4,v5] (.node [v0,v1,v1081,v3,v4,v5] (.node [v0,v1,v1082,v3,v4,v5] (.node [v0,v1,v1083,v3,v4,v5] (.node [v0,v1,v1084,v3,v4,v5] (.node [v0,v1,v2,v1085,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1086,v3,v4,v5] .nil .nil)) (.node [v0,v1,v238,v3,v4,v5] (.node [v0,v1,v444,v3,v4,v5] (.node [v0,v1,v1087,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1088,v3,v4,v5] .nil .nil))) (.node [v0,v1,v1089,v3,v4,v5] (.node [v0,v1,v1090,v436,v4,v5] (.node [v0,v1,v239,v3,v4,v5] (.node [v0,v1,v517,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1091,v3,v4,v5] .nil .nil)) (.node [v0,v1,v240,v3,v4,v5] (.node [v0,v1,v179,v3,v4,v5] (.node [v0,v1,v237,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v153,v43,v4,v5] .nil .nil)))) (.node [v0,v1092,v2,v3,v4,v5] (.node [v0,v1,v133,v43,v4,v5] (.node [v0,v1,v3,v43,v4,v5] (.node [v0,v1,v3,v284,v4,v5] (.node [v0,v1,v3,v241,v4,v5] .nil .nil) .nil) (.node [v0,v1,v3,v710,v4,v5] .nil .nil)) (.node [v0,v1093,v2,v3,v4,v5] (.node [v0,v1094,v2,v3,v4,v5] (.node [v0,v1,v434,v43,v4,v5] .nil .nil) .nil) (.node [v0,v1095,v2,v3,v4,v5] .nil .nil))) (.node [v0,v2,v3,v248,v4,v5] (.node [v0,v1096,v2,v3,v4,v5] (.node [v0,v1097,v2,v3,v4,v5] (.node [v0,v1098,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v2,v48,v3,v4,v5] .nil .nil)) (.node [v1099,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v247,v4,v5] .nil .nil) (.node [v1100,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrlr : everyKey (rowOK 4 tree_4) tree_5rrrrlr = true := by decide +kernel
def tree_5rrrrl : BinaryTree (List W) := .node [v0,v1,v2,v1101,v4,v5] tree_5rrrrll tree_5rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by
  change (_ && everyKey _ tree_5rrrrll && everyKey _ tree_5rrrrlr) = true
  rw [ok_tree_5rrrrll, ok_tree_5rrrrlr]
  decide +kernel
def tree_5rrrrrl : BinaryTree (List W) := (.node [v413,v49,v1,v2,v3,v5] (.node [v418,v50,v1,v2,v4,v5] (.node [v1102,v1,v2,v3,v4,v5] (.node [v295,v129,v1,v2,v3,v4] (.node [v1103,v1,v2,v3,v4,v5] (.node [v1104,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1105,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1106,v1,v2,v3,v4,v5] (.node [v78,v418,v1,v2,v3,v4] (.node [v1107,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1108,v1,v2,v3,v4,v5] .nil .nil))) (.node [v418,v1,v2,v387,v4,v5] (.node [v418,v1,v2,v3,v79,v4] (.node [v418,v1,v2,v3,v310,v5] (.node [v418,v1,v2,v3,v45,v5] .nil .nil) .nil) (.node [v418,v1,v2,v3,v309,v4] .nil .nil)) (.node [v50,v1,v2,v427,v4,v5] (.node [v50,v1,v2,v3,v4,v5] (.node [v418,v1,v2,v386,v4,v5] .nil .nil) .nil) (.node [v50,v1,v2,v4,v5] .nil .nil)))) (.node [v129,v1,v2,v3,v4,v5] (.node [v49,v1,v2,v3,v428,v5] (.node [v413,v1,v2,v343,v4,v5] (.node [v413,v1,v2,v3,v278,v5] (.node [v413,v1,v2,v46,v4,v5] .nil .nil) .nil) (.node [v49,v1,v2,v3,v4,v5] .nil .nil)) (.node [v129,v1,v2,v33,v439,v5] (.node [v1109,v1,v2,v3,v4,v5] (.node [v49,v1,v2,v3,v5] .nil .nil) .nil) (.node [v129,v1,v2,v3,v4,v128] .nil .nil))) (.node [v412,v1,v2,v81,v4,v5] (.node [v129,v1,v2,v387,v4,v5] (.node [v129,v1,v2,v3,v278,v5] (.node [v129,v1,v2,v3,v4,v979] .nil .nil) .nil) (.node [v412,v76,v1,v2,v3,v4] .nil .nil)) (.node [v412,v1,v2,v352,v4,v5] (.node [v412,v1,v2,v3,v4,v230] .nil .nil) (.node [v76,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrrl = true := by decide +kernel
def tree_5rrrrrr : BinaryTree (List W) := (.node [v1,v51,v2,v3,v4,v5] (.node [v425,v2,v48,v3,v4,v5] (.node [v110,v1,v2,v3,v4,v230] (.node [v110,v1,v2,v3,v122,v5] (.node [v110,v1,v2,v75,v4,v511] (.node [v76,v1,v2,v3,v4,v509] .nil .nil) .nil) (.node [v110,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1110,v1,v2,v3,v4,v5] (.node [v110,v1,v2,v386,v4,v5] (.node [v110,v1,v2,v3,v1025,v5] .nil .nil) .nil) (.node [v422,v1,v51,v3,v4,v5] .nil .nil))) (.node [v1111,v1,v2,v3,v4,v5] (.node [v1112,v1,v2,v3,v4,v5] (.node [v1113,v1,v2,v3,v4,v5] (.node [v1114,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1115,v1,v2,v3,v4,v5] .nil .nil)) (.node [v152,v2,v3,v4,v5,v187] (.node [v211,v212,v3,v4,v5,v187] (.node [v1116,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v152,v2,v3,v4,v5,v423] .nil .nil)))) (.node [v1,v2,v3,v4,v321,v187] (.node [v1,v2,v48,v3,v4,v5] (.node [v1,v139,v3,v4,v5,v187] (.node [v1,v51,v3,v4,v5,v426] (.node [v1,v51,v3,v4,v5] .nil .nil) .nil) (.node [v1,v139,v3,v4,v5,v426] .nil .nil)) (.node [v1,v2,v3,v318,v5,v187] (.node [v1,v2,v3,v1117,v4,v5] (.node [v1,v2,v344,v4,v5,v187] .nil .nil) .nil) (.node [v1,v2,v3,v4,v1118,v5] .nil .nil))) (.node [v1,v2,v185,v4,v5,v187] (.node [v1,v2,v3,v4,v182,v187] (.node [v1,v2,v3,v4,v5,v187] (.node [v1,v2,v3,v4,v5,v1119] .nil .nil) .nil) (.node [v1,v2,v3,v186,v5,v187] .nil .nil)) (.node [v2,v48,v3,v4,v5] (.node [v1,v3,v436,v4,v5,v187] .nil .nil) (.node [v2,v48,v3,v4,v5,v423] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrrr = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := .node [v76,v1,v2,v3,v4,v5] tree_5rrrrrl tree_5rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by
  change (_ && everyKey _ tree_5rrrrrl && everyKey _ tree_5rrrrrr) = true
  rw [ok_tree_5rrrrrl, ok_tree_5rrrrrr]
  decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v1120,v1,v2,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v1121,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1122] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v211,v1123,v3,v4,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v6,v9,v422,v1,v2,v4] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6llllll : BinaryTree (List W) := (.node [v1124,v0,v1,v2,v3,v4,v5] (.node [v394,v0,v1,v2,v3,v4,v5] (.node [v394,v6,v0,v1,v2,v4,v5] (.node [v394,v63,v0,v1,v2,v3,v5] (.node [v394,v28,v0,v1,v2,v3,v4] .nil .nil) (.node [v394,v102,v0,v1,v2,v4,v5] .nil .nil)) (.node [v394,v9,v0,v1,v2,v3,v4] (.node [v394,v11,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v1125,v0,v1,v2,v3,v4,v5] (.node [v1126,v0,v1,v2,v3,v4,v5] (.node [v1127,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1128,v0,v1,v2,v3,v4,v5] (.node [v1129,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v397,v0,v1,v2,v3,v4,v5] (.node [v392,v63,v0,v1,v2,v3,v5] (.node [v1130,v0,v1,v2,v3,v4,v5] (.node [v1131,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v392,v28,v0,v1,v2,v3,v4] .nil .nil)) (.node [v1132,v0,v1,v2,v3,v4,v5] (.node [v392,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v396,v102,v0,v1,v2,v4,v5] (.node [v396,v28,v0,v1,v2,v3,v4] (.node [v1133,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1134,v0,v1,v2,v3,v4,v5] (.node [v396,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllll : everyKey (rowOK 5 tree_5) tree_6llllll = true := by decide +kernel
def tree_6lllllr : BinaryTree (List W) := (.node [v1135,v0,v1,v2,v3,v4,v5] (.node [v401,v28,v0,v1,v2,v3,v4] (.node [v403,v0,v1,v2,v3,v4,v5] (.node [v1136,v0,v1,v2,v3,v4,v5] (.node [v1137,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v403,v28,v0,v1,v2,v3,v4] .nil .nil)) (.node [v1138,v0,v1,v2,v3,v4,v5] (.node [v1139,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v399,v28,v0,v1,v2,v3,v4] (.node [v1140,v0,v1,v2,v3,v4,v5] (.node [v401,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1141,v0,v1,v2,v3,v4,v5] (.node [v399,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v34,v28,v0,v1,v2,v3,v4] (.node [v36,v28,v0,v1,v2,v3,v4] (.node [v405,v0,v1,v2,v3,v4,v5] (.node [v405,v28,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v4,v5] (.node [v36,v6,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v28,v28,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v2,v3,v4,v5] (.node [v34,v11,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v28,v54,v0,v1,v2,v3,v4] (.node [v28,v56,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllllr : everyKey (rowOK 5 tree_5) tree_6lllllr = true := by decide +kernel
def tree_6lllll : BinaryTree (List W) := .node [v1142,v0,v1,v2,v3,v4,v5] tree_6llllll tree_6lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by
  change (_ && everyKey _ tree_6llllll && everyKey _ tree_6lllllr) = true
  rw [ok_tree_6llllll, ok_tree_6lllllr]
  decide +kernel
def tree_6llllrl : BinaryTree (List W) := (.node [v28,v419,v0,v1,v2,v3,v4] (.node [v28,v90,v0,v1,v2,v3,v4] (.node [v28,v63,v0,v1,v2,v3,v5] (.node [v28,v63,v0,v1,v2,v3] (.node [v28,v60,v0,v1,v2,v3,v4] .nil .nil) (.node [v28,v63,v0,v1,v2,v3,v4] .nil .nil)) (.node [v28,v86,v0,v1,v2,v3,v4] (.node [v28,v88,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v28,v102,v0,v1,v2,v4] (.node [v28,v102,v0,v1,v2,v3,v4] (.node [v28,v94,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v416,v0,v1,v2,v3,v4] (.node [v28,v102,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v28,v87,v0,v1,v2,v3,v4] (.node [v28,v130,v0,v1,v2,v3,v4] (.node [v28,v407,v0,v1,v2,v3,v4] (.node [v28,v414,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v420,v0,v1,v2,v3,v4] (.node [v28,v138,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v28,v131,v0,v1,v2,v3,v4] (.node [v28,v421,v0,v1,v2,v3,v4] (.node [v28,v55,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v417,v0,v1,v2,v3,v4] (.node [v28,v151,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllrl : everyKey (rowOK 5 tree_5) tree_6llllrl = true := by decide +kernel
def tree_6llllrr : BinaryTree (List W) := (.node [v28,v0,v418,v1,v2,v3,v4] (.node [v28,v11,v0,v1,v2,v3,v4] (.node [v28,v6,v0,v1,v2,v4] (.node [v28,v424,v0,v1,v2,v3,v4] (.node [v28,v57,v0,v1,v2,v3,v4] .nil .nil) (.node [v28,v6,v0,v1,v2,v3,v4] .nil .nil)) (.node [v28,v11,v0,v1,v2,v3] (.node [v28,v6,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v28,v9,v1,v2,v3,v4] (.node [v28,v9,v0,v1,v2,v3,v4] (.node [v28,v11,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v28,v0,v0,v1,v2,v3,v4] (.node [v28,v9,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v28,v0,v433,v1,v2,v3,v4] (.node [v28,v0,v422,v1,v2,v3,v4] (.node [v28,v0,v412,v1,v2,v3,v4] (.node [v28,v0,v413,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v0,v211,v1,v2,v3,v4] (.node [v28,v0,v425,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v28,v0,v406,v1,v2,v3,v4] (.node [v28,v0,v218,v1,v2,v3,v4] (.node [v28,v0,v266,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v0,v1,v435,v2,v3,v4] (.node [v28,v0,v1,v404,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllrr : everyKey (rowOK 5 tree_5) tree_6llllrr = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := .node [v28,v89,v0,v1,v2,v3,v4] tree_6llllrl tree_6llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by
  change (_ && everyKey _ tree_6llllrl && everyKey _ tree_6llllrr) = true
  rw [ok_tree_6llllrl, ok_tree_6llllrr]
  decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v28,v52,v0,v1,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrll : BinaryTree (List W) := (.node [v28,v0,v1,v2,v3,v395,v4] (.node [v28,v0,v1,v2,v355,v3,v4] (.node [v28,v0,v1,v2,v212,v3,v4] (.node [v28,v0,v1,v402,v2,v3,v4] (.node [v28,v0,v1,v222,v2,v3,v4] .nil .nil) (.node [v28,v0,v1,v2,v400,v3,v4] .nil .nil)) (.node [v28,v0,v1,v2,v75,v3,v4] (.node [v28,v0,v1,v2,v33,v3,v4] .nil .nil) .nil)) (.node [v28,v0,v1,v2,v3,v434,v4] (.node [v28,v0,v1,v2,v3,v427,v4] (.node [v28,v0,v1,v2,v3,v409,v4] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v296,v4] (.node [v28,v0,v1,v2,v3,v436,v4] .nil .nil) .nil))) (.node [v28,v0,v1,v2,v3,v4,v439] (.node [v28,v0,v1,v2,v3,v4,v428] (.node [v28,v0,v1,v2,v3,v4,v410] (.node [v28,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v4,v271] (.node [v28,v0,v1,v2,v3,v4,v267] .nil .nil) .nil)) (.node [v28,v0,v1,v2,v3,v4,v219] (.node [v28,v0,v1,v2,v3,v4,v509] (.node [v28,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v4,v511] (.node [v28,v0,v1,v2,v3,v4,v223] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrll : everyKey (rowOK 5 tree_5) tree_6lllrll = true := by decide +kernel
def tree_6lllrlr : BinaryTree (List W) := (.node [v56,v102,v0,v1,v2,v4,v5] (.node [v1143,v0,v1,v2,v3,v4,v5] (.node [v28,v412,v1,v2,v3,v4,v5] (.node [v28,v0,v1,v2,v3,v4,v423] (.node [v28,v0,v1,v2,v3,v4,v426] .nil .nil) (.node [v28,v412,v1,v2,v3,v4] .nil .nil)) (.node [v1144,v0,v1,v2,v3,v4,v5] (.node [v463,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1145,v0,v1,v2,v3,v4,v5] (.node [v1146,v0,v1,v2,v3,v4,v5] (.node [v1147,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v56,v63,v0,v1,v2,v3,v5] (.node [v1148,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v56,v9,v0,v1,v2,v3,v4] (.node [v56,v57,v0,v2,v3,v4,v5] (.node [v56,v57,v0,v2,v3,v4] (.node [v56,v57,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v11,v0,v1,v2,v3,v5] (.node [v56,v6,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v1,v2,v3,v169,v5] (.node [v56,v0,v218,v2,v3,v4,v5] .nil .nil) .nil) (.node [v56,v0,v1,v2,v3,v170,v5] (.node [v56,v0,v1,v2,v3,v4,v219] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrlr : everyKey (rowOK 5 tree_5) tree_6lllrlr = true := by decide +kernel
def tree_6lllrl : BinaryTree (List W) := .node [v28,v0,v1,v2,v3,v4,v199] tree_6lllrll tree_6lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by
  change (_ && everyKey _ tree_6lllrll && everyKey _ tree_6lllrlr) = true
  rw [ok_tree_6lllrll, ok_tree_6lllrlr]
  decide +kernel
def tree_6lllrrl : BinaryTree (List W) := (.node [v1149,v0,v1,v2,v3,v4,v5] (.node [v54,v6,v0,v1,v2,v4,v5] (.node [v54,v55,v0,v1,v2,v3,v4] (.node [v54,v63,v0,v1,v2,v3,v5] (.node [v1150,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v54,v102,v0,v1,v2,v4,v5] .nil .nil)) (.node [v54,v55,v0,v1,v3,v4,v5] (.node [v54,v55,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v54,v0,v1,v222,v3,v4,v5] (.node [v54,v9,v0,v1,v2,v3,v4] (.node [v54,v11,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v54,v0,v1,v2,v3,v4,v223] (.node [v54,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v52,v407,v0,v1,v2,v4] (.node [v52,v63,v0,v1,v2,v3,v5] (.node [v52,v60,v0,v1,v2,v3,v4] (.node [v1151,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v52,v407,v0,v1,v2,v3,v4] (.node [v52,v102,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v52,v11,v0,v1,v2,v3,v5] (.node [v52,v6,v0,v1,v2,v4,v5] (.node [v52,v407,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v52,v0,v1,v2,v75,v4,v5] (.node [v52,v9,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrrl : everyKey (rowOK 5 tree_5) tree_6lllrrl = true := by decide +kernel
def tree_6lllrrr : BinaryTree (List W) := (.node [v60,v6,v0,v1,v2,v4,v5] (.node [v60,v94,v0,v1,v2,v3] (.node [v47,v0,v1,v2,v3,v4] (.node [v52,v0,v1,v2,v3,v4,v511] (.node [v52,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v47,v0,v1,v2,v3,v427,v4] .nil .nil)) (.node [v60,v63,v0,v1,v2,v3,v5] (.node [v47,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v60,v102,v0,v1,v2,v4,v5] (.node [v60,v94,v0,v1,v2,v3,v5] (.node [v60,v94,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v60,v57,v0,v1,v2,v3,v4] (.node [v60,v414,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v60,v0,v1,v2,v3,v4,v219] (.node [v60,v0,v1,v2,v75,v3,v4] (.node [v60,v9,v0,v1,v2,v3,v4] (.node [v60,v11,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v60,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v1,v2,v3,v296,v5] .nil .nil) .nil)) (.node [v62,v0,v1,v2,v3,v4] (.node [v60,v0,v1,v2,v3,v439,v5] (.node [v60,v0,v1,v2,v3,v4,v199] .nil .nil) .nil) (.node [v62,v0,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v2,v3,v4,v428] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrrr : everyKey (rowOK 5 tree_5) tree_6lllrrr = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := .node [v52,v0,v1,v2,v3,v296,v4] tree_6lllrrl tree_6lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by
  change (_ && everyKey _ tree_6lllrrl && everyKey _ tree_6lllrrr) = true
  rw [ok_tree_6lllrrl, ok_tree_6lllrrr]
  decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v1152,v0,v1,v2,v3,v4,v5] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v28,v0,v1,v270,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrlll : BinaryTree (List W) := (.node [v480,v63,v0,v1,v2,v3,v5] (.node [v66,v0,v1,v2,v3,v4] (.node [v1153,v0,v1,v2,v3,v4,v5] (.node [v67,v0,v1,v2,v3,v4,v439] (.node [v67,v0,v1,v2,v3,v4] .nil .nil) (.node [v67,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v479,v0,v1,v2,v3,v4,v5] (.node [v1154,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v65,v0,v1,v2,v3,v4] (.node [v66,v0,v1,v2,v3,v4,v426] (.node [v66,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v65,v0,v1,v2,v3,v4,v423] (.node [v65,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1155,v0,v1,v2,v3,v4,v5] (.node [v1156,v0,v1,v2,v3,v4,v5] (.node [v480,v0,v1,v2,v3,v4,v5] (.node [v480,v102,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1157,v0,v1,v2,v3,v4,v5] (.node [v1158,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v493,v0,v1,v2,v3,v4,v5] (.node [v493,v63,v0,v1,v2,v3,v5] (.node [v1159,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1160,v0,v1,v2,v3,v4,v5] (.node [v1161,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlll : everyKey (rowOK 5 tree_5) tree_6llrlll = true := by decide +kernel
def tree_6llrllr : BinaryTree (List W) := (.node [v72,v9,v0,v1,v2,v3,v4] (.node [v499,v0,v1,v2,v3,v4,v5] (.node [v581,v0,v1,v2,v3,v4,v5] (.node [v1162,v0,v1,v2,v3,v4,v5] (.node [v495,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v581,v63,v0,v1,v2,v3,v5] .nil .nil)) (.node [v499,v63,v0,v1,v2,v3,v5] (.node [v1163,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v68,v6,v0,v1,v2,v4,v5] (.node [v68,v63,v0,v1,v2,v3,v5] (.node [v1164,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v72,v63,v0,v1,v2,v3,v5] (.node [v68,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v63,v94,v0,v1,v2,v3,v5] (.node [v63,v88,v0,v1,v2,v3,v5] (.node [v63,v63,v0,v1,v2,v3,v5] (.node [v72,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v63,v90,v0,v1,v2,v3,v5] (.node [v63,v86,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v63,v102,v0,v1,v2,v5] (.node [v63,v102,v0,v1,v2,v4,v5] (.node [v63,v102,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v63,v419,v0,v1,v2,v3,v5] (.node [v63,v416,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrllr : everyKey (rowOK 5 tree_5) tree_6llrllr = true := by decide +kernel
def tree_6llrll : BinaryTree (List W) := .node [v495,v63,v0,v1,v2,v3,v5] tree_6llrlll tree_6llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by
  change (_ && everyKey _ tree_6llrlll && everyKey _ tree_6llrllr) = true
  rw [ok_tree_6llrlll, ok_tree_6llrllr]
  decide +kernel
def tree_6llrlrl : BinaryTree (List W) := (.node [v63,v424,v0,v1,v2,v3,v5] (.node [v63,v421,v0,v1,v2,v3,v5] (.node [v63,v420,v0,v1,v2,v3,v5] (.node [v63,v130,v0,v1,v2,v3,v5] (.node [v63,v407,v0,v1,v2,v3,v5] .nil .nil) (.node [v63,v138,v0,v1,v2,v3,v5] .nil .nil)) (.node [v63,v55,v0,v1,v2,v3,v5] (.node [v63,v87,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v63,v417,v0,v1,v2,v3,v5] (.node [v63,v151,v0,v1,v2,v3,v5] (.node [v63,v131,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v63,v57,v0,v1,v2,v3,v5] (.node [v63,v89,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v63,v11,v1,v2,v3,v5] (.node [v63,v6,v0,v1,v2,v5] (.node [v63,v6,v0,v1,v2,v4,v5] (.node [v63,v6,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v63,v11,v1,v2,v3,v4,v5] (.node [v63,v11,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v63,v9,v0,v1,v2,v3,v5] (.node [v63,v9,v0,v1,v2,v3,v4] (.node [v63,v9,v0,v1,v2,v3] .nil .nil) .nil) (.node [v63,v0,v418,v1,v2,v3,v5] (.node [v63,v0,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlrl : everyKey (rowOK 5 tree_5) tree_6llrlrl = true := by decide +kernel
def tree_6llrlrr : BinaryTree (List W) := (.node [v63,v0,v1,v222,v2,v3,v5] (.node [v63,v0,v500,v1,v2,v3,v5] (.node [v63,v0,v211,v1,v2,v3,v5] (.node [v63,v0,v422,v1,v2,v3,v5] (.node [v63,v0,v412,v1,v2,v3,v5] .nil .nil) (.node [v63,v0,v425,v1,v2,v3,v5] .nil .nil)) (.node [v63,v0,v266,v1,v2,v3,v5] (.node [v63,v0,v433,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v63,v0,v1,v435,v2,v3,v5] (.node [v63,v0,v1,v494,v2,v3,v5] (.node [v63,v0,v218,v1,v2,v3,v5] .nil .nil) .nil) (.node [v63,v0,v1,v496,v2,v3,v5] (.node [v63,v0,v1,v270,v2,v3,v5] .nil .nil) .nil))) (.node [v63,v0,v1,v2,v3,v502,v5] (.node [v63,v0,v1,v2,v33,v3,v5] (.node [v63,v0,v1,v2,v212,v3,v5] (.node [v63,v0,v1,v2,v544,v3,v5] .nil .nil) .nil) (.node [v63,v0,v1,v2,v75,v3,v5] (.node [v63,v0,v1,v2,v347,v3,v5] .nil .nil) .nil)) (.node [v63,v0,v1,v2,v3,v436,v5] (.node [v63,v0,v1,v2,v3,v434,v5] (.node [v63,v0,v1,v2,v3,v427,v5] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v4,v5] (.node [v63,v0,v1,v2,v3,v296,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlrr : everyKey (rowOK 5 tree_5) tree_6llrlrr = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := .node [v63,v0,v413,v1,v2,v3,v5] tree_6llrlrl tree_6llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by
  change (_ && everyKey _ tree_6llrlrl && everyKey _ tree_6llrlrr) = true
  rw [ok_tree_6llrlrl, ok_tree_6llrlrr]
  decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v63,v414,v0,v1,v2,v3,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrll : BinaryTree (List W) := (.node [v63,v0,v1,v2,v3,v5,v423] (.node [v63,v0,v1,v2,v3,v5,v509] (.node [v63,v0,v1,v2,v3,v439,v5] (.node [v63,v0,v1,v2,v3,v267,v5] (.node [v63,v0,v1,v2,v3,v393,v5] .nil .nil) (.node [v63,v0,v1,v2,v3,v271,v5] .nil .nil)) (.node [v63,v0,v1,v2,v3,v5,v503] (.node [v63,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v63,v0,v1,v2,v3,v5,v511] (.node [v63,v0,v1,v2,v3,v5,v223] (.node [v63,v0,v1,v2,v3,v5,v219] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v5,v426] (.node [v63,v0,v1,v2,v3,v5,v199] .nil .nil) .nil))) (.node [v1165,v0,v1,v2,v3,v4,v5] (.node [v84,v0,v1,v2,v3,v4,v5] (.node [v63,v413,v1,v2,v3,v5] (.node [v63,v413,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1166,v0,v1,v2,v3,v4,v5] (.node [v536,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1167,v0,v1,v2,v3,v4,v5] (.node [v1168,v0,v1,v2,v3,v4,v5] (.node [v1169,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v88,v102,v0,v1,v2,v4,v5] (.node [v1170,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrll : everyKey (rowOK 5 tree_5) tree_6llrrll = true := by decide +kernel
def tree_6llrrlr : BinaryTree (List W) := (.node [v1171,v0,v1,v2,v3,v4,v5] (.node [v88,v0,v1,v2,v3,v4,v167] (.node [v88,v11,v0,v1,v2,v3,v5] (.node [v88,v89,v0,v2,v3,v5] (.node [v88,v89,v0,v2,v3,v4,v5] .nil .nil) (.node [v88,v6,v0,v1,v2,v4,v5] .nil .nil)) (.node [v88,v0,v266,v2,v3,v4,v5] (.node [v88,v9,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v88,v0,v1,v2,v3,v267,v5] (.node [v88,v0,v1,v2,v3,v4,v174] (.node [v88,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1172,v0,v1,v2,v3,v4,v5] (.node [v541,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v86,v11,v0,v1,v2,v3,v5] (.node [v86,v87,v0,v1,v3,v4,v5] (.node [v86,v87,v0,v1,v2,v3,v5] (.node [v86,v102,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v86,v6,v0,v1,v2,v4,v5] (.node [v86,v87,v0,v1,v3,v5] .nil .nil) .nil)) (.node [v86,v0,v1,v2,v3,v4,v5] (.node [v86,v0,v1,v270,v3,v4,v5] (.node [v86,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1173,v0,v1,v2,v3,v4,v5] (.node [v86,v0,v1,v2,v3,v271,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrlr : everyKey (rowOK 5 tree_5) tree_6llrrlr = true := by decide +kernel
def tree_6llrrl : BinaryTree (List W) := .node [v88,v89,v0,v1,v2,v3,v5] tree_6llrrll tree_6llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by
  change (_ && everyKey _ tree_6llrrll && everyKey _ tree_6llrrlr) = true
  rw [ok_tree_6llrrll, ok_tree_6llrrlr]
  decide +kernel
def tree_6llrrrl : BinaryTree (List W) := (.node [v90,v0,v1,v2,v3,v439,v5] (.node [v90,v6,v0,v1,v2,v4,v5] (.node [v90,v414,v0,v1,v2,v3,v5] (.node [v90,v94,v0,v1,v2,v3,v5] (.node [v1174,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v90,v102,v0,v1,v2,v4,v5] .nil .nil)) (.node [v90,v414,v0,v1,v2,v5] (.node [v90,v414,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v90,v0,v1,v2,v33,v4,v5] (.node [v90,v9,v0,v1,v2,v3,v4] (.node [v90,v11,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v90,v0,v1,v2,v3,v4,v5] (.node [v90,v0,v1,v2,v3,v296,v5] .nil .nil) .nil))) (.node [v94,v407,v0,v1,v2,v3,v4] (.node [v95,v0,v1,v2,v3,v4,v5] (.node [v95,v0,v1,v2,v3,v427,v5] (.node [v1175,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v94,v102,v0,v1,v2,v4,v5] (.node [v95,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v94,v11,v0,v1,v2,v3,v5] (.node [v94,v6,v0,v1,v2,v4,v5] (.node [v94,v89,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v94,v0,v1,v2,v33,v3,v5] (.node [v94,v9,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrrl : everyKey (rowOK 5 tree_5) tree_6llrrrl = true := by decide +kernel
def tree_6llrrrr : BinaryTree (List W) := (.node [v1176,v0,v1,v2,v3,v4,v5] (.node [v97,v0,v1,v2,v3,v5,v509] (.node [v94,v0,v1,v2,v3,v5,v199] (.node [v94,v0,v1,v2,v3,v4,v511] (.node [v94,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v94,v0,v1,v2,v3,v267,v5] .nil .nil)) (.node [v97,v0,v1,v2,v3,v5] (.node [v97,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v93,v0,v1,v2,v3,v5] (.node [v93,v0,v1,v2,v3,v4,v5] (.node [v1177,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1178,v0,v1,v2,v3,v4,v5] (.node [v93,v0,v1,v2,v3,v5,v511] .nil .nil) .nil))) (.node [v99,v0,v1,v2,v3,v5,v423] (.node [v100,v0,v1,v2,v3,v5,v426] (.node [v100,v0,v1,v2,v3,v5] (.node [v100,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v99,v0,v1,v2,v3,v5] (.node [v99,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v579,v102,v0,v1,v2,v4,v5] (.node [v1179,v0,v1,v2,v3,v4,v5] (.node [v470,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1180,v0,v1,v2,v3,v4,v5] (.node [v579,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrrr : everyKey (rowOK 5 tree_5) tree_6llrrrr = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := .node [v94,v0,v1,v2,v3,v296,v4] tree_6llrrrl tree_6llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by
  change (_ && everyKey _ tree_6llrrrl && everyKey _ tree_6llrrrr) = true
  rw [ok_tree_6llrrrl, ok_tree_6llrrrr]
  decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v1181,v0,v1,v2,v3,v4,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v63,v0,v1,v2,v3,v428,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v1182,v0,v1,v2,v3,v4,v5] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrllll : BinaryTree (List W) := (.node [v466,v102,v0,v1,v2,v4,v5] (.node [v1183,v0,v1,v2,v3,v4,v5] (.node [v569,v102,v0,v1,v2,v4,v5] (.node [v571,v0,v1,v2,v3,v4,v5] (.node [v571,v102,v0,v1,v2,v4,v5] .nil .nil) (.node [v1184,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1185,v0,v1,v2,v3,v4,v5] (.node [v569,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v543,v102,v0,v1,v2,v4,v5] (.node [v567,v0,v1,v2,v3,v4,v5] (.node [v567,v102,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v543,v0,v1,v2,v3,v4,v5] (.node [v543,v11,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v102,v414,v0,v1,v2,v4,v5] (.node [v102,v102,v0,v1,v2,v4,v5] (.node [v466,v0,v1,v2,v3,v4,v5] (.node [v466,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v102,v419,v0,v1,v2,v4,v5] (.node [v102,v416,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v102,v138,v0,v1,v2,v4,v5] (.node [v102,v130,v0,v1,v2,v4,v5] (.node [v102,v407,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v102,v87,v0,v1,v2,v4,v5] (.node [v102,v420,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllll : everyKey (rowOK 5 tree_5) tree_6lrllll = true := by decide +kernel
def tree_6lrlllr : BinaryTree (List W) := (.node [v102,v11,v0,v1,v2,v5] (.node [v102,v424,v0,v1,v2,v4,v5] (.node [v102,v417,v0,v1,v2,v4,v5] (.node [v102,v131,v0,v1,v2,v4,v5] (.node [v102,v421,v0,v1,v2,v4,v5] .nil .nil) (.node [v102,v151,v0,v1,v2,v4,v5] .nil .nil)) (.node [v102,v57,v0,v1,v2,v4,v5] (.node [v102,v89,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v102,v6,v1,v2,v4,v5] (.node [v102,v6,v1,v2,v3,v4,v5] (.node [v102,v6,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v102,v11,v0,v1,v2,v4,v5] (.node [v102,v11,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v102,v0,v413,v1,v2,v4,v5] (.node [v102,v9,v0,v1,v2,v4,v5] (.node [v102,v9,v0,v1,v2,v4] (.node [v102,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v102,v0,v418,v1,v2,v4,v5] (.node [v102,v0,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v102,v0,v425,v1,v2,v4,v5] (.node [v102,v0,v422,v1,v2,v4,v5] (.node [v102,v0,v412,v1,v2,v4,v5] .nil .nil) .nil) (.node [v102,v0,v433,v1,v2,v4,v5] (.node [v102,v0,v211,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlllr : everyKey (rowOK 5 tree_5) tree_6lrlllr = true := by decide +kernel
def tree_6lrlll : BinaryTree (List W) := .node [v102,v55,v0,v1,v2,v4,v5] tree_6lrllll tree_6lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by
  change (_ && everyKey _ tree_6lrllll && everyKey _ tree_6lrlllr) = true
  rw [ok_tree_6lrllll, ok_tree_6lrlllr]
  decide +kernel
def tree_6lrllrl : BinaryTree (List W) := (.node [v102,v0,v1,v2,v427,v4,v5] (.node [v102,v0,v1,v222,v2,v4,v5] (.node [v102,v0,v1,v435,v2,v4,v5] (.node [v102,v0,v218,v1,v2,v4,v5] (.node [v102,v0,v266,v1,v2,v4,v5] .nil .nil) (.node [v102,v0,v1,v572,v2,v4,v5] .nil .nil)) (.node [v102,v0,v1,v270,v2,v4,v5] (.node [v102,v0,v1,v580,v2,v4,v5] .nil .nil) .nil)) (.node [v102,v0,v1,v2,v33,v4,v5] (.node [v102,v0,v1,v2,v212,v4,v5] (.node [v102,v0,v1,v2,v568,v4,v5] .nil .nil) .nil) (.node [v102,v0,v1,v2,v3,v4,v5] (.node [v102,v0,v1,v2,v75,v4,v5] .nil .nil) .nil))) (.node [v102,v0,v1,v2,v4,v565,v5] (.node [v102,v0,v1,v2,v434,v4,v5] (.node [v102,v0,v1,v2,v357,v4,v5] (.node [v102,v0,v1,v2,v349,v4,v5] .nil .nil) .nil) (.node [v102,v0,v1,v2,v296,v4,v5] (.node [v102,v0,v1,v2,v436,v4,v5] .nil .nil) .nil)) (.node [v102,v0,v1,v2,v4,v271,v5] (.node [v102,v0,v1,v2,v4,v267,v5] (.node [v102,v0,v1,v2,v4,v428,v5] .nil .nil) .nil) (.node [v102,v0,v1,v2,v4,v5] (.node [v102,v0,v1,v2,v4,v439,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllrl : everyKey (rowOK 5 tree_5) tree_6lrllrl = true := by decide +kernel
def tree_6lrllrr : BinaryTree (List W) := (.node [v610,v0,v1,v2,v3,v4,v5] (.node [v102,v0,v1,v2,v4,v5,v423] (.node [v102,v0,v1,v2,v4,v5,v511] (.node [v102,v0,v1,v2,v4,v5,v219] (.node [v102,v0,v1,v2,v4,v5,v509] .nil .nil) (.node [v102,v0,v1,v2,v4,v5,v223] .nil .nil)) (.node [v102,v0,v1,v2,v4,v5,v426] (.node [v102,v0,v1,v2,v4,v5,v199] .nil .nil) .nil)) (.node [v108,v0,v1,v2,v3,v4,v5] (.node [v102,v418,v1,v2,v4,v5] (.node [v102,v418,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v609,v0,v1,v2,v3,v4,v5] (.node [v114,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v416,v417,v0,v1,v2,v4,v5] (.node [v1186,v0,v1,v2,v3,v4,v5] (.node [v1187,v0,v1,v2,v3,v4,v5] (.node [v1188,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1189,v0,v1,v2,v3,v4,v5] (.node [v1190,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v416,v6,v0,v1,v2,v4,v5] (.node [v416,v417,v0,v2,v4,v5] (.node [v416,v417,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v416,v9,v0,v1,v2,v3,v4] (.node [v416,v11,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllrr : everyKey (rowOK 5 tree_5) tree_6lrllrr = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := .node [v102,v0,v1,v2,v4,v5,v574] tree_6lrllrl tree_6lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by
  change (_ && everyKey _ tree_6lrllrl && everyKey _ tree_6lrllrr) = true
  rw [ok_tree_6lrllrl, ok_tree_6lrllrr]
  decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v102,v0,v570,v1,v2,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrll : BinaryTree (List W) := (.node [v419,v9,v0,v1,v2,v3,v4] (.node [v419,v130,v0,v1,v3,v4,v5] (.node [v1191,v0,v1,v2,v3,v4,v5] (.node [v416,v0,v1,v2,v434,v4,v5] (.node [v416,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1192,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1193,v0,v1,v2,v3,v4,v5] (.node [v1194,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v419,v420,v0,v1,v4,v5] (.node [v419,v420,v0,v1,v3,v4,v5] (.node [v419,v420,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v419,v11,v0,v1,v2,v3,v5] (.node [v419,v6,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v419,v0,v1,v3,v4,v5,v426] (.node [v419,v0,v1,v435,v3,v4,v5] (.node [v419,v0,v211,v1,v3,v4,v5] (.node [v419,v0,v422,v1,v3,v4,v5] .nil .nil) .nil) (.node [v419,v0,v1,v2,v436,v4,v5] (.node [v419,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v612,v0,v1,v2,v3,v4,v5] (.node [v1195,v0,v1,v2,v3,v4,v5] (.node [v1196,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v414,v6,v0,v1,v2,v4,v5] (.node [v414,v89,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrll : everyKey (rowOK 5 tree_5) tree_6lrlrll = true := by decide +kernel
def tree_6lrlrlr : BinaryTree (List W) := (.node [v407,v57,v0,v1,v2,v3,v4] (.node [v117,v0,v1,v2,v75,v3,v5] (.node [v414,v0,v1,v2,v3,v267,v5] (.node [v414,v0,v1,v2,v33,v3,v5] (.node [v414,v9,v0,v1,v2,v3,v4] .nil .nil) (.node [v414,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v414,v0,v1,v2,v4,v439,v5] (.node [v414,v0,v1,v2,v3,v5,v199] .nil .nil) .nil)) (.node [v118,v0,v1,v2,v3,v4,v5] (.node [v117,v0,v1,v2,v3,v5] (.node [v117,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v118,v0,v1,v2,v4,v5] (.node [v118,v0,v1,v2,v4,v428,v5] .nil .nil) .nil))) (.node [v407,v0,v1,v2,v3,v4,v219] (.node [v407,v9,v0,v1,v2,v3,v4] (.node [v407,v11,v0,v1,v2,v3,v5] (.node [v407,v6,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v407,v0,v1,v2,v3,v4,v5] (.node [v407,v0,v1,v2,v75,v3,v4] .nil .nil) .nil)) (.node [v111,v0,v1,v2,v3,v4,v5] (.node [v407,v0,v1,v2,v4,v5,v511] (.node [v407,v0,v1,v2,v3,v4,v199] .nil .nil) .nil) (.node [v111,v0,v1,v2,v4,v5,v509] (.node [v111,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrlr : everyKey (rowOK 5 tree_5) tree_6lrlrlr = true := by decide +kernel
def tree_6lrlrl : BinaryTree (List W) := .node [v414,v11,v0,v1,v2,v3,v5] tree_6lrlrll tree_6lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by
  change (_ && everyKey _ tree_6lrlrll && everyKey _ tree_6lrlrlr) = true
  rw [ok_tree_6lrlrll, ok_tree_6lrlrlr]
  decide +kernel
def tree_6lrlrrl : BinaryTree (List W) := (.node [v124,v0,v1,v2,v3,v4] (.node [v120,v0,v1,v2,v4,v5,v423] (.node [v121,v0,v1,v2,v4,v5,v426] (.node [v121,v0,v1,v2,v3,v4,v5] (.node [v1197,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v121,v0,v1,v2,v4,v5] .nil .nil)) (.node [v120,v0,v1,v2,v4,v5] (.node [v120,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1198,v0,v1,v2,v3,v4,v5] (.node [v1199,v0,v1,v2,v3,v4,v5] (.node [v1200,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v124,v0,v1,v2,v33,v3,v4] (.node [v1201,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1202,v0,v1,v2,v3,v4,v5] (.node [v1203,v0,v1,v2,v3,v4,v5] (.node [v1204,v0,v1,v2,v3,v4,v5] (.node [v124,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v630,v0,v1,v2,v3,v4,v5] (.node [v1205,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1206,v0,v1,v2,v3,v4,v5] (.node [v132,v0,v1,v2,v3,v4,v5] (.node [v132,v6,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v134,v0,v1,v2,v3,v4,v5] (.node [v134,v11,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrrl : everyKey (rowOK 5 tree_5) tree_6lrlrrl = true := by decide +kernel
def tree_6lrlrrr : BinaryTree (List W) := (.node [v130,v0,v1,v270,v3,v4,v5] (.node [v130,v131,v0,v3,v4,v5] (.node [v130,v421,v0,v1,v3,v4,v5] (.node [v130,v87,v0,v1,v3,v4,v5] (.node [v1207,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v130,v55,v0,v1,v3,v4,v5] .nil .nil)) (.node [v130,v131,v0,v2,v3,v4,v5] (.node [v130,v131,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v130,v11,v0,v1,v2,v3,v5] (.node [v130,v6,v0,v1,v2,v4,v5] (.node [v130,v151,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v130,v0,v211,v2,v3,v4,v5] (.node [v130,v9,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v136,v9,v0,v1,v2,v3,v4] (.node [v130,v0,v1,v212,v3,v4,v5] (.node [v130,v0,v1,v2,v3,v4,v5] (.node [v130,v0,v1,v222,v3,v4,v5] .nil .nil) .nil) (.node [v1208,v0,v1,v2,v3,v4,v5] (.node [v130,v0,v1,v3,v436,v4,v5] .nil .nil) .nil)) (.node [v138,v424,v1,v2,v3,v4,v5] (.node [v138,v131,v0,v2,v3,v4,v5] (.node [v136,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v138,v11,v0,v1,v2,v3,v5] (.node [v138,v6,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrrr : everyKey (rowOK 5 tree_5) tree_6lrlrrr = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := .node [v1209,v0,v1,v2,v3,v4,v5] tree_6lrlrrl tree_6lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by
  change (_ && everyKey _ tree_6lrlrrl && everyKey _ tree_6lrlrrr) = true
  rw [ok_tree_6lrlrrl, ok_tree_6lrlrrr]
  decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v1210,v0,v1,v2,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v416,v0,v433,v2,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrlll : BinaryTree (List W) := (.node [v640,v0,v1,v2,v3,v4,v5] (.node [v1211,v0,v1,v2,v3,v4,v5] (.node [v138,v0,v2,v3,v4,v5,v423] (.node [v138,v0,v211,v2,v3,v4,v5] (.node [v138,v0,v425,v2,v3,v4,v5] .nil .nil) (.node [v138,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v138,v2,v3,v4,v5,v423] (.node [v138,v1,v2,v3,v4,v5,v423] .nil .nil) .nil)) (.node [v638,v0,v1,v2,v3,v4,v5] (.node [v1212,v0,v1,v2,v3,v4,v5] (.node [v639,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1213,v0,v1,v2,v3,v4,v5] (.node [v1214,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v145,v0,v1,v2,v3,v4,v5] (.node [v1215,v0,v1,v2,v3,v4,v5] (.node [v1216,v0,v1,v2,v3,v4,v5] (.node [v1217,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v145,v6,v0,v1,v2,v4,v5] (.node [v1218,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v420,v11,v0,v1,v2,v3,v5] (.node [v420,v6,v0,v1,v2,v4,v5] (.node [v420,v417,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v420,v0,v1,v435,v2,v4,v5] (.node [v420,v9,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlll : everyKey (rowOK 5 tree_5) tree_6lrrlll = true := by decide +kernel
def tree_6lrrllr : BinaryTree (List W) := (.node [v87,v0,v1,v270,v2,v3,v5] (.node [v143,v0,v1,v2,v3,v4,v5] (.node [v1219,v0,v1,v2,v3,v4,v5] (.node [v420,v0,v1,v3,v436,v4,v5] (.node [v420,v0,v1,v2,v434,v4,v5] .nil .nil) (.node [v1220,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v143,v11,v0,v1,v2,v3,v5] (.node [v1221,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v87,v11,v0,v1,v2,v3,v5] (.node [v87,v6,v0,v1,v2,v4,v5] (.node [v87,v89,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v87,v0,v211,v1,v3,v4,v5] (.node [v87,v9,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v142,v0,v1,v3,v4,v267,v5] (.node [v87,v0,v1,v3,v4,v271,v5] (.node [v87,v0,v1,v2,v3,v267,v5] (.node [v87,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v142,v0,v1,v2,v3,v4,v5] (.node [v1222,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v147,v0,v1,v2,v3,v4,v5] (.node [v147,v9,v0,v1,v2,v3,v4] (.node [v142,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v55,v6,v0,v1,v2,v4,v5] (.node [v55,v57,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrllr : everyKey (rowOK 5 tree_5) tree_6lrrllr = true := by decide +kernel
def tree_6lrrll : BinaryTree (List W) := .node [v420,v0,v1,v2,v3,v4,v5] tree_6lrrlll tree_6lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by
  change (_ && everyKey _ tree_6lrrlll && everyKey _ tree_6lrrllr) = true
  rw [ok_tree_6lrrlll, ok_tree_6lrrllr]
  decide +kernel
def tree_6lrrlrl : BinaryTree (List W) := (.node [v421,v6,v0,v1,v2,v4,v5] (.node [v141,v0,v1,v2,v3,v4,v5] (.node [v55,v0,v1,v2,v3,v4,v5] (.node [v55,v0,v211,v1,v3,v4,v5] (.node [v55,v9,v0,v1,v2,v3,v4] .nil .nil) (.node [v55,v0,v1,v222,v2,v3,v4] .nil .nil)) (.node [v55,v0,v1,v3,v4,v5,v223] (.node [v55,v0,v1,v2,v3,v4,v219] .nil .nil) .nil)) (.node [v1223,v0,v1,v2,v3,v4,v5] (.node [v141,v0,v1,v3,v4,v5,v219] (.node [v141,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v421,v424,v1,v2,v3,v4,v5] (.node [v421,v151,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v421,v0,v1,v3,v4,v5,v426] (.node [v421,v0,v422,v1,v3,v4,v5] (.node [v421,v9,v0,v1,v2,v3,v4] (.node [v421,v11,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v421,v0,v1,v2,v3,v4,v5] (.node [v421,v0,v211,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v421,v1,v2,v3,v4,v5,v423] (.node [v421,v422,v1,v3,v4,v5] (.node [v421,v422,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v150,v0,v1,v2,v3,v4,v5] (.node [v1224,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlrl : everyKey (rowOK 5 tree_5) tree_6lrrlrl = true := by decide +kernel
def tree_6lrrlrr : BinaryTree (List W) := (.node [v1225,v0,v1,v2,v3,v4,v5] (.node [v657,v0,v1,v2,v3,v4,v5] (.node [v1226,v0,v1,v2,v3,v4,v5] (.node [v1227,v0,v1,v2,v3,v4,v5] (.node [v150,v0,v1,v3,v4,v5,v423] .nil .nil) (.node [v1228,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1229,v0,v1,v2,v3,v4,v5] (.node [v1230,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1231,v0,v1,v2,v3,v4,v5] (.node [v658,v0,v1,v2,v3,v4,v5] (.node [v1232,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1233,v0,v1,v2,v3,v4,v5] (.node [v659,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v157,v0,v1,v2,v3,v4,v5] (.node [v154,v0,v1,v2,v3,v4,v5] (.node [v154,v6,v0,v1,v2,v4,v5] (.node [v1234,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v157,v11,v0,v1,v2,v3,v5] (.node [v1235,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v131,v424,v0,v2,v3,v4,v5] (.node [v1236,v0,v1,v2,v3,v4,v5] (.node [v1237,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v131,v11,v0,v1,v2,v3,v5] (.node [v131,v6,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlrr : everyKey (rowOK 5 tree_5) tree_6lrrlrr = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := .node [v150,v0,v1,v3,v4,v5] tree_6lrrlrl tree_6lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by
  change (_ && everyKey _ tree_6lrrlrl && everyKey _ tree_6lrrlrr) = true
  rw [ok_tree_6lrrlrl, ok_tree_6lrrlrr]
  decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v55,v11,v0,v1,v2,v3,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrll : BinaryTree (List W) := (.node [v151,v0,v1,v3,v4,v5,v426] (.node [v151,v6,v0,v1,v2,v4,v5] (.node [v1238,v0,v1,v2,v3,v4,v5] (.node [v131,v0,v1,v2,v3,v4,v5] (.node [v131,v0,v211,v1,v3,v4,v5] .nil .nil) (.node [v131,v0,v2,v212,v3,v4,v5] .nil .nil)) (.node [v155,v0,v1,v2,v3,v4,v5] (.node [v155,v9,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v151,v0,v422,v1,v3,v4,v5] (.node [v151,v9,v0,v1,v2,v3,v4] (.node [v151,v11,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v151,v0,v1,v2,v3,v4,v5] (.node [v151,v0,v211,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v663,v0,v1,v2,v3,v4,v5] (.node [v1239,v0,v1,v2,v3,v4,v5] (.node [v151,v1,v3,v4,v5,v426] (.node [v151,v1,v2,v3,v4,v5,v426] .nil .nil) .nil) (.node [v1240,v0,v1,v2,v3,v4,v5] (.node [v664,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v665,v0,v1,v2,v3,v4,v5] (.node [v1241,v0,v1,v2,v3,v4,v5] (.node [v1242,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1243,v0,v1,v2,v3,v4,v5] (.node [v1244,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrll : everyKey (rowOK 5 tree_5) tree_6lrrrll = true := by decide +kernel
def tree_6lrrrlr : BinaryTree (List W) := (.node [v1245,v0,v1,v2,v3,v4,v5] (.node [v417,v0,v166,v1,v3,v4,v5] (.node [v417,v6,v0,v1,v2,v4,v5] (.node [v161,v6,v0,v1,v2,v4,v5] (.node [v1246,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v161,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v417,v9,v0,v1,v2,v3,v4] (.node [v417,v11,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v417,v0,v1,v2,v436,v4,v5] (.node [v417,v0,v1,v2,v3,v4,v5] (.node [v417,v0,v433,v1,v2,v4,v5] .nil .nil) .nil) (.node [v417,v0,v2,v3,v434,v4,v5] (.node [v417,v0,v1,v179,v3,v4,v5] .nil .nil) .nil))) (.node [v89,v11,v0,v1,v2,v3,v5] (.node [v159,v11,v0,v1,v2,v3,v5] (.node [v1247,v0,v1,v2,v3,v4,v5] (.node [v1248,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v89,v6,v0,v1,v2,v4,v5] (.node [v159,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v89,v0,v1,v2,v3,v296,v5] (.node [v89,v0,v266,v1,v2,v3,v5] (.node [v89,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v89,v0,v1,v2,v3,v271,v5] (.node [v89,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrlr : everyKey (rowOK 5 tree_5) tree_6lrrrlr = true := by decide +kernel
def tree_6lrrrl : BinaryTree (List W) := .node [v1249,v0,v1,v2,v3,v4,v5] tree_6lrrrll tree_6lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by
  change (_ && everyKey _ tree_6lrrrll && everyKey _ tree_6lrrrlr) = true
  rw [ok_tree_6lrrrll, ok_tree_6lrrrlr]
  decide +kernel
def tree_6lrrrrl : BinaryTree (List W) := (.node [v57,v0,v1,v2,v3,v4,v511] (.node [v57,v11,v0,v1,v2,v3,v5] (.node [v164,v9,v0,v1,v2,v3,v4] (.node [v1250,v0,v1,v2,v3,v4,v5] (.node [v89,v0,v2,v3,v4,v267,v5] .nil .nil) (.node [v1251,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v57,v6,v0,v1,v2,v4,v5] (.node [v164,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v57,v0,v1,v2,v3,v296,v4] (.node [v57,v0,v218,v1,v2,v3,v4] (.node [v57,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v57,v0,v1,v2,v3,v4,v223] (.node [v57,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v424,v0,v425,v2,v3,v4,v5] (.node [v424,v6,v0,v1,v2,v4,v5] (.node [v1252,v0,v1,v2,v3,v4,v5] (.node [v57,v0,v2,v3,v4,v5,v219] .nil .nil) .nil) (.node [v424,v9,v0,v1,v2,v3,v4] (.node [v424,v11,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v424,v0,v2,v3,v4,v5,v423] (.node [v424,v0,v1,v2,v3,v4,v5] (.node [v424,v0,v211,v2,v3,v4,v5] .nil .nil) .nil) (.node [v424,v425,v2,v3,v4,v5] (.node [v424,v425,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrrl = true := by decide +kernel
def tree_6lrrrrr : BinaryTree (List W) := (.node [v681,v0,v1,v2,v3,v4,v5] (.node [v1253,v0,v1,v2,v3,v4,v5] (.node [v163,v0,v2,v3,v4,v5,v426] (.node [v163,v0,v1,v2,v3,v4,v5] (.node [v647,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v163,v0,v2,v3,v4,v5] .nil .nil)) (.node [v1254,v0,v1,v2,v3,v4,v5] (.node [v1255,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1256,v0,v1,v2,v3,v4,v5] (.node [v676,v0,v1,v2,v3,v4,v5] (.node [v1257,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1258,v0,v1,v2,v3,v4,v5] (.node [v678,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v176,v0,v433,v1,v2,v3,v4] (.node [v172,v0,v433,v1,v2,v3,v5] (.node [v684,v0,v1,v2,v3,v4,v5] (.node [v1259,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v172,v0,v1,v2,v3,v5] (.node [v172,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v243,v0,v1,v2,v3,v4,v5] (.node [v176,v0,v1,v2,v3,v4,v5] (.node [v176,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v191,v11,v0,v1,v2,v3,v5] (.node [v191,v6,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrrr = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := .node [v424,v1,v2,v3,v4,v5,v426] tree_6lrrrrl tree_6lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by
  change (_ && everyKey _ tree_6lrrrrl && everyKey _ tree_6lrrrrr) = true
  rw [ok_tree_6lrrrrl, ok_tree_6lrrrrr]
  decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v89,v0,v1,v2,v3,v439,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v131,v9,v0,v1,v2,v3,v4] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v138,v9,v0,v1,v2,v3,v4] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v1260,v0,v1,v2,v3,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rlllll : BinaryTree (List W) := (.node [v6,v11,v1,v2,v4,v5] (.node [v6,v6,v0,v1,v2,v4,v5] (.node [v180,v0,v211,v1,v2,v4,v5] (.node [v189,v9,v0,v1,v2,v3,v4] (.node [v189,v6,v0,v1,v2,v4,v5] .nil .nil) (.node [v189,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v180,v0,v1,v2,v4,v5] (.node [v180,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v6,v11,v0,v1,v2,v5] (.node [v6,v11,v0,v1,v2,v4,v5] (.node [v6,v11,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v6,v11,v1,v2,v3,v5] (.node [v6,v11,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v6,v9,v1,v2,v3,v4,v5] (.node [v6,v9,v0,v1,v2,v4] (.node [v6,v9,v0,v1,v2,v3,v4] (.node [v6,v11,v1,v2,v5] .nil .nil) .nil) (.node [v6,v9,v1,v2,v3,v4] (.node [v6,v9,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v6,v0,v0,v1,v2,v4,v5] (.node [v6,v9,v1,v2,v4,v5] (.node [v6,v9,v1,v2,v4] .nil .nil) .nil) (.node [v6,v0,v413,v1,v2,v4,v5] (.node [v6,v0,v418,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllll : everyKey (rowOK 5 tree_5) tree_6rlllll = true := by decide +kernel
def tree_6rllllr : BinaryTree (List W) := (.node [v6,v0,v1,v435,v2,v4,v5] (.node [v6,v0,v42,v1,v4,v5] (.node [v6,v0,v162,v1,v2,v4,v5] (.node [v6,v0,v425,v1,v2,v4,v5] (.node [v6,v0,v422,v1,v2,v4,v5] .nil .nil) (.node [v6,v0,v211,v1,v2,v4,v5] .nil .nil)) (.node [v6,v0,v42,v1,v3,v4,v5] (.node [v6,v0,v42,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v6,v0,v433,v1,v2,v4,v5] (.node [v6,v0,v37,v1,v2,v4,v5] (.node [v6,v0,v69,v1,v2,v4,v5] .nil .nil) .nil) (.node [v6,v0,v218,v1,v2,v4,v5] (.node [v6,v0,v266,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v6,v0,v1,v2,v3,v4,v5] (.node [v6,v0,v1,v2,v212,v4,v5] (.node [v6,v0,v1,v222,v2,v4,v5] (.node [v6,v0,v1,v270,v2,v4,v5] .nil .nil) .nil) (.node [v6,v0,v1,v2,v75,v4,v5] (.node [v6,v0,v1,v2,v33,v4,v5] .nil .nil) .nil)) (.node [v6,v0,v1,v2,v434,v4,v5] (.node [v6,v0,v1,v2,v133,v4,v5] (.node [v6,v0,v1,v2,v427,v4,v5] .nil .nil) .nil) (.node [v6,v0,v1,v2,v436,v4,v5] (.node [v6,v0,v1,v2,v43,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllllr : everyKey (rowOK 5 tree_5) tree_6rllllr = true := by decide +kernel
def tree_6rllll : BinaryTree (List W) := .node [v6,v0,v412,v1,v2,v4,v5] tree_6rlllll tree_6rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by
  change (_ && everyKey _ tree_6rlllll && everyKey _ tree_6rllllr) = true
  rw [ok_tree_6rlllll, ok_tree_6rllllr]
  decide +kernel
def tree_6rlllrl : BinaryTree (List W) := (.node [v6,v0,v1,v2,v4,v5,v426] (.node [v6,v0,v1,v2,v4,v5,v193] (.node [v6,v0,v1,v2,v4,v271,v5] (.node [v6,v0,v1,v2,v4,v428,v5] (.node [v6,v0,v1,v2,v4,v192,v5] .nil .nil) (.node [v6,v0,v1,v2,v4,v267,v5] .nil .nil)) (.node [v6,v0,v1,v2,v4,v5] (.node [v6,v0,v1,v2,v4,v439,v5] .nil .nil) .nil)) (.node [v6,v0,v1,v2,v4,v5,v223] (.node [v6,v0,v1,v2,v4,v5,v219] (.node [v6,v0,v1,v2,v4,v5,v509] .nil .nil) .nil) (.node [v6,v0,v1,v2,v4,v5,v199] (.node [v6,v0,v1,v2,v4,v5,v511] .nil .nil) .nil))) (.node [v6,v412,v1,v2,v3,v4,v5] (.node [v6,v0,v1,v43,v4,v5] (.node [v6,v0,v1,v3,v43,v4,v5] (.node [v6,v0,v1,v2,v4,v5,v423] .nil .nil) .nil) (.node [v6,v413,v1,v2,v4,v5] (.node [v6,v413,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v6,v1,v2,v427,v4,v5] (.node [v6,v1,v2,v3,v427,v4,v5] (.node [v6,v412,v1,v2,v4,v5] .nil .nil) .nil) (.node [v324,v0,v1,v2,v3,v4,v5] (.node [v324,v0,v425,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllrl : everyKey (rowOK 5 tree_5) tree_6rlllrl = true := by decide +kernel
def tree_6rlllrr : BinaryTree (List W) := (.node [v582,v0,v1,v2,v3,v4,v5] (.node [v44,v0,v1,v2,v4,v5] (.node [v53,v0,v1,v2,v3,v4,v5] (.node [v331,v0,v1,v2,v3,v4,v5] (.node [v331,v0,v422,v1,v2,v4,v5] .nil .nil) (.node [v331,v0,v1,v2,v4,v5] .nil .nil)) (.node [v44,v0,v1,v2,v3,v4,v5] (.node [v44,v0,v412,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v77,v0,v1,v2,v3,v4,v5] (.node [v77,v0,v413,v1,v2,v4,v5] (.node [v91,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v583,v0,v1,v2,v3,v4,v5] (.node [v77,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v181,v0,v211,v1,v2,v3,v5] (.node [v198,v11,v0,v1,v2,v3,v5] (.node [v339,v0,v1,v2,v3,v4,v5] (.node [v584,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v198,v0,v1,v2,v3,v4,v5] (.node [v198,v9,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v11,v11,v0,v1,v2,v3,v5] (.node [v181,v0,v1,v2,v3,v5] (.node [v181,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v11,v9,v0,v1,v2,v3,v4] (.node [v11,v9,v0,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllrr : everyKey (rowOK 5 tree_5) tree_6rlllrr = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := .node [v324,v0,v1,v2,v4,v5] tree_6rlllrl tree_6rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by
  change (_ && everyKey _ tree_6rlllrl && everyKey _ tree_6rlllrr) = true
  rw [ok_tree_6rlllrl, ok_tree_6rlllrr]
  decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v6,v0,v1,v2,v296,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrll : BinaryTree (List W) := (.node [v11,v0,v266,v1,v2,v3,v5] (.node [v11,v0,v425,v1,v2,v3,v5] (.node [v11,v0,v413,v1,v2,v3,v5] (.node [v11,v0,v418,v1,v2,v3,v5] (.node [v11,v0,v0,v1,v2,v3,v5] .nil .nil) (.node [v11,v0,v573,v1,v2,v3,v5] .nil .nil)) (.node [v11,v0,v422,v1,v2,v3,v5] (.node [v11,v0,v412,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v11,v0,v144,v1,v2,v3,v5] (.node [v11,v0,v160,v1,v2,v3,v5] (.node [v11,v0,v211,v1,v2,v3,v5] .nil .nil) .nil) (.node [v11,v0,v433,v1,v2,v3,v5] (.node [v11,v0,v35,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v11,v0,v1,v2,v33,v3,v5] (.node [v11,v0,v1,v270,v2,v3,v5] (.node [v11,v0,v1,v435,v2,v3,v5] (.node [v11,v0,v218,v1,v2,v3,v5] .nil .nil) .nil) (.node [v11,v0,v1,v2,v212,v3,v5] (.node [v11,v0,v1,v222,v2,v3,v5] .nil .nil) .nil)) (.node [v11,v0,v1,v2,v3,v427,v5] (.node [v11,v0,v1,v2,v3,v691,v5] (.node [v11,v0,v1,v2,v75,v3,v5] .nil .nil) .nil) (.node [v11,v0,v1,v2,v3,v436,v5] (.node [v11,v0,v1,v2,v3,v434,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrll : everyKey (rowOK 5 tree_5) tree_6rllrll = true := by decide +kernel
def tree_6rllrlr : BinaryTree (List W) := (.node [v11,v0,v1,v2,v3,v5,v511] (.node [v11,v0,v1,v2,v3,v439,v5] (.node [v11,v0,v1,v2,v3,v267,v5] (.node [v11,v0,v1,v2,v3,v428,v5] (.node [v11,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v11,v0,v1,v2,v3,v135,v5] .nil .nil)) (.node [v11,v0,v1,v2,v3,v271,v5] (.node [v11,v0,v1,v2,v3,v158,v5] .nil .nil) .nil)) (.node [v11,v0,v1,v2,v3,v5,v509] (.node [v11,v0,v1,v2,v3,v5,v200] (.node [v11,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v11,v0,v1,v2,v3,v5,v223] (.node [v11,v0,v1,v2,v3,v5,v219] .nil .nil) .nil))) (.node [v11,v1,v2,v3,v4,v428,v5] (.node [v11,v0,v1,v2,v3,v5,v423] (.node [v11,v0,v1,v2,v3,v5,v426] (.node [v11,v0,v1,v2,v3,v5,v199] .nil .nil) .nil) (.node [v11,v418,v1,v2,v3,v5] (.node [v11,v418,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v250,v0,v1,v2,v3,v4,v5] (.node [v250,v0,v425,v1,v2,v3,v5] (.node [v11,v1,v2,v3,v428,v5] .nil .nil) .nil) (.node [v245,v0,v422,v1,v2,v3,v5] (.node [v250,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrlr : everyKey (rowOK 5 tree_5) tree_6rllrlr = true := by decide +kernel
def tree_6rllrl : BinaryTree (List W) := .node [v11,v0,v1,v2,v3,v296,v5] tree_6rllrll tree_6rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by
  change (_ && everyKey _ tree_6rllrll && everyKey _ tree_6rllrlr) = true
  rw [ok_tree_6rllrll, ok_tree_6rllrlr]
  decide +kernel
def tree_6rllrrl : BinaryTree (List W) := (.node [v184,v0,v1,v2,v3,v4,v5] (.node [v506,v0,v1,v2,v3,v4,v5] (.node [v41,v0,v1,v2,v3,v4,v5] (.node [v61,v0,v1,v2,v3,v4,v5] (.node [v245,v0,v1,v2,v3,v5] .nil .nil) (.node [v41,v0,v412,v1,v2,v3,v5] .nil .nil)) (.node [v335,v0,v1,v2,v3,v4,v5] (.node [v41,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v507,v0,v1,v2,v3,v4,v5] (.node [v508,v0,v1,v2,v3,v4,v5] (.node [v505,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v184,v0,v1,v2,v3,v4] (.node [v184,v0,v211,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v32,v1,v2,v3,v4,v5] (.node [v183,v1,v2,v3,v4,v5] (.node [v183,v211,v1,v2,v3,v4,v5] (.node [v183,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v32,v1,v2,v3,v4,v439,v5] (.node [v32,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v9,v0,v418,v1,v2,v3,v4] (.node [v9,v0,v0,v1,v2,v3,v4] (.node [v9,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v0,v413,v1,v2,v3,v4] (.node [v9,v0,v575,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrrl : everyKey (rowOK 5 tree_5) tree_6rllrrl = true := by decide +kernel
def tree_6rllrrr : BinaryTree (List W) := (.node [v9,v0,v1,v2,v212,v3,v4] (.node [v9,v0,v433,v1,v2,v3,v4] (.node [v9,v0,v165,v1,v2,v3,v4] (.node [v9,v0,v422,v1,v2,v3,v4] (.node [v9,v0,v412,v1,v2,v3,v4] .nil .nil) (.node [v9,v0,v425,v1,v2,v3,v4] .nil .nil)) (.node [v9,v0,v211,v1,v2,v3,v4] (.node [v9,v0,v148,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v9,v0,v1,v435,v2,v3,v4] (.node [v9,v0,v218,v1,v2,v3,v4] (.node [v9,v0,v266,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v0,v1,v222,v2,v3,v4] (.node [v9,v0,v1,v270,v2,v3,v4] .nil .nil) .nil))) (.node [v9,v0,v1,v2,v3,v436,v4] (.node [v9,v0,v1,v2,v3,v693,v4] (.node [v9,v0,v1,v2,v75,v3,v4] (.node [v9,v0,v1,v2,v33,v3,v4] .nil .nil) .nil) (.node [v9,v0,v1,v2,v3,v434,v4] (.node [v9,v0,v1,v2,v3,v427,v4] .nil .nil) .nil)) (.node [v9,v0,v1,v2,v3,v4,v201] (.node [v9,v0,v1,v2,v3,v4] (.node [v9,v0,v1,v2,v3,v296,v4] .nil .nil) .nil) (.node [v9,v0,v1,v2,v3,v4,v267] (.node [v9,v0,v1,v2,v3,v4,v428] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrrr : everyKey (rowOK 5 tree_5) tree_6rllrrr = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := .node [v9,v0,v73,v1,v2,v3,v4] tree_6rllrrl tree_6rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by
  change (_ && everyKey _ tree_6rllrrl && everyKey _ tree_6rllrrr) = true
  rw [ok_tree_6rllrrl, ok_tree_6rllrrr]
  decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v245,v0,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v11,v9,v0,v1,v2,v3,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrlll : BinaryTree (List W) := (.node [v9,v418,v1,v2,v3,v4,v5] (.node [v9,v0,v1,v2,v3,v4,v223] (.node [v9,v0,v1,v2,v3,v4,v137] (.node [v9,v0,v1,v2,v3,v4,v5] (.node [v9,v0,v1,v2,v3,v4,v439] .nil .nil) (.node [v9,v0,v1,v2,v3,v4,v509] .nil .nil)) (.node [v9,v0,v1,v2,v3,v4,v156] (.node [v9,v0,v1,v2,v3,v4,v219] .nil .nil) .nil)) (.node [v9,v0,v1,v2,v3,v4,v426] (.node [v9,v0,v1,v2,v3,v4,v199] (.node [v9,v0,v1,v2,v3,v4,v511] .nil .nil) .nil) (.node [v9,v418,v1,v2,v3,v4] (.node [v9,v0,v1,v2,v3,v4,v423] .nil .nil) .nil))) (.node [v207,v0,v422,v1,v2,v3,v4] (.node [v208,v0,v425,v1,v2,v3,v4] (.node [v9,v1,v2,v3,v4,v509] (.node [v9,v1,v2,v3,v4,v5,v509] .nil .nil) .nil) (.node [v208,v0,v1,v2,v3,v4,v5] (.node [v208,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v96,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v429,v0,v1,v2,v3,v4,v5] (.node [v323,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlll : everyKey (rowOK 5 tree_5) tree_6rlrlll = true := by decide +kernel
def tree_6rlrllr : BinaryTree (List W) := (.node [v0,v696,v1,v2,v3,v4,v5] (.node [v0,v0,v1,v2,v3,v4,v5] (.node [v74,v1,v2,v3,v4,v5] (.node [v430,v0,v1,v2,v3,v4,v5] (.node [v431,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v74,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v85,v0,v1,v2,v3,v4,v5] (.node [v74,v1,v2,v3,v4,v5,v511] .nil .nil) .nil)) (.node [v0,v727,v1,v2,v3,v4,v5] (.node [v0,v697,v1,v2,v3,v4,v5] (.node [v0,v673,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v649,v1,v2,v3,v4,v5] (.node [v0,v750,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v449,v1,v2,v3,v4,v5] (.node [v0,v448,v1,v2,v3,v4,v5] (.node [v0,v751,v1,v2,v3,v4,v5] (.node [v0,v726,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v446,v1,v2,v3,v4,v5] (.node [v0,v447,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v78,v1,v2,v3,v4] (.node [v0,v78,v413,v1,v2,v3,v4] (.node [v0,v516,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v519,v1,v2,v3,v4,v5] (.node [v0,v78,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrllr : everyKey (rowOK 5 tree_5) tree_6rlrllr = true := by decide +kernel
def tree_6rlrll : BinaryTree (List W) := .node [v432,v0,v1,v2,v3,v4,v5] tree_6rlrlll tree_6rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by
  change (_ && everyKey _ tree_6rlrlll && everyKey _ tree_6rlrllr) = true
  rw [ok_tree_6rlrlll, ok_tree_6rlrllr]
  decide +kernel
def tree_6rlrlrl : BinaryTree (List W) := (.node [v0,v1261,v1,v2,v3,v4,v5] (.node [v0,v204,v1,v2,v3,v4] (.node [v0,v264,v1,v2,v3,v5] (.node [v0,v264,v418,v1,v2,v3,v5] (.node [v0,v520,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v264,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v204,v418,v1,v2,v3,v4] (.node [v0,v592,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v591,v1,v2,v3,v4,v5] (.node [v0,v593,v1,v2,v3,v4,v5] (.node [v0,v204,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1262,v1,v2,v3,v4,v5] (.node [v0,v594,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1263,v1,v2,v3,v4,v5] (.node [v0,v418,v1,v2,v3,v4,v5] (.node [v0,v1264,v1,v2,v3,v4,v5] (.node [v0,v1265,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v418,v1,v2,v3,v278,v5] (.node [v0,v418,v1,v2,v3,v4,v230] .nil .nil) .nil)) (.node [v0,v698,v1,v2,v3,v4,v5] (.node [v0,v573,v1,v2,v3,v4,v5] (.node [v0,v575,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1266,v1,v2,v3,v4,v5] (.node [v0,v1267,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlrl : everyKey (rowOK 5 tree_5) tree_6rlrlrl = true := by decide +kernel
def tree_6rlrlrr : BinaryTree (List W) := (.node [v0,v1268,v1,v2,v3,v4,v5] (.node [v0,v1269,v1,v2,v3,v4,v5] (.node [v0,v73,v1,v2,v3,v4,v5] (.node [v0,v413,v1,v2,v387,v4,v5] (.node [v0,v413,v1,v2,v3,v4,v235] .nil .nil) (.node [v0,v1270,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1271,v1,v2,v3,v4,v5] (.node [v0,v129,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v412,v1,v2,v386,v4,v5] (.node [v0,v412,v1,v2,v3,v281,v5] (.node [v0,v412,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v453,v1,v2,v3,v4,v5] (.node [v0,v110,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v425,v1,v2,v3,v4,v5] (.node [v0,v422,v1,v2,v3,v277,v5] (.node [v0,v422,v1,v2,v3,v4,v234] (.node [v0,v422,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v422,v1,v3,v436,v4,v5] (.node [v0,v422,v1,v2,v388,v4,v5] .nil .nil) .nil)) (.node [v0,v425,v1,v2,v389,v4,v5] (.node [v0,v425,v1,v2,v3,v283,v5] (.node [v0,v425,v1,v2,v3,v4,v233] .nil .nil) .nil) (.node [v0,v595,v1,v2,v3,v4,v5] (.node [v0,v700,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlrr : everyKey (rowOK 5 tree_5) tree_6rlrlrr = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := .node [v0,v413,v1,v2,v3,v4,v5] tree_6rlrlrl tree_6rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by
  change (_ && everyKey _ tree_6rlrlrl && everyKey _ tree_6rlrlrr) = true
  rw [ok_tree_6rlrlrl, ok_tree_6rlrlrr]
  decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v518,v1,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrll : BinaryTree (List W) := (.node [v0,v211,v1,v2,v185,v4,v5] (.node [v0,v1272,v1,v2,v3,v4,v5] (.node [v0,v451,v1,v2,v3,v4,v5] (.node [v0,v523,v1,v2,v3,v4,v5] (.node [v0,v524,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v452,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v148,v1,v2,v3,v4,v5] (.node [v0,v165,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v211,v1,v2,v3,v4,v5] (.node [v0,v211,v1,v222,v3,v4,v5] (.node [v0,v211,v1,v270,v3,v4,v5] .nil .nil) .nil) (.node [v0,v211,v1,v2,v3,v186,v5] (.node [v0,v211,v1,v2,v3,v4,v182] .nil .nil) .nil))) (.node [v0,v674,v1,v2,v3,v4,v5] (.node [v0,v211,v2,v212,v3,v4,v5] (.node [v0,v211,v1,v3,v436,v4,v5] (.node [v0,v211,v1,v212,v3,v4,v5] .nil .nil) .nil) (.node [v0,v650,v1,v2,v3,v4,v5] (.node [v0,v211,v212,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v160,v1,v2,v3,v4,v5] (.node [v0,v645,v1,v2,v3,v4,v5] (.node [v0,v671,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v144,v1,v2,v3,v4,v5] (.node [v0,v669,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrll : everyKey (rowOK 5 tree_5) tree_6rlrrll = true := by decide +kernel
def tree_6rlrrlr : BinaryTree (List W) := (.node [v0,v433,v1,v2,v3,v4,v178] (.node [v0,v166,v1,v3,v4,v5] (.node [v0,v42,v1,v2,v3,v4,v5] (.node [v0,v162,v1,v2,v3,v4,v5] (.node [v0,v35,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v667,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v166,v1,v2,v3,v4,v5] (.node [v0,v42,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1273,v1,v2,v3,v4,v5] (.node [v0,v37,v1,v2,v3,v4,v5] (.node [v0,v69,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v433,v1,v2,v3,v4,v5] (.node [v0,v1274,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v670,v1,v2,v3,v4,v5] (.node [v0,v433,v2,v3,v434,v4,v5] (.node [v0,v433,v1,v2,v434,v4,v5] (.node [v0,v433,v1,v2,v3,v177,v5] .nil .nil) .nil) (.node [v0,v1275,v1,v2,v3,v4,v5] (.node [v0,v433,v2,v434,v4,v5] .nil .nil) .nil)) (.node [v0,v613,v1,v2,v3,v4,v5] (.node [v0,v668,v1,v2,v3,v4,v5] (.node [v0,v618,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1276,v1,v2,v3,v4,v5] (.node [v0,v1277,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrlr : everyKey (rowOK 5 tree_5) tree_6rlrrlr = true := by decide +kernel
def tree_6rlrrl : BinaryTree (List W) := .node [v0,v644,v1,v2,v3,v4,v5] tree_6rlrrll tree_6rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by
  change (_ && everyKey _ tree_6rlrrll && everyKey _ tree_6rlrrlr) = true
  rw [ok_tree_6rlrrll, ok_tree_6rlrrlr]
  decide +kernel
def tree_6rlrrrl : BinaryTree (List W) := (.node [v0,v500,v1,v2,v3,v4,v5] (.node [v0,v1278,v1,v2,v3,v4,v5] (.node [v0,v266,v1,v2,v3,v267,v5] (.node [v0,v1279,v1,v2,v3,v4,v5] (.node [v0,v815,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v266,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v266,v2,v3,v267,v5] (.node [v0,v266,v2,v3,v4,v267,v5] .nil .nil) .nil)) (.node [v0,v1280,v1,v2,v3,v4,v5] (.node [v0,v1281,v1,v2,v3,v4,v5] (.node [v0,v818,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1282,v1,v2,v3,v4,v5] (.node [v0,v1283,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v218,v2,v3,v4,v5,v219] (.node [v0,v1284,v1,v2,v3,v4,v5] (.node [v0,v819,v1,v2,v3,v4,v5] (.node [v0,v821,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v218,v1,v2,v3,v4,v219] (.node [v0,v218,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v822,v1,v2,v3,v4,v5] (.node [v0,v1285,v1,v2,v3,v4,v5] (.node [v0,v218,v2,v3,v4,v219] .nil .nil) .nil) (.node [v0,v1286,v1,v2,v3,v4,v5] (.node [v0,v1287,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrrl : everyKey (rowOK 5 tree_5) tree_6rlrrrl = true := by decide +kernel
def tree_6rlrrrr : BinaryTree (List W) := (.node [v0,v1,v1288,v2,v3,v4,v5] (.node [v0,v152,v2,v3,v4,v5,v426] (.node [v0,v1289,v1,v2,v3,v4,v5] (.node [v0,v823,v1,v2,v3,v4,v5] (.node [v0,v406,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v825,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v152,v2,v3,v4,v5] (.node [v0,v152,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1290,v2,v3,v4,v5] (.node [v0,v1,v1291,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1292,v2,v3,v4,v5] (.node [v0,v1,v1293,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v1294,v2,v3,v4,v5] (.node [v0,v1,v404,v2,v3,v4,v5] (.node [v0,v1,v1295,v2,v3,v4,v5] (.node [v0,v1,v1296,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1297,v2,v3,v4,v5] (.node [v0,v1,v1298,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1299,v2,v3,v4,v5] (.node [v0,v1,v1300,v2,v3,v4,v5] (.node [v0,v1,v494,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v794,v2,v3,v4,v5] (.node [v0,v1,v1301,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrrr : everyKey (rowOK 5 tree_5) tree_6rlrrrr = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := .node [v0,v1302,v1,v2,v3,v4,v5] tree_6rlrrrl tree_6rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by
  change (_ && everyKey _ tree_6rlrrrl && everyKey _ tree_6rlrrrr) = true
  rw [ok_tree_6rlrrrl, ok_tree_6rlrrrr]
  decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v570,v1,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v596,v1,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v9,v0,v1,v2,v3,v4,v271] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrllll : BinaryTree (List W) := (.node [v0,v1,v1303,v2,v3,v4,v5] (.node [v0,v1,v634,v2,v3,v4,v5] (.node [v0,v1,v1304,v2,v3,v4,v5] (.node [v0,v1,v1305,v2,v3,v4,v5] (.node [v0,v1,v1306,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1307,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1308,v2,v3,v4,v5] (.node [v0,v1,v1309,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v633,v2,v3,v4,v5] (.node [v0,v1,v1310,v2,v3,v4,v5] (.node [v0,v1,v1311,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v637,v2,v3,v4,v5] (.node [v0,v1,v1312,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v1313,v2,v3,v4,v5] (.node [v0,v1,v435,v2,v436,v4,v5] (.node [v0,v1,v435,v2,v3,v4,v5] (.node [v0,v1,v1314,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v435,v436,v4,v5] (.node [v0,v1,v435,v3,v436,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1315,v2,v3,v4,v5] (.node [v0,v1,v1316,v2,v3,v4,v5] (.node [v0,v1,v1317,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1318,v2,v3,v4,v5] (.node [v0,v1,v1319,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllll : everyKey (rowOK 5 tree_5) tree_6rrllll = true := by decide +kernel
def tree_6rrlllr : BinaryTree (List W) := (.node [v0,v1,v1320,v2,v3,v4,v5] (.node [v0,v1,v270,v3,v271,v5] (.node [v0,v1,v270,v2,v3,v4,v5] (.node [v0,v1,v835,v2,v3,v4,v5] (.node [v0,v1,v580,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1321,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v270,v3,v4,v271,v5] (.node [v0,v1,v270,v2,v3,v271,v5] .nil .nil) .nil)) (.node [v0,v1,v1322,v2,v3,v4,v5] (.node [v0,v1,v1323,v2,v3,v4,v5] (.node [v0,v1,v1324,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1325,v2,v3,v4,v5] (.node [v0,v1,v1326,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v1327,v2,v3,v4,v5] (.node [v0,v1,v171,v3,v4,v267,v5] (.node [v0,v1,v171,v2,v3,v4,v5] (.node [v0,v1,v496,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1328,v2,v3,v4,v5] (.node [v0,v1,v171,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v222,v3,v4,v5,v223] (.node [v0,v1,v222,v2,v3,v4,v223] (.node [v0,v1,v222,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1329,v2,v3,v4,v5] (.node [v0,v1,v222,v3,v4,v223] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlllr : everyKey (rowOK 5 tree_5) tree_6rrlllr = true := by decide +kernel
def tree_6rrlll : BinaryTree (List W) := .node [v0,v1,v1330,v2,v3,v4,v5] tree_6rrllll tree_6rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by
  change (_ && everyKey _ tree_6rrllll && everyKey _ tree_6rrlllr) = true
  rw [ok_tree_6rrllll, ok_tree_6rrlllr]
  decide +kernel
def tree_6rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v168,v3,v4,v5,v219] (.node [v0,v1,v402,v2,v3,v4,v5] (.node [v0,v1,v1331,v2,v3,v4,v5] (.node [v0,v1,v1332,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v1333,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v168,v3,v4,v5] (.node [v0,v1,v168,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v139,v2,v3,v4,v5] (.node [v0,v1,v1334,v2,v3,v4,v5] (.node [v0,v1,v1335,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v139,v3,v4,v5,v423] (.node [v0,v1,v139,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v1336,v3,v4,v5] (.node [v0,v1,v2,v1337,v3,v4,v5] (.node [v0,v1,v2,v1338,v3,v4,v5] (.node [v0,v1,v2,v1339,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1340,v3,v4,v5] (.node [v0,v1,v2,v1341,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1342,v3,v4,v5] (.node [v0,v1,v2,v400,v3,v4,v5] (.node [v0,v1,v2,v1343,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1344,v3,v4,v5] (.node [v0,v1,v2,v1345,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllrl : everyKey (rowOK 5 tree_5) tree_6rrllrl = true := by decide +kernel
def tree_6rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v1346,v3,v4,v5] (.node [v0,v1,v2,v1347,v3,v4,v5] (.node [v0,v1,v2,v1348,v3,v4,v5] (.node [v0,v1,v2,v1349,v3,v4,v5] (.node [v0,v1,v2,v544,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v1350,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1351,v3,v4,v5] (.node [v0,v1,v2,v568,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1352,v3,v4,v5] (.node [v0,v1,v2,v1090,v3,v4,v5] (.node [v0,v1,v2,v1353,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1354,v3,v4,v5] (.node [v0,v1,v2,v1355,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v1356,v3,v4,v5] (.node [v0,v1,v2,v179,v3,v4,v5] (.node [v0,v1,v2,v1357,v3,v4,v5] (.node [v0,v1,v2,v1358,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1359,v3,v4,v5] (.node [v0,v1,v2,v662,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v796,v3,v4,v5] (.node [v0,v1,v2,v1360,v3,v4,v5] (.node [v0,v1,v2,v1361,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1362,v3,v4,v5] (.node [v0,v1,v2,v1363,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllrr : everyKey (rowOK 5 tree_5) tree_6rrllrr = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := .node [v0,v1,v2,v1364,v3,v4,v5] tree_6rrllrl tree_6rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by
  change (_ && everyKey _ tree_6rrllrl && everyKey _ tree_6rrllrr) = true
  rw [ok_tree_6rrllrl, ok_tree_6rrllrr]
  decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v1365,v2,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v549,v3,v4,v5] (.node [v0,v1,v2,v33,v3,v4,v5] (.node [v0,v1,v2,v212,v3,v4,v5] (.node [v0,v1,v2,v799,v3,v4,v5] (.node [v0,v1,v2,v1366,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v798,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v33,v3,v296,v5] (.node [v0,v1,v2,v1367,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v33,v4,v439,v5] (.node [v0,v1,v2,v33,v3,v439,v5] (.node [v0,v1,v2,v33,v3,v4,v127] .nil .nil) .nil) (.node [v0,v1,v2,v617,v3,v4,v5] (.node [v0,v1,v2,v33,v439,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v347,v3,v4,v5] (.node [v0,v1,v2,v46,v3,v4,v5] (.node [v0,v1,v2,v1368,v3,v4,v5] (.node [v0,v1,v2,v1369,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v46,v4,v5] (.node [v0,v1,v2,v46,v4,v428,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v75,v3,v296,v4] (.node [v0,v1,v2,v1370,v3,v4,v5] (.node [v0,v1,v2,v348,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v75,v3,v4,v511] (.node [v0,v1,v2,v75,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrll : everyKey (rowOK 5 tree_5) tree_6rrlrll = true := by decide +kernel
def tree_6rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v153,v3,v4,v5] (.node [v0,v1,v2,v81,v4,v5] (.node [v0,v1,v2,v1371,v3,v4,v5] (.node [v0,v1,v2,v75,v4,v511] (.node [v0,v1,v2,v75,v4,v5,v511] .nil .nil) (.node [v0,v1,v2,v611,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v81,v3,v4,v5] (.node [v0,v1,v2,v1372,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v353,v3,v4,v5] (.node [v0,v1,v2,v355,v3,v4,v5] (.node [v0,v1,v2,v81,v4,v5,v509] .nil .nil) .nil) (.node [v0,v1,v2,v27,v3,v4,v5] (.node [v0,v1,v2,v1373,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v244,v3,v4,v5] (.node [v0,v1,v2,v153,v4,v5,v426] (.node [v0,v1,v2,v153,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v244,v4,v5,v423] (.node [v0,v1,v2,v244,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1374,v4,v5] (.node [v0,v1,v2,v3,v465,v4,v5] (.node [v0,v1,v2,v3,v409,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v502,v4,v5] (.node [v0,v1,v2,v3,v1375,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrlr : everyKey (rowOK 5 tree_5) tree_6rrlrlr = true := by decide +kernel
def tree_6rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v75,v3,v123,v5] tree_6rrlrll tree_6rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by
  change (_ && everyKey _ tree_6rrlrll && everyKey _ tree_6rrlrlr) = true
  rw [ok_tree_6rrlrll, ok_tree_6rrlrlr]
  decide +kernel
def tree_6rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1376,v4,v5] (.node [v0,v1,v2,v3,v1377,v4,v5] (.node [v0,v1,v2,v3,v1378,v4,v5] (.node [v0,v1,v2,v3,v1379,v4,v5] (.node [v0,v1,v2,v3,v545,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1380,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1381,v4,v5] (.node [v0,v1,v2,v3,v1382,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1383,v4,v5] (.node [v0,v1,v2,v3,v1384,v4,v5] (.node [v0,v1,v2,v3,v1385,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1386,v4,v5] (.node [v0,v1,v2,v3,v1387,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v45,v4,v5] (.node [v0,v1,v2,v3,v1388,v4,v5] (.node [v0,v1,v2,v3,v1389,v4,v5] (.node [v0,v1,v2,v3,v1390,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v45,v427,v5] (.node [v0,v1,v2,v3,v1391,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v691,v4,v5] (.node [v0,v1,v2,v3,v701,v4,v5] (.node [v0,v1,v2,v3,v45,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v79,v4] (.node [v0,v1,v2,v3,v79,v427,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrrl : everyKey (rowOK 5 tree_5) tree_6rrlrrl = true := by decide +kernel
def tree_6rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1392,v4,v5] (.node [v0,v1,v2,v3,v387,v4,v5] (.node [v0,v1,v2,v3,v702,v4,v5] (.node [v0,v1,v2,v3,v693,v4,v5] (.node [v0,v1,v2,v3,v699,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v703,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v349,v4,v5] (.node [v0,v1,v2,v3,v427,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v388,v4,v5] (.node [v0,v1,v2,v3,v386,v4,v5] (.node [v0,v1,v2,v3,v357,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v185,v4,v5] (.node [v0,v1,v2,v3,v389,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v133,v4,v5] (.node [v0,v1,v2,v3,v1393,v4,v5] (.node [v0,v1,v2,v3,v1394,v4,v5] (.node [v0,v1,v2,v3,v1395,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1396,v4,v5] (.node [v0,v1,v2,v3,v1397,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1398,v4,v5] (.node [v0,v1,v2,v3,v1399,v4,v5] (.node [v0,v1,v2,v3,v434,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1400,v4,v5] (.node [v0,v1,v2,v3,v1401,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrrr : everyKey (rowOK 5 tree_5) tree_6rrlrrr = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v79,v4,v5] tree_6rrlrrl tree_6rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by
  change (_ && everyKey _ tree_6rrlrrl && everyKey _ tree_6rrlrrr) = true
  rw [ok_tree_6rrlrrl, ok_tree_6rrlrrr]
  decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v472,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v1123,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v169,v5] (.node [v0,v1,v2,v3,v296,v267,v5] (.node [v0,v1,v2,v3,v296,v4,v5] (.node [v0,v1,v2,v3,v43,v4,v5] (.node [v0,v1,v2,v3,v1402,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v436,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v296,v4,v199] (.node [v0,v1,v2,v3,v296,v4,v219] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1403,v4,v5] (.node [v0,v1,v2,v3,v296,v199] (.node [v0,v1,v2,v3,v296,v5,v199] .nil .nil) .nil) (.node [v0,v1,v2,v3,v169,v4,v5] (.node [v0,v1,v2,v3,v1404,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1405,v4,v5] (.node [v0,v1,v2,v3,v274,v5,v509] (.node [v0,v1,v2,v3,v274,v5] (.node [v0,v1,v2,v3,v274,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1406,v4,v5] (.node [v0,v1,v2,v3,v395,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v122,v5,v511] (.node [v0,v1,v2,v3,v122,v5] (.node [v0,v1,v2,v3,v122,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v276,v5] (.node [v0,v1,v2,v3,v276,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlll : everyKey (rowOK 5 tree_5) tree_6rrrlll = true := by decide +kernel
def tree_6rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1407,v5] (.node [v0,v1,v2,v3,v4,v471,v5] (.node [v0,v1,v2,v3,v4,v4,v5] (.node [v0,v1,v2,v3,v275,v5] (.node [v0,v1,v2,v3,v275,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v275,v5,v423] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1408,v5] (.node [v0,v1,v2,v3,v4,v410,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1409,v5] (.node [v0,v1,v2,v3,v4,v565,v5] (.node [v0,v1,v2,v3,v4,v170,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1410,v5] (.node [v0,v1,v2,v3,v4,v1411,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1412,v5] (.node [v0,v1,v2,v3,v4,v1413,v5] (.node [v0,v1,v2,v3,v4,v1414,v5] (.node [v0,v1,v2,v3,v4,v643,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1415,v5] (.node [v0,v1,v2,v3,v4,v1416,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v167] (.node [v0,v1,v2,v3,v4,v1417,v5] (.node [v0,v1,v2,v3,v4,v1418,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1419,v5] (.node [v0,v1,v2,v3,v4,v167,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrllr : everyKey (rowOK 5 tree_5) tree_6rrrllr = true := by decide +kernel
def tree_6rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v276,v5,v426] tree_6rrrlll tree_6rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by
  change (_ && everyKey _ tree_6rrrlll && everyKey _ tree_6rrrllr) = true
  rw [ok_tree_6rrrlll, ok_tree_6rrrllr]
  decide +kernel
def tree_6rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v281,v5] (.node [v0,v1,v2,v3,v4,v201,v5] (.node [v0,v1,v2,v3,v4,v228,v428] (.node [v0,v1,v2,v3,v4,v192,v5] (.node [v0,v1,v2,v3,v4,v890,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v228] .nil .nil)) (.node [v0,v1,v2,v3,v4,v729,v5] (.node [v0,v1,v2,v3,v4,v228,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v428,v5] (.node [v0,v1,v2,v3,v4,v728,v5] (.node [v0,v1,v2,v3,v4,v730,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v393,v5] (.node [v0,v1,v2,v3,v4,v278,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1420,v5] (.node [v0,v1,v2,v3,v4,v186,v5] (.node [v0,v1,v2,v3,v4,v283,v5] (.node [v0,v1,v2,v3,v4,v277,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1421,v5] (.node [v0,v1,v2,v3,v4,v177,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v267,v5] (.node [v0,v1,v2,v3,v4,v135,v5] (.node [v0,v1,v2,v3,v4,v1422,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1423,v5] (.node [v0,v1,v2,v3,v4,v1424,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlrl : everyKey (rowOK 5 tree_5) tree_6rrrlrl = true := by decide +kernel
def tree_6rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v229,v5] (.node [v0,v1,v2,v3,v4,v128,v5] (.node [v0,v1,v2,v3,v4,v1425,v5] (.node [v0,v1,v2,v3,v4,v158,v5] (.node [v0,v1,v2,v3,v4,v1426,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v271,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v128,v439] (.node [v0,v1,v2,v3,v4,v128] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v439,v5] (.node [v0,v1,v2,v3,v4,v123,v5] (.node [v0,v1,v2,v3,v4,v371,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v229] (.node [v0,v1,v2,v3,v4,v1427,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v5] (.node [v0,v1,v2,v3,v4,v216,v5] (.node [v0,v1,v2,v3,v4,v216] (.node [v0,v1,v2,v3,v4,v229,v426] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v216,v423] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v546] (.node [v0,v1,v2,v3,v4,v5,v1428] (.node [v0,v1,v2,v3,v4,v5,v503] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v574] (.node [v0,v1,v2,v3,v4,v5,v174] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlrr : everyKey (rowOK 5 tree_5) tree_6rrrlrr = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1429,v5] tree_6rrrlrl tree_6rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by
  change (_ && everyKey _ tree_6rrrlrl && everyKey _ tree_6rrrlrr) = true
  rw [ok_tree_6rrrlrl, ok_tree_6rrrlrr]
  decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1430,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v193] (.node [v0,v1,v2,v3,v4,v5,v1431] (.node [v0,v1,v2,v3,v4,v5,v1432] (.node [v0,v1,v2,v3,v4,v5,v1433] (.node [v0,v1,v2,v3,v4,v5,v1434] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v646] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1435] (.node [v0,v1,v2,v3,v4,v5,v1436] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1437] (.node [v0,v1,v2,v3,v4,v5,v1438] (.node [v0,v1,v2,v3,v4,v5,v1439] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1440] (.node [v0,v1,v2,v3,v4,v5,v889] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v235] (.node [v0,v1,v2,v3,v4,v5,v753] (.node [v0,v1,v2,v3,v4,v5,v752] (.node [v0,v1,v2,v3,v4,v5,v200] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v230] (.node [v0,v1,v2,v3,v4,v5,v509] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v182] (.node [v0,v1,v2,v3,v4,v5,v233] (.node [v0,v1,v2,v3,v4,v5,v234] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1441] (.node [v0,v1,v2,v3,v4,v5,v178] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrll : everyKey (rowOK 5 tree_5) tree_6rrrrll = true := by decide +kernel
def tree_6rrrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1442] (.node [v0,v1,v2,v3,v4,v5,v127] (.node [v0,v1,v2,v3,v4,v5,v156] (.node [v0,v1,v2,v3,v4,v5,v1443] (.node [v0,v1,v2,v3,v4,v5,v219] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1444] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1445] (.node [v0,v1,v2,v3,v4,v5,v223] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v199] (.node [v0,v1,v2,v3,v4,v5,v1446] (.node [v0,v1,v2,v3,v4,v5,v511] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1447] (.node [v0,v1,v2,v3,v4,v5,v1448] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v1449] (.node [v0,v1,v2,v3,v4,v5,v423] (.node [v0,v1,v2,v3,v4,v5,v426] (.node [v0,v1,v2,v3,v4,v5,v187] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1450] (.node [v0,v1,v2,v3,v4,v5,v1451] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1452] (.node [v0,v1,v2,v3,v4,v5,v1453] (.node [v0,v1,v2,v3,v4,v5,v1454] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1455] (.node [v0,v1,v2,v3,v4,v5,v1456] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrlr : everyKey (rowOK 5 tree_5) tree_6rrrrlr = true := by decide +kernel
def tree_6rrrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v137] tree_6rrrrll tree_6rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by
  change (_ && everyKey _ tree_6rrrrll && everyKey _ tree_6rrrrlr) = true
  rw [ok_tree_6rrrrll, ok_tree_6rrrrlr]
  decide +kernel
def tree_6rrrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v219,v511] (.node [v0,v1,v2,v3,v4,v235] (.node [v0,v1,v2,v3,v4,v5,v1457] (.node [v0,v1,v2,v3,v4,v5,v891] (.node [v0,v1,v2,v3,v4,v5,v1458] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1459] .nil .nil)) (.node [v0,v1,v2,v3,v4,v230] (.node [v0,v1,v2,v3,v4,v174] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v182] (.node [v0,v1,v2,v3,v4,v233] (.node [v0,v1,v2,v3,v4,v234] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v219,v223] (.node [v0,v1,v2,v3,v4,v178] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v277,v5] (.node [v0,v1,v2,v3,v170,v5] (.node [v0,v1,v2,v3,v4,v511,v199] (.node [v0,v1,v2,v3,v4,v127] .nil .nil) .nil) (.node [v0,v1,v2,v3,v281,v5] (.node [v0,v1,v2,v3,v278,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v177,v5] (.node [v0,v1,v2,v3,v186,v5] (.node [v0,v1,v2,v3,v283,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v267,v439,v5] (.node [v0,v1,v2,v3,v267,v271,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrrl = true := by decide +kernel
def tree_6rrrrrr : BinaryTree (List W) := (.node [v418,v1,v2,v3,v427,v4,v5] (.node [v0,v1,v2,v434,v436,v4,v5] (.node [v0,v1,v2,v388,v4,v5] (.node [v0,v1,v2,v387,v4,v5] (.node [v0,v1,v2,v3,v439,v5,v199] .nil .nil) (.node [v0,v1,v2,v386,v4,v5] .nil .nil)) (.node [v0,v1,v2,v185,v4,v5] (.node [v0,v1,v2,v389,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v3,v436,v4,v5,v426] (.node [v0,v1,v3,v43,v4,v5] (.node [v0,v1,v179,v3,v4,v5] .nil .nil) .nil) (.node [v418,v412,v1,v2,v3,v4,v5] (.node [v418,v413,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v110,v1,v2,v3,v4,v5,v511] (.node [v129,v1,v2,v3,v4,v5] (.node [v129,v1,v2,v3,v4,v439,v5] (.node [v413,v1,v2,v3,v4,v428,v5] .nil .nil) .nil) (.node [v110,v1,v2,v3,v4,v5] (.node [v412,v1,v2,v3,v4,v5,v509] .nil .nil) .nil)) (.node [v211,v1,v2,v3,v4,v5,v187] (.node [v425,v1,v2,v3,v4,v5,v423] (.node [v422,v1,v2,v3,v4,v5,v426] .nil .nil) .nil) (.node [v1,v2,v3,v4,v5,v426,v423] (.node [v1,v2,v3,v4,v5,v187] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrrr = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v123,v5] tree_6rrrrrl tree_6rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by
  change (_ && everyKey _ tree_6rrrrrl && everyKey _ tree_6rrrrrr) = true
  rw [ok_tree_6rrrrrl, ok_tree_6rrrrrr]
  decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1460] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1461] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1462,v4,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v572,v2,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v191,v0,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v414,v0,v1,v2,v3,v4,v5] (.node [v88,v0,v1,v2,v3,v4,v5] (.node [v52,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v1,v2,v3,v4,v5] (.node [v28,v0,v1,v2,v3,v4,v5] (.node [v28,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v54,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v63,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v63,v0,v1,v2,v3,v5] .nil .nil))) (.node [v102,v0,v1,v2,v3,v4,v5] (.node [v90,v0,v1,v2,v3,v4,v5] (.node [v86,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v94,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v416,v0,v1,v2,v3,v4,v5] (.node [v102,v0,v1,v2,v4,v5] .nil .nil) (.node [v419,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v151,v0,v1,v2,v3,v4,v5] (.node [v87,v0,v1,v2,v3,v4,v5] (.node [v138,v0,v1,v2,v3,v4,v5] (.node [v130,v0,v1,v2,v3,v4,v5] (.node [v407,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v420,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v421,v0,v1,v2,v3,v4,v5] (.node [v55,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v131,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v424,v0,v1,v2,v3,v4,v5] (.node [v89,v0,v1,v2,v3,v4,v5] (.node [v417,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v57,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v6,v0,v1,v2,v4,v5] (.node [v6,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v11,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v75,v3,v4,v5] (.node [v0,v433,v1,v2,v3,v4,v5] (.node [v0,v412,v1,v2,v3,v4,v5] (.node [v0,v418,v1,v2,v3,v4,v5] (.node [v9,v0,v1,v2,v3,v4,v5] (.node [v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v413,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v425,v1,v2,v3,v4,v5] (.node [v0,v422,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v211,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v270,v2,v3,v4,v5] (.node [v0,v218,v1,v2,v3,v4,v5] (.node [v0,v266,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v435,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v212,v3,v4,v5] (.node [v0,v1,v222,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v33,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v439,v5] (.node [v0,v1,v2,v3,v296,v4,v5] (.node [v0,v1,v2,v3,v434,v4,v5] (.node [v0,v1,v2,v3,v427,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v436,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v267,v5] (.node [v0,v1,v2,v3,v4,v428,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v271,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v511] (.node [v0,v1,v2,v3,v4,v5,v219] (.node [v0,v1,v2,v3,v4,v5,v509] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v223] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v426] (.node [v0,v1,v2,v3,v4,v5,v199] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v423] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v11,v0,v1,v2,v3,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 6]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3938502848) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123140

open PEqualNP.Outside.L_meta_123140 in
theorem PEqualNP.Outside.L_meta_123140 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132992 * 2 ^ 32 + 3938502848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3938502848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3941132992 * 2 ^ 32 + 3938502848) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

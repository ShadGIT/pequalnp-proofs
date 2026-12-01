import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123300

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

def v0 : W := 0x43c78ff9e3c7fc0e1429450a14a
def v1 : W := 0xbc39f39e7cf9cce0c38630e1c31
def v2 : W := 0xc03e7ce79f3e7300a9528a54a94
def v3 : W := 0xffc07f07e03f83dd00fc1f807e0
def v4 : W := 0xffff8007ffc003bb7e001fbf000
def v5 : W := 0xfffffff800000377ffffe000000
def v6 : W := 0xfffe7f07ff3f83dd28fc1f947e0
def v7 : W := 0xfffffce79f3e7333ff528a54a94
def v8 : W := 0xfffe7ce79f3e7311a9528a54a94
def v9 : W := 0xffffff07ffff83ff7efc1fbf7e0
def v10 : W := 0x3fff07ffff80ee7efc1fbf7e0
def v11 : W := 0xfffe7fe79f3e7355a9fe8a54a94
def v12 : W := 0xfffffc07fffe03bb7e501fbf280
def v13 : W := 0xffc07f00003e035500fc0000280
def v14 : W := 0x43c60c667cf9cf973c79d0e1c31
def v15 : W := 0x3fff001fff80667efc003f7e0
def v16 : W := 0x7fffffc000cc81ffffbf000
def v17 : W := 0x7f07e03f80cc00fc1f807e0
def v18 : W := 0x3f80001fc000227e00003f000
def v19 : W := 0x7f00003f804400fc00007e0
def v20 : W := 0x3f8007ffc000aa7e001fbf000
def v21 : W := 0x7ff8003e704481ffe040a94
def v22 : W := 0xffc07f07803e035500fc0a00280
def v23 : W := 0x3f80ffe03f80aaff03ff807e0
def v24 : W := 0x3f80f81f007022ff03e054814
def v25 : W := 0xffff80079f0003337e000a14000
def v26 : W := 0x3fc1fce060fe70bbd75295eba94
def v27 : W := 0x3fc1831f9f3e707756ad6a54a94
def v28 : W := 0x3fc07f00003f805500fc00007e0
def v29 : W := 0x3fff80001fc000337e00003f000
def v30 : W := 0x3ffe03e07f01f0dda9ae95d4d74
def v31 : W := 0xffc000000000031100000000000
def v32 : W := 0x7c078f79e3c7bfe06ad4bab56a5
def v33 : W := 0x43f98c999cc64f3dc37a2f61bd1
def v34 : W := 0x43c673998339cf5bbd862f5ec31
def v35 : W := 0xc03e00079f00030028000a14000
def v36 : W := 0xc0007c07803e030000500a00280
def v37 : W := 0xffc07f000000035500fc0000000
def v38 : W := 0xffff8007ffff83bb7e001fbf7e0
def v39 : W := 0xffc07c07803e031100500a00280
def v40 : W := 0xffc07f000039835500fc0000420
def v41 : W := 0xffc07f000038035500fc00006a0
def v42 : W := 0xffff80061c0003337e000000000
def v43 : W := 0xffc07f07803f835500fc0a007e0
def v44 : W := 0xffc07f060038035500fc0a00280
def v45 : W := 0xffc07f060038035500fc0000000
def v46 : W := 0xffc07f00003f835500fc00007e0
def v47 : W := 0xffff80001cc003337e000021000
def v48 : W := 0xffff80001c0003337e000035000
def v49 : W := 0xfffe00079f00031128000a14000
def v50 : W := 0xffff80001fc003337e00003f000
def v51 : W := 0xffff80001f0003337e000014000
def v52 : W := 0xffff80079fc003337e000a3f000
def v53 : W := 0xffff80061c0003337e000a14000
def v54 : W := 0xffff8000000003337e000000000
def v55 : W := 0xffc07f07ffff83dd00fc1fbf7e0
def v56 : W := 0xbc380ffe1c07ffb56a295ab514a
def v57 : W := 0xbc07f0fe03f87fd314d55a8a6aa
def v58 : W := 0x83f9f31e7cf98f0ebd7bcf5ebde
def v59 : W := 0xfffe7c679f3e30eed7af75ebd7b
def v60 : W := 0xbc387001e3c7ff79ebd6a50a14a
def v61 : W := 0x7fffffc88000015ebd7b
def v62 : W := 0x7e3fffc8800001f8a7ea
def v63 : W := 0x7e000008800001f80000
def v64 : W := 0x1e3c7fc080000050a14a
def v65 : W := 0xbc38700000000371ebd6a000000
def v66 : W := 0x60c00088000015ab000
def v67 : W := 0x6001808800001580560
def v68 : W := 0x79f3e700000000a54a94
def v69 : W := 0x3fc183180000007756ad6000000
def v70 : W := 0x67cf9cc80000010e1c31
def v71 : W := 0x43c60c60000003173c79c000000
def v72 : W := 0x7e03f808800001f807e0
def v73 : W := 0x3f80f800000022ff03e000000
def v74 : W := 0x7ffc0008800001fbf000
def v75 : W := 0x7ff80000004481ffe000000
def v76 : W := 0x7ff3ff08800001fd4ff4
def v77 : W := 0x7fcffcc8800001fe1ff1
def v78 : W := 0x7fff9cc8800001fffc31
def v79 : W := 0x7ffc7fc8800001fbf14a
def v80 : W := 0x7ffff808800001fbf7e0
def v81 : W := 0x7fffe708800001fffa94
def v82 : W := 0x73980039cc4081862040c31
def v83 : W := 0x43c600018300031b3c000f1e000
def v84 : W := 0xff80007fc040029400014a
def v85 : W := 0xbc3800061c0003b16a001ab5000
def v86 : W := 0x7ce0003e700081528040a94
def v87 : W := 0x3fc1800060c000bb560015ab000
def v88 : W := 0x7f98003fcc4481fe2040ff1
def v89 : W := 0x7ff80039cc4481ffe040c31
def v90 : W := 0x7fe0003ff04481fe8040ff4
def v91 : W := 0x3980981cc04c20c3022061811
def v92 : W := 0x1839860c1cc0000000000000
def v93 : W := 0xfffffffffffffceed7af75ebd7b
def v94 : W := 0x7ff8003ffc4481af6040d7b
def v95 : W := 0xffffffff9f3e7377ffffea54a94
def v96 : W := 0x43c00c018006031d00780f003c0
def v97 : W := 0x780f803c07c021401400a00a
def v98 : W := 0xbc007006003803d100d41a806a0
def v99 : W := 0x3e00e01f007000a9028054814
def v100 : W := 0x3fc00300600180dd00ac1580560
def v101 : W := 0x803870861c38400081020040810
def v102 : W := 0xfc3fffffffffffe0ebd6baf5eb5
def v103 : W := 0x3c1831860c18c0e1429450a14a
def v104 : W := 0x803870061c380300a9528a54a94
def v105 : W := 0x3f80f81cc04c22ff03e061811
def v106 : W := 0x3f80e01fc07022ff02807f814
def v107 : W := 0x3f80f81fc07c22d703606b81b
def v108 : W := 0x3fc07f00603f80dd00fc15807e0
def v109 : W := 0x3fc003000000005500ac0000000
def v110 : W := 0x3c01831860c18ce0428430a1421
def v111 : W := 0x40060c618306330028508a14284
def v112 : W := 0x3fc180000000003356000000000
def v113 : W := 0x43c00f01e007800c00280500140
def v114 : W := 0xffc7ffffe3ffffdf14fd5f8a7ea
def v115 : W := 0x3fff80007fc000bb7e0015bf000
def v116 : W := 0x3fc1fff800000077d7ffe000000
def v117 : W := 0x3fc1831860c18cee56ad75ab56b
def v118 : W := 0x40060ce18306700000000000000
def v119 : W := 0xc3ffffffffffff0ebd7bcf5ebde
def v120 : W := 0x3fff83f800000077ffafe000000
def v121 : W := 0x43c78ff80000000614294000000
def v122 : W := 0xfffffff9e3c7ff7fffffe50a14a
def v123 : W := 0x43c78001e3c0000a1400050a000
def v124 : W := 0xffff8fffffc7ffbf7e295fbf14a
def v125 : W := 0x43c60c618306300e1429450a14a
def v126 : W := 0xbc3870061c3800e0c38630e1c31
def v127 : W := 0x7fc78ff80000007756ad6000000
def v128 : W := 0x7fc78f78000003777efde000000
def v129 : W := 0xbff980067cc003bb7e001fbf000
def v130 : W := 0xbc3980067cc000a0420010a1000
def v131 : W := 0xfffff39ffff9cffbff863fffc31
def v132 : W := 0xbc007306603980c000841080420
def v133 : W := 0xfff9ff9ffcffcffdc3fe3fe1ff1
def v134 : W := 0xbfc07306603980dd00ac1580560
def v135 : W := 0xbc39f39800000060c3862000000
def v136 : W := 0xfffffffe7cf9cff7fffff0e1c31
def v137 : W := 0xbc39f31e7cf98ce0c38630e1c31
def v138 : W := 0xbff980067cc000bb560015ab000
def v139 : W := 0xbfc07306603983dd00fc1f807e0
def v140 : W := 0xbff9f39800000077d7af6000000
def v141 : W := 0xbff9f31800000377ffffe000000
def v142 : W := 0xc0007c07e03f838800501f807e0
def v143 : W := 0xfffe7fe7ff3ff3dda9fe9fd4ff4
def v144 : W := 0xc03e7c679f3e3300a9528a54a94
def v145 : W := 0xc03e0007ffc0038828001fbf000
def v146 : W := 0xfffffce7fffe73bbff529fffa94
def v147 : W := 0xc03e7ce000000300a9528000000
def v148 : W := 0x3f80981fc04c22ff02207f811
def v149 : W := 0xffc1ff180000037756fd6000000
def v150 : W := 0xffffffffe03f83ffffffff807e0
def v151 : W := 0xffc07307e03983d900841f80420
def v152 : W := 0xc03e7ce7fffe7388a9529fffa94
def v153 : W := 0xc03e7ce7ff3ff388a9529fd4ff4
def v154 : W := 0xffc07007e03803d900d41f806a0
def v155 : W := 0xffc00007e000039900001f80000
def v156 : W := 0xffc07c07e03e039900501f80280
def v157 : W := 0xffc07c07803e03dd00fc1f807e0
def v158 : W := 0xffc07f06603983d500fc1080420
def v159 : W := 0xffc07f06003803d500fc1a806a0
def v160 : W := 0xffc07ff80000035581ffe000000
def v161 : W := 0xffc07f07e03f80cc00ac1580560
def v162 : W := 0xfff9ff9800000375c3fe2000000
def v163 : W := 0xfff80007fc0003b96a001fb5000
def v164 : W := 0xffc7fff80000035714fd4000000
def v165 : W := 0xffc67f60000003573cfdc000000
def v166 : W := 0xfff98007fcc003b942001fa1000
def v167 : W := 0xfff87f0000000375ebfea000000
def v168 : W := 0xfffe7c6000000377ffffe000000
def v169 : W := 0xfffe0007ff00039928001f94000
def v170 : W := 0xfffe00079f0003bb7e001fbf000
def v171 : W := 0xfffe7fe000000355a9fe8000000
def v172 : W := 0xffffffffffc003ffffffffbf000
def v173 : W := 0xffff80067cc003b37e0010a1000
def v174 : W := 0xffff80061c0003b37e001ab5000
def v175 : W := 0xfffffff983063377ffffea14284
def v176 : W := 0xfffffff800000066d7af6000000
def v177 : W := 0xffff8ff8000003377e294000000
def v178 : W := 0xffff80f800000333ff03e000000
def v179 : W := 0xffff8007ffc000aa560015ab000
def v180 : W := 0xffff8c60000003377e79c000000
def v181 : W := 0xffff8318000003777ead6000000
def v182 : W := 0xfffffce000000333ff528000000
def v183 : W := 0xfffff39800000373ff862000000
def v184 : W := 0xfffff00000000373ffd6a000000
def v185 : W := 0xffffff00000003777efc0000000
def v186 : W := 0xfffffff803c07f77ffffe00a00a
def v187 : W := 0xfffffff80039cf77ffffe040c31
def v188 : W := 0xfffffff80007ff77ffffe00014a
def v189 : W := 0xfffffff8003f8377ffffe0007e0
def v190 : W := 0xfffffff8003e7377ffffe040a94
def v191 : W := 0xfffffff81fc00377ffffe03f000
def v192 : W := 0xfffffff81f007377ffffe054814
def v193 : W := 0xfffffff81cc04f77ffffe061811
def v194 : W := 0xfffffff860c1cf77ffffe000000
def v195 : W := 0xffff8ce7ffc673bb7e001fbf000
def v196 : W := 0xfffffffe1c384377ffffe040810
def v197 : W := 0xfffffffe1c380377ffffea54a94
def v198 : W := 0xfffffff983067377ffffe000000
def v199 : W := 0xffffffff9f000377ffffea14000
def v200 : W := 0xffffffff803e0377ffffea00280
def v201 : W := 0xffff80ffffc07fbb7e015fbf00a
def v202 : W := 0xffff8007ffc7ffbb7e001fbf14a
def v203 : W := 0xffff8c67ffc633bb7e509fbf284
def v204 : W := 0xffff839fffc1cfbb7e001fbf000
def v205 : W := 0xffc67f67e33fb3dd28fc9f947e4
def v206 : W := 0xffc07f07e3ffffdd00fc1f8a7ea
def v207 : W := 0xffc1ff9fe0ffcfdd00fc1f807e0
def v208 : W := 0xffc07fffe03fffdd00fd5f807ea
def v209 : W := 0xc03fffffffffff00a9528a54a94
def v210 : W := 0xffc67fe7e33ff3dd00fc1f807e0
def v211 : W := 0xfc3ffffffffffce0c38630e1c31
def v212 : W := 0xc03e7ce79f3e700081020040810

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 108, Nat.testBit (4008241320 * 2 ^ 32 + 3907578024) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v0,v1,v6,v7] (.node [v0,v1,v8,v9] (.node [v10,v0,v1,v2] .nil .nil) .nil) (.node [v0,v1,v11,v12] .nil .nil))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4 : BinaryTree (List W) := (.node [v0,v1,v2,v13,v4] (.node [v14,v0,v2,v3,v4] (.node [v15,v0,v1,v2,v5] (.node [v16,v0,v1,v2,v3] (.node [v17,v18,v0,v1,v2] (.node [v19,v20,v0,v1,v2] .nil .nil) (.node [v21,v0,v1,v2,v22] .nil .nil)) (.node [v23,v0,v1,v2,v4] (.node [v24,v0,v1,v2,v25] .nil .nil) .nil)) (.node [v26,v0,v1,v3,v5] (.node [v27,v0,v1,v3,v4] (.node [v28,v0,v1,v2,v4] .nil .nil) .nil) (.node [v29,v0,v1,v2,v3] (.node [v30,v0,v1,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v31,v9] (.node [v0,v32,v3,v4,v5] (.node [v0,v33,v2,v4,v5] (.node [v34,v0,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v35,v3,v7] (.node [v0,v1,v36,v11,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v37,v12] (.node [v0,v1,v2,v37,v38] (.node [v0,v1,v2,v39,v4] .nil .nil) .nil) (.node [v0,v1,v2,v40,v4] (.node [v0,v1,v2,v41,v4] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v42] (.node [v0,v1,v2,v43,v4] (.node [v0,v1,v2,v44,v4] (.node [v0,v1,v2,v45,v4] (.node [v0,v1,v2,v46,v4] .nil .nil) .nil) (.node [v0,v1,v2,v22,v4] (.node [v0,v1,v2,v22,v25] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v47] (.node [v0,v1,v2,v3,v48] (.node [v0,v1,v2,v3,v49] .nil .nil) .nil) (.node [v0,v1,v2,v3,v50] (.node [v0,v1,v2,v3,v51] .nil .nil) .nil))) (.node [v0,v1,v3,v8,v4] (.node [v0,v1,v2,v3,v52] (.node [v0,v1,v2,v3,v25] (.node [v0,v1,v2,v3,v53] .nil .nil) .nil) (.node [v0,v1,v2,v6,v54] (.node [v0,v1,v2,v55,v54] .nil .nil) .nil)) (.node [v56,v1,v2,v3,v5] (.node [v57,v1,v2,v4,v5] (.node [v58,v1,v3,v4,v5] .nil .nil) .nil) (.node [v2,v3,v59,v4,v5] (.node [v60,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5ll : BinaryTree (List W) := (.node [v61,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v2,v3,v4] (.node [v63,v0,v1,v2,v3,v4] (.node [v64,v65,v1,v2,v3,v4] (.node [v66,v0,v1,v2,v3,v4] (.node [v67,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v68,v69,v0,v1,v3,v4] (.node [v70,v71,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v72,v0,v1,v2,v3,v50] (.node [v72,v0,v1,v2,v37,v4] (.node [v72,v73,v0,v1,v2,v4] .nil .nil) .nil) (.node [v72,v0,v1,v2,v3,v38] (.node [v72,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v74,v0,v1,v2,v3,v4] (.node [v74,v75,v0,v1,v2,v3] (.node [v76,v0,v1,v2,v3,v4] (.node [v77,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v74,v0,v1,v2,v3,v54] (.node [v74,v0,v1,v2,v46,v4] .nil .nil) .nil)) (.node [v78,v0,v1,v2,v3,v4] (.node [v79,v0,v1,v2,v3,v4] (.node [v74,v0,v1,v2,v55,v4] .nil .nil) .nil) (.node [v80,v0,v1,v2,v3,v4] (.node [v81,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v21,v0,v1,v2,v3,v5] (.node [v19,v18,v0,v1,v2,v5] (.node [v82,v0,v1,v2,v3,v54] (.node [v82,v83,v0,v2,v3,v5] (.node [v84,v85,v1,v2,v3,v5] .nil .nil) .nil) (.node [v86,v0,v1,v2,v3,v54] (.node [v86,v87,v0,v1,v3,v5] .nil .nil) .nil)) (.node [v88,v0,v1,v2,v3,v5] (.node [v17,v0,v1,v2,v3,v4] (.node [v19,v0,v1,v2,v37,v4] .nil .nil) .nil) (.node [v89,v0,v1,v2,v3,v5] (.node [v90,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v91,v0,v1,v2,v37,v4] (.node [v92,v2,v3,v4,v5,v93] (.node [v94,v0,v1,v2,v3,v5] (.node [v21,v0,v1,v2,v3,v95] .nil .nil) .nil) (.node [v91,v96,v0,v2,v4,v5] (.node [v97,v98,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v18,v0,v1,v2,v3,v54] (.node [v99,v0,v1,v2,v37,v4] (.node [v99,v100,v0,v1,v4,v5] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by decide +kernel
def tree_5lr : BinaryTree (List W) := (.node [v0,v101,v102,v3,v4,v5] (.node [v69,v0,v1,v3,v4,v95] (.node [v103,v104,v1,v3,v4,v5] (.node [v24,v0,v1,v2,v4,v5] (.node [v105,v0,v1,v2,v4,v5] (.node [v106,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v107,v0,v1,v2,v4,v5] (.node [v24,v0,v1,v2,v4,v95] .nil .nil) .nil)) (.node [v108,v0,v1,v2,v4,v5] (.node [v109,v0,v1,v2,v3,v4] (.node [v110,v111,v0,v3,v4,v5] .nil .nil) .nil) (.node [v69,v0,v1,v2,v3,v4] (.node [v112,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v113,v1,v2,v114,v4,v5] (.node [v115,v0,v1,v2,v3,v5] (.node [v116,v0,v1,v2,v3,v4] (.node [v117,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v118,v1,v119,v3,v4,v5] (.node [v120,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v121,v1,v2,v3,v4,v122] (.node [v123,v1,v2,v3,v124,v5] (.node [v125,v126,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v127,v1,v2,v3,v4] (.node [v0,v128,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v0,v1,v129,v2,v3,v5] (.node [v0,v130,v2,v3,v131,v5] (.node [v0,v132,v2,v133,v4,v5] (.node [v0,v132,v1,v2,v37,v4] (.node [v0,v98,v1,v2,v37,v4] .nil .nil) .nil) (.node [v0,v130,v1,v2,v3,v54] (.node [v0,v85,v1,v2,v3,v54] .nil .nil) .nil)) (.node [v0,v1,v134,v2,v4,v5] (.node [v0,v135,v2,v3,v4,v136] (.node [v0,v137,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v138,v2,v3,v5] (.node [v0,v1,v139,v2,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v35,v2,v3,v54] (.node [v0,v1,v36,v2,v37,v4] (.node [v0,v1,v140,v2,v3,v4] (.node [v0,v1,v141,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v142,v2,v3,v4] (.node [v0,v1,v36,v143,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v144,v3,v4,v5] (.node [v0,v1,v145,v2,v3,v4] (.node [v0,v1,v35,v3,v146,v5] .nil .nil) .nil) (.node [v0,v1,v147,v3,v4,v95] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by decide +kernel
def tree_5l : BinaryTree (List W) := .node [v148,v0,v1,v2,v4,v5] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v149,v4] (.node [v0,v1,v2,v37,v4,v150] (.node [v0,v1,v2,v151,v4,v5] (.node [v0,v1,v2,v31,v3,v4] (.node [v0,v1,v2,v152,v3,v4] (.node [v0,v1,v2,v153,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v154,v4,v5] (.node [v0,v1,v2,v155,v9,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v37,v3,v4] (.node [v0,v1,v2,v156,v4,v5] (.node [v0,v1,v2,v157,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v37,v4,v9] (.node [v0,v1,v2,v37,v114,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v22,v3,v4] (.node [v0,v1,v2,v46,v4,v5] (.node [v0,v1,v2,v46,v4] (.node [v0,v1,v2,v46,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v158,v4,v5] (.node [v0,v1,v2,v159,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v22,v4,v95] (.node [v0,v1,v2,v22,v4,v5] (.node [v0,v1,v2,v22,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v160,v4] (.node [v0,v1,v2,v161,v4,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v54,v4] (.node [v0,v1,v2,v3,v162,v4] (.node [v0,v1,v2,v3,v163,v5] (.node [v0,v1,v2,v3,v164,v4] (.node [v0,v1,v2,v3,v165,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v166,v5] (.node [v0,v1,v2,v3,v167,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v168,v4] (.node [v0,v1,v2,v3,v169,v5] (.node [v0,v1,v2,v3,v170,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v11,v4] (.node [v0,v1,v2,v3,v171,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v50,v5] (.node [v0,v1,v2,v3,v54,v172] (.node [v0,v1,v2,v3,v54,v9] (.node [v0,v1,v2,v3,v54,v124] .nil .nil) .nil) (.node [v0,v1,v2,v3,v50,v4] (.node [v0,v1,v2,v3,v50] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v25] (.node [v0,v1,v2,v3,v173,v5] (.node [v0,v1,v2,v3,v174,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v25,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by decide +kernel
def tree_5rr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v175] (.node [v0,v1,v2,v3,v4,v176] (.node [v0,v1,v2,v3,v4,v177] (.node [v0,v1,v2,v3,v4,v178] (.node [v0,v1,v2,v3,v179,v5] (.node [v0,v1,v2,v3,v25,v95] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v180] (.node [v0,v1,v2,v3,v4,v181] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v182] (.node [v0,v1,v2,v3,v4,v183] (.node [v0,v1,v2,v3,v4,v184] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v185] (.node [v0,v1,v2,v3,v4,v7] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v186] (.node [v0,v1,v2,v3,v4,v187] (.node [v0,v1,v2,v3,v4,v188] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v189] (.node [v0,v1,v2,v3,v4,v190] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v191] (.node [v0,v1,v2,v3,v4,v192] (.node [v0,v1,v2,v3,v4,v193] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v194] .nil .nil)))) (.node [v0,v1,v2,v3,v195,v5] (.node [v0,v1,v2,v3,v4,v95] (.node [v0,v1,v2,v3,v4,v196] (.node [v0,v1,v2,v3,v4,v197] (.node [v0,v1,v2,v3,v4,v198] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v199] (.node [v0,v1,v2,v3,v4,v200] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v201,v5] (.node [v0,v1,v2,v3,v38,v5] (.node [v0,v1,v2,v3,v202,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v203,v5] (.node [v0,v1,v2,v3,v204,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v205,v4,v5] (.node [v0,v1,v2,v55,v4,v5] (.node [v0,v1,v2,v206,v4,v5] (.node [v0,v1,v2,v3,v12,v5] .nil .nil) .nil) (.node [v0,v1,v2,v207,v4,v5] (.node [v0,v1,v2,v208,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v209,v3,v4,v5] (.node [v0,v1,v2,v6,v4,v5] (.node [v0,v1,v2,v210,v4,v5] .nil .nil) .nil) (.node [v0,v2,v211,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v3,v25,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v0,v1,v212,v3,v4,v5] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6l : BinaryTree (List W) := (.node [v18,v0,v1,v2,v3,v4,v5] (.node [v82,v0,v1,v2,v3,v4,v5] (.node [v72,v0,v1,v2,v3,v4,v5] (.node [v68,v0,v1,v2,v3,v4,v5] (.node [v70,v0,v1,v2,v3,v4,v5] (.node [v64,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v72,v0,v1,v2,v3,v4] .nil .nil)) (.node [v74,v0,v1,v2,v3,v4,v5] (.node [v74,v0,v1,v2,v3,v4] .nil .nil) (.node [v84,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v92,v0,v1,v2,v3,v4,v5] (.node [v19,v0,v1,v2,v3,v4,v5] (.node [v86,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v75,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v91,v0,v1,v2,v3,v4,v5] (.node [v97,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v99,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v118,v0,v1,v2,v3,v4,v5] (.node [v87,v0,v1,v2,v3,v4,v5] (.node [v110,v0,v1,v2,v3,v4,v5] (.node [v103,v0,v1,v2,v3,v4,v5] (.node [v73,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v100,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v69,v0,v1,v2,v3,v4,v5] (.node [v69,v0,v1,v2,v3,v4] .nil .nil) (.node [v111,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v71,v0,v1,v2,v3,v4,v5] (.node [v113,v0,v1,v2,v3,v4,v5] (.node [v96,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v83,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v123,v0,v1,v2,v3,v4,v5] (.node [v125,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v121,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by decide +kernel
def tree_6r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v114,v4,v5] (.node [v0,v1,v36,v2,v3,v4,v5] (.node [v0,v65,v1,v2,v3,v4,v5] (.node [v0,v132,v1,v2,v3,v4,v5] (.node [v0,v98,v1,v2,v3,v4,v5] (.node [v0,v101,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v85,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v130,v1,v2,v3,v4,v5] (.node [v0,v126,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v135,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v102,v3,v4,v5] (.node [v0,v1,v147,v2,v3,v4,v5] (.node [v0,v1,v35,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v119,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v37,v3,v4] (.node [v0,v1,v2,v155,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v37,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v9,v5] (.node [v0,v1,v2,v3,v54,v4,v5] (.node [v0,v1,v2,v3,v143,v4,v5] (.node [v0,v1,v2,v3,v133,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v54,v4] .nil .nil)) (.node [v0,v1,v2,v3,v4,v131,v5] (.node [v0,v1,v2,v3,v4,v124,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v146,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v150] (.node [v0,v1,v2,v3,v4,v5,v136] (.node [v0,v1,v2,v3,v4,v5,v122] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v95] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v93] (.node [v0,v1,v2,v3,v4,v5,v172] .nil .nil) (.node [v0,v1,v2,v3,v4,v95] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by decide +kernel
def tree_6 : BinaryTree (List W) := .node [v0,v104,v1,v2,v3,v4,v5] tree_6l tree_6r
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
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 10]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 9 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3907578024) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 14, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123300

open PEqualNP.Outside.L_meta_123300 in
theorem PEqualNP.Outside.L_meta_123300 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3907578024) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3907578024) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4008241320 * 2 ^ 32 + 3907578024) 9 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

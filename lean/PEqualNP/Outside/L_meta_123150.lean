import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123150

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

def v0 : W := 0x3cfc7e38fc7ffc23a128c251956
def v1 : W := 0xd30f93ff27f99e481c46b88d665
def v2 : W := 0xe3f3e3c7c78e1d874b8d171a383
def v3 : W := 0xfc03fc07f80fe3d00ed01da02a8
def v4 : W := 0xfffc0007fff003fef0000ff6c00
def v5 : W := 0xfffffff8000003fdf7fb6000000
def v6 : W := 0xd30f93ff27f0024814422884400
def v7 : W := 0xe3f383c707881d8448041008201
def v8 : W := 0x30fc7238e47f9c0301088211146
def v9 : W := 0xff03ffc7ff8ffc0008041008201
def v10 : W := 0x3fc023807f01c2ff128c257d56
def v11 : W := 0xc3007e3f038fffdd5128cda7556
def v12 : W := 0x3fffffff0000307fb6ff6c00
def v13 : W := 0x3c007c00f80fe00000000000000
def v14 : W := 0x6c0000099c010bbdd009265
def v15 : W := 0x2cf06c0727f99db5ebbdd88d665
def v16 : W := 0x7fff99c0208049fffe65
def v17 : W := 0x2cf393f8d8099db6ec46b77ba65
def v18 : W := 0x7e7ff9c0208049f9f7e7
def v19 : W := 0x30fc7038e07783cf57cbaf975e6
def v20 : W := 0xd8099c020804977ba65
def v21 : W := 0x7fffffc0208049addf77
def v22 : W := 0xeff3edc7db86626bbd6e7adcf33
def v23 : W := 0x7fffffc020804975bbd7
def v24 : W := 0xdf0f9dff3bf1e1a4eaa5d54bad5
def v25 : W := 0x3fff8000ffc010badd0093d7
def v26 : W := 0x3fff800099c010ffff009265
def v27 : W := 0x3f3f8000f9c010fcfb0093e7
def v28 : W := 0xfc023804701c23a128c251956
def v29 : W := 0x3fff8000ffc010d6ef009377
def v30 : W := 0x1c0fe3c0387e1e79bb8d18ecf83
def v31 : W := 0x1c0c1c3fc78e1e7abc76771a383
def v32 : W := 0xc30381c0fc7fffde56d3a251956
def v33 : W := 0x3fc0007fff0002ef0000ff6c00
def v34 : W := 0x3fc03fff80fe02df92b7da02a8
def v35 : W := 0x1c0c1c3820718278b472e885464
def v36 : W := 0x3fffc0007ffe02efed01256ea8
def v37 : W := 0x3fffff80000002df7fb6000000
def v38 : W := 0x3fc03f807f01c2bb12ee25dd57
def v39 : W := 0x3fc03f807f01c27e12dc25b957
def v40 : W := 0x3fc03f804701c2ff12be251956
def v41 : W := 0xfffffc07fff003fef6d00ff6c00
def v42 : W := 0x100c123824799c0000008001044
def v43 : W := 0xe3f3e3c7c78e1c03090c1218303
def v44 : W := 0xfffffffff80003fdf7fb6da0000
def v45 : W := 0x1c0c103838718278b442a8e5c64
def v46 : W := 0xfc03fc07f80fe2400c401880220
def v47 : W := 0xe3f00007fff0018640000ff6c00
def v48 : W := 0x1c0c1c383871e268b462e8c5c74
def v49 : W := 0xfffc1c3ffff003fef4726ff6c00
def v50 : W := 0xfffffff8387003fdf7fb68e4c00
def v51 : W := 0xe3f3fff80000018547fb6000000
def v52 : W := 0x1ff01fc03f81fe57455d0aba12b
def v53 : W := 0xc30f83ff07f81c081806b00d645
def v54 : W := 0x1c0ffffffff0027bb7fb6ff6c00
def v55 : W := 0x2cf06c00d80661a7e3a94752992
def v56 : W := 0x20f06200c40e1c0301080210102
def v57 : W := 0xd30f93ff27f99c0008049009245
def v58 : W := 0xfffffff83801e3fdf7fb68a0028
def v59 : W := 0xe3ffe3f8000001adf3ab6000000
def v60 : W := 0xdf0f9fff3ff9fe581c56b8ad66d
def v61 : W := 0xfffc1c07fff1e3fef4500ff6c28
def v62 : W := 0x2c03fc00d80fe1900ed015202a8
def v63 : W := 0x2c006c07f80fe1900a901da02a8
def v64 : W := 0xfc03fc07f80fe1800a801500280
def v65 : W := 0x2cf00007fff001b6e0000ff6c00
def v66 : W := 0x2cf0000727f001b4e0000884400
def v67 : W := 0xff0ffffff80fe3d81ed23da02a8
def v68 : W := 0xfffc000727f003fcf0000884400
def v69 : W := 0xe3f3e3c707881d854b8d1008201
def v70 : W := 0xffff93fffff003fef4422ff6c00
def v71 : W := 0x2cf3fff8000001b5e7fb6000000
def v72 : W := 0x2cf393f8000001b4e4422000000
def v73 : W := 0xffff93f8000003fcf4422000000
def v74 : W := 0xe3f383c7c7881d864804171a201
def v75 : W := 0xf3fc0007e7f003ce50000f96400
def v76 : W := 0x2f0c6ff8dff67d981296a52d4cd
def v77 : W := 0xc3f383c707881c07490d121a303
def v78 : W := 0xff0ffc07ffffe3d81ed01da46a8
def v79 : W := 0xffffffff27f003fdf7fb6884400
def v80 : W := 0xd3ff93f80000026df56b6000000
def v81 : W := 0xd3fc000727f0026ef0000ad6c00
def v82 : W := 0xeff3efc7df8e7d974b9d173a38b
def v83 : W := 0xfffc6c07fff663fef2900ff6c88
def v84 : W := 0xfffffff8d80663fdf7fb6520088
def v85 : W := 0x3c007c00f807e3d006d00da00a8
def v86 : W := 0xff03ffc7ff8fffd00ed41da82a9
def v87 : W := 0xf3fff3f8000003cd57cb2000000
def v88 : W := 0xc30383c707881c0008041008201
def v89 : W := 0x3c007c00f80fe19002900520088
def v90 : W := 0x3c007c00f80fe250045008a0028
def v91 : W := 0xe3fc0007c7f001aef0000756c00
def v92 : W := 0xdff39fc73f81fd874b8d171a383
def v93 : W := 0xc3fc000707f003fef0000ff6c00
def v94 : W := 0xff0ffffffffffe481c46b88d665
def v95 : W := 0xfff3ffc7ff8ffd874b8d171a383
def v96 : W := 0x3cfc7e38fc7ffc0301088211146
def v97 : W := 0x3cf07e00fc0ffc0301080210102
def v98 : W := 0x3c0c7e38fc7ffc0000008001044
def v99 : W := 0x3c03fc00f80fe0000ed010002a8
def v100 : W := 0x3cfc7c38f877e3df57dbafb75ee
def v101 : W := 0x3cfc0007fff00022a0000ff6c00
def v102 : W := 0xc3f383c707801d874b8d171a383
def v103 : W := 0xfffffff8f80fe3fdf7fb6000000
def v104 : W := 0xc303fffffff003df57fb6ff6c00
def v105 : W := 0xfffc7c07ffffe3fef0000ff6c00
def v106 : W := 0xd30c000727f0024810000884400
def v107 : W := 0xc3ff83f8000003fdf7fb6000000
def v108 : W := 0xc3fc7c0707ffe3fef0000ff6c00
def v109 : W := 0xcf038fc71f887c20a8245048a11
def v110 : W := 0xc3ff83f8f80fe3fdf7fb6000000
def v111 : W := 0xd30f93f80000024814422000000
def v112 : W := 0xd30ffffffff0024b17fb6ff6c00
def v113 : W := 0xffff93ff27f99ffcfc46b88d665
def v114 : W := 0xfff3fc07f80fe3d44ed01da02a8
def v115 : W := 0xfffffffffff003fff7fb6ff6c00
def v116 : W := 0xe3f0103fc78181864442a713064
def v117 : W := 0xe30fe1ffc3fe01a4eaa5d54bad5
def v118 : W := 0xe3f3e3c02071818543898885464
def v119 : W := 0xffff93ff27f003fcf4422884400
def v120 : W := 0xfffc000000099ffcf8049009265
def v121 : W := 0xfc03fffffff003d307fb6ff6c00
def v122 : W := 0xff03fdc004701fde56d3a251956
def v123 : W := 0xff00023ffb801fdd5128cda7556
def v124 : W := 0xff0ffff8f80fe24814422000000
def v125 : W := 0xffffffff27f99ffdfffff88d665
def v126 : W := 0xef0fefffdff67e481c46b88d665
def v127 : W := 0xd3f391c72389826bbd6e7adcf33
def v128 : W := 0xff0f93fffff99e481c46b88d665
def v129 : W := 0xff0c7c07ffffe24810000884400
def v130 : W := 0xffff93fffff99ffefc46bfffe65
def v131 : W := 0xfffffff8200983fdf7fb6000000
def v132 : W := 0xfffffff8000fe3fdf7fb6000000
def v133 : W := 0xff0fffff27f99e481c46b88d665
def v134 : W := 0xfffffff83801e3fdf7fb6000000
def v135 : W := 0xc0ff823f04701ff3aff8dff1bfe
def v136 : W := 0xf3f3f3c7e78f9d874b8d171a383
def v137 : W := 0xfffc1c07fff1e3fef0000ff6c00
def v138 : W := 0xfffc1007fff983fef0000ff6c00
def v139 : W := 0xfffc0007ffffe3fef0000ff6c00
def v140 : W := 0xe3f3e3c7ff8ffd874b8d171a383
def v141 : W := 0xff0ffffffffffe581c56b8ad66d
def v142 : W := 0xfffc7c07ffffe3fef4500ff6c28
def v143 : W := 0xfffffff8f80fe3fdf7fb68a0028
def v144 : W := 0xf30ff3ffe7ff9e481c46b88d665
def v145 : W := 0xe3f3ffc7c78ffd874b8d171a383
def v146 : W := 0xc30f83ff07f01e481c46b88d665
def v147 : W := 0xf3fff3ffe7ff9fcf5fcfbf9f7e7
def v148 : W := 0x3cfffff800000021a7fb6000000
def v149 : W := 0xff03fc07fb8fe3dc5ed01da66a8
def v150 : W := 0xfc007c07f80fe3d000000da0000
def v151 : W := 0xffffffff038003fdf7fb6da6400
def v152 : W := 0xffff81c7fff003fef6d32ff6c00
def v153 : W := 0xfc03fc00f80fe3d006d00000000
def v154 : W := 0xff03fdc7f80fe3dc5ed33da02a8
def v155 : W := 0xfffffff8000001a5e3a94000000
def v156 : W := 0xfffc0007fff001a6e0000752800
def v157 : W := 0xff03fdc7fb8fe3d44ed51daa2a9
def v158 : W := 0xfffffff800000269b56a6000000
def v159 : W := 0xfffc0007fff0026ab0000ad4c00
def v160 : W := 0xff03fdc7fb8fe3d81ed63dac6a9
def v161 : W := 0x3c007c07f80fe00008001da02a8
def v162 : W := 0xfc7ffc0200008251956
def v163 : W := 0x3cfc7e3ffffffc23a92cdaddf77
def v164 : W := 0xc30381c0000003dc56d32000000
def v165 : W := 0xf80fe00000000000000
def v166 : W := 0x4701c0200008251956
def v167 : W := 0xff03fdc0000003dc56d32000000
def v168 : W := 0x99c0008049009265
def v169 : W := 0xfffc0000000003fcf0000000000
def v170 : W := 0x2071800000008885464
def v171 : W := 0xe3f3e3c00000018543890000000
def v172 : W := 0x3cfc7e3ffffffc23a92cd75bbd7
def v173 : W := 0xfc7ffc0208049259bd7
def v174 : W := 0xfc7ffc0208049259b77
def v175 : W := 0xc30381c7038003dc56d32da6400
def v176 : W := 0x727f99c000804988d665
def v177 : W := 0x2cf06c00000001b5e3b94000000
def v178 : W := 0x2cf06c00d80661b5e3b94520088
def v179 : W := 0x7c78e1c020804171a383
def v180 : W := 0x1c0c1c3800000278b4726000000
def v181 : W := 0x727f99c0208049addf77
def v182 : W := 0xd30f93fffffffe4a1c46baddf77
def v183 : W := 0xd30f93ffe7ff9e4a1c46bf9f7e7
def v184 : W := 0xd30f93fffff99e4a1c46bfffe65
def v185 : W := 0x727f99c0208049a9f767
def v186 : W := 0x727f99c0208049adfe65
def v187 : W := 0xe3f3e3c7e7ff9d874b8d9f9f7e7
def v188 : W := 0x1c0c1c3838700278b47268e4c00
def v189 : W := 0x1c0c1c383801e278b47268a0028
def v190 : W := 0x7c78ffc020804971b3d7
def v191 : W := 0x7c78f9c020804971b3e7
def v192 : W := 0xe3f3e3c7fffffd874b8d975bbd7
def v193 : W := 0x7c7fe1c020804975bbd7
def v194 : W := 0x7c7fe1c020804971f7c7
def v195 : W := 0x7f80fe00008001da02a8
def v196 : W := 0x7e7ff9c020804971b3c7
def v197 : W := 0x7e7f99c0208049f9f665
def v198 : W := 0x7e7ff9c0208049a9d767
def v199 : W := 0x3fc03f80000002df12b6000000
def v200 : W := 0x7fff0000200000ff6c00
def v201 : W := 0xc303fff8000003dd57fb6000000
def v202 : W := 0x3fff80000000107fb6000000
def v203 : W := 0x1c0ffff800000279b7fb6000000
def v204 : W := 0xfc03fff8000003d107fb6000000
def v205 : W := 0xd30ffff80000024917fb6000000
def v206 : W := 0xfffc0007fff99ffef8049fffe65
def v207 : W := 0xfffffffffffffda7ebadd75bbd7
def v208 : W := 0x7fff99c0208049adde65
def v209 : W := 0x7fffffc0208049259b57
def v210 : W := 0x7ffff9c0208049ffffe7
def v211 : W := 0xfffffffffffffe6bbd6efaddf77
def v212 : W := 0x7c00000fe00000000000000
def v213 : W := 0x7fffffc0208049ffdfff
def v214 : W := 0x7fffffc0208049fbf7ef
def v215 : W := 0x7fffffc0208049ffbbff
def v216 : W := 0x7fffffc0208049fdfff7
def v217 : W := 0x7fffffc0208049ffffd7
def v218 : W := 0x7fffffc0208049ffff77
def v219 : W := 0x7fffffc0208049fffeed
def v220 : W := 0x1038000180000442a001064
def v221 : W := 0xe3f00007c780018640000712000
def v222 : W := 0x23800001c010128c001156
def v223 : W := 0xff000007fb8003dc50000da6400
def v224 : W := 0x7e38000ffc010128c001156
def v225 : W := 0xc3000007038003dc50000da6400
def v226 : W := 0x3cfffff8fc7ffc23ad6ef259b77
def v227 : W := 0x3cfffff8fc7ffc23abadd259bd7
def v228 : W := 0x393f800099c000c46b009265
def v229 : W := 0xd30fffff27f99e491ffff88d665
def v230 : W := 0x2cf00000d80001b6e0000772800
def v231 : W := 0x7e38fc7ffc030128c251956
def v232 : W := 0x7e38000ffc01092cd009377
def v233 : W := 0x7e38000ffc01092cd0093d7
def v234 : W := 0x2cf06c00d80661b6e2900772888
def v235 : W := 0xd30ff3ff27ff9e491fcfb88d7e7
def v236 : W := 0x3e3c0000e1c010b8d1008383
def v237 : W := 0x1c0c000038700278b00008e4c00
def v238 : W := 0x393f800099c010d6ef009377
def v239 : W := 0x393f800099c010d4fb009367
def v240 : W := 0xd30fffff27fffe491d6ef88d777
def v241 : W := 0x393f800099c010d6ff009265
def v242 : W := 0x1c0c1c003871e278b45008e4c28
def v243 : W := 0x3f3f8000f9c010b8d90093c7
def v244 : W := 0x3e3c0000ffc010b8d90093d7
def v245 : W := 0xe3f3f3ffc78f9d874fcfb71b3e7
def v246 : W := 0x3e3c0000f9c010b8d90093e7
def v247 : W := 0xe3f3ffffc78ffd874badd71b3d7
def v248 : W := 0x3e3f8000e1c010badd0093d7
def v249 : W := 0x3e3f8000e1c010b8fb0093c7
def v250 : W := 0x3e3c7c78e1c030b8d171a383
def v251 : W := 0x3f3f800099c010fcfb009265
def v252 : W := 0x3fc00000fe0000ed010002a8
def v253 : W := 0x3fc000007f0002ef0000256c00
def v254 : W := 0x3f3f8000f9c010d4eb009367
def v255 : W := 0xfc000007fff003d200000ff6c00
def v256 : W := 0xd30c0007fff0024a10000ff6c00
def v257 : W := 0xc3000007fff003de50000ff6c00
def v258 : W := 0xfffffff800099ffdfffff009265
def v259 : W := 0x3fff800099c010d6ef009265
def v260 : W := 0x3fff8000ffc01092cd009357
def v261 : W := 0x3fff8000f9c010ffff0093e7
def v262 : W := 0x1c0c0007fff0027ab0000ff6c00
def v263 : W := 0x3fff8000ffc010ffef0093ff
def v264 : W := 0x3fff8000ffc010fdfb0093ef
def v265 : W := 0x3fff8000ffc010ffdd0093ff
def v266 : W := 0x3fff8000ffc010feff0093f7
def v267 : W := 0x3fff8000ffc010ffff009377
def v268 : W := 0x3fff8000ffc010ffff0092ed
def v269 : W := 0x3fff8000ffc010ffff0093d7
def v270 : W := 0xc023804701c0000008001044
def v271 : W := 0xd3ff93ff27f99e6bbd6efaddf77
def v272 : W := 0xc003800700020a020c041854
def v273 : W := 0xe303e1c7c38e01844a85150a281
def v274 : W := 0xf0000004701c23a128c251956
def v275 : W := 0xf0000000000023a1284250912
def v276 : W := 0xd30391c7238982481c46388c621
def v277 : W := 0x100c103820718268b462e8c5c74
def v278 : W := 0xfc003800700023a128c251956
def v279 : W := 0xfc000004700022a0000250800
def v280 : W := 0xfffc023ffff01ffff128cff7d56
def v281 : W := 0xf0023800001c23a128c251956
def v282 : W := 0xf0020004001c0301080210102
def v283 : W := 0xe3ffe3ffc7fe1da7ebadd75bbd7
def v284 : W := 0xf3fff800000025e7fb6000000
def v285 : W := 0xfc0007fff00022a0000ff6c00
def v286 : W := 0xfffff800000021a7fb6000000
def v287 : W := 0xfc023800000021a1284000000
def v288 : W := 0xfffffff804701ffff7fbe251956
def v289 : W := 0x100c1038207182481442a885464
def v290 : W := 0x20f06000c006018743890712182
def v291 : W := 0x1c0c1c383871e020a020c041854
def v292 : W := 0xc30381c7038001844a85150a281
def v293 : W := 0x20f06000c00601a7e3a94752992
def v294 : W := 0x2cf06c00d8066023a1284250912
def v295 : W := 0xc30381c7038002481c46388c621
def v296 : W := 0xf00007fff00026e0000ff6c00
def v297 : W := 0x3c0c7c38f87fe020a020c041854
def v298 : W := 0x3c007e38f80ffc010128c001156
def v299 : W := 0x3c007c00fc7ffc0200008251956
def v300 : W := 0x3cf07c00f80fe023a1284250912
def v301 : W := 0x3cfc7e3800000021a1284000000
def v302 : W := 0xfffffff8fc7ffffff7fbe251956
def v303 : W := 0x3cfc0000fc700022a0000250800
def v304 : W := 0xfffc7e3ffffffffff128cff7d56
def v305 : W := 0x3cfc7c00fc7fe022a0000250800
def v306 : W := 0x3cfc7e38f80fe021a1284000000
def v307 : W := 0xc30f83ff07f81c0008049009245
def v308 : W := 0xc3f383c707881c03090c1218303
def v309 : W := 0xffffffffc78e1fffffff771a383
def v310 : W := 0xd3fc000727f0026ab0000ad4c00
def v311 : W := 0xffffe3c7fffe1ffffb8d1ffef83
def v312 : W := 0xd3ff93f800000269b56a6000000
def v313 : W := 0xe3ffe3f8000001a5e3a94000000
def v314 : W := 0xe3fc0007c7f001a6e0000752800
def v315 : W := 0xfffffffffb8003fdf7fb6da6400
def v316 : W := 0xfffffdc7fff003fef6d32ff6c00
def v317 : W := 0xfc023804701c2bb128c255d56
def v318 : W := 0xc30381c7000003dc5ed33da02a8
def v319 : W := 0xc0038007000003d00ed01da02a8
def v320 : W := 0x3ffc7ff8fffffc27e12dc25b957
def v321 : W := 0x3ffc7ff8fc7ffc2ff12be251956
def v322 : W := 0x3ffc7ff8fffffc2bb12ee25dd57
def v323 : W := 0xc3038007038003dc5ed01da66a8
def v324 : W := 0xfc023804701c27e128c253956
def v325 : W := 0xc30381c7038003d81ed63dac6a9
def v326 : W := 0xc30381c7038003d44ed51daa2a9
def v327 : W := 0xfc023804701c27e129c253956
def v328 : W := 0xfc023804701c27e129c251956
def v329 : W := 0xfc0238fc7ffc23a128c251956
def v330 : W := 0xfc023807f01c23a128c257d56
def v331 : W := 0xfc023804701c2bb12ae255d56
def v332 : W := 0xfc023804701c2bb12ae251956
def v333 : W := 0xfc023804781c23a128c251956
def v334 : W := 0xfc023807f01c23a12cc25dd57
def v335 : W := 0xfc023807f01c23a12cc25b957
def v336 : W := 0xfc03f804701c23a12ee259957
def v337 : W := 0xfc03f804701c23a12dc259957
def v338 : W := 0xfc03f804701c23a12be251956
def v339 : W := 0xfc7e38047ffc23a128c251956
def v340 : W := 0x3ffc7e38fffffc2ff128c257d56
def v341 : W := 0x30c03f807f01c081006a00d445
def v342 : W := 0x2c006c00d806619002900520088
def v343 : W := 0x3f003c007801c07410d021a103
def v344 : W := 0x1c001c003801e250045008a0028
def v345 : W := 0x3f00007fff0000640000ff6c00
def v346 : W := 0x3fc00000000002cf0000000000
def v347 : W := 0x3f3fff80000000547fb6000000
def v348 : W := 0x1c03fc00380fe2500ed018a02a8
def v349 : W := 0xfc03fc00000fe3d00ed010002a8
def v350 : W := 0x3fc000707f0002ef0000ff6c00
def v351 : W := 0x3fc0007c7f0002ef0000756c00
def v352 : W := 0x3fc000727f0002ef0000ad6c00
def v353 : W := 0xfc03fc00000003d006d00000000
def v354 : W := 0xfffffffff80fe3fdfffb7da02a8
def v355 : W := 0x3fc023807f01c2bb128c255d56
def v356 : W := 0x3fc023807f01c27e128c253956
def v357 : W := 0x1c001c07f80fe2500c501da02a8
def v358 : W := 0xfc000007f80fe3d008001da02a8
def v359 : W := 0x3fc03f807f01c0f510fa21f547
def v360 : W := 0x3fc03f804701c2bb12ae251956
def v361 : W := 0x3fc03f804701c27e129c251956
def v362 : W := 0x3fc03f807f01c23a12cc259957
def v363 : W := 0x3fc03f807f01c2ff12fe25fd57
def v364 : W := 0x3fc03f807f01c2ff12ee25fd57
def v365 : W := 0x3fc03f807f01c2ff12dc25fd57
def v366 : W := 0x3fc03f807f01c2ff12be257d56
def v367 : W := 0x3fc03f807f01c2ff12fe25dd57
def v368 : W := 0x3fc03f807f01c2ff12fe25b957
def v369 : W := 0x3ff83f80000002df7fb6000000
def v370 : W := 0xfc000007f80003d000000da0000
def v371 : W := 0x3ffe3f80000002df3ab6000000
def v372 : W := 0x3ff93f80000002df56b6000000
def v373 : W := 0xfffffc07ffffe3fefed01ff6ea8
def v374 : W := 0x100010002009800000000000000
def v375 : W := 0xc000c0018006020a0204040810
def v376 : W := 0x2cf06c00d80661974399073218a
def v377 : W := 0xdf0f9fff3ff9fe68bc66f8cde75
def v378 : W := 0xdf0f93ff3ff99e78bc46b8ede65
def v379 : W := 0xdf0f9fff27f99e78bc76f88d665
def v380 : W := 0x100c103820718268b462e885464
def v381 : W := 0x100c103820718268b442a8c5c64
def v382 : W := 0x10fc123824799c23a128c251956
def v383 : W := 0xfffffffffffffc23a92cd259b57
def v384 : W := 0x10fc123804701c23a128c251956
def v385 : W := 0x10fc023824701c23a128c251956
def v386 : W := 0x1c001c003801e00000000000000
def v387 : W := 0x1c0c103820718278b442a885464
def v388 : W := 0x1c03fc07f80fe2500ed01da02a8
def v389 : W := 0xfffc103ffff183fef442aff7c64
def v390 : W := 0x1c0c103838718268b442a8c5c64
def v391 : W := 0x1c0c1c3820718268b462e885464
def v392 : W := 0xfffffff8207183fdf7fbe885464
def v393 : W := 0x1c0c1c3838718278b472e8e5c64
def v394 : W := 0x3cfc7e38fc7ffe6bb56aead5d76
def v395 : W := 0x1c0c1c383871e2581452a8a546c
def v396 : W := 0x1c0c1c383871e278b472e8a546c
def v397 : W := 0x1c0c1c383871e278b462e8e5c74
def v398 : W := 0x1c0c1c383871e278b452a8e5c6c
def v399 : W := 0x1c0c1c383871e278b472e8e5c7c
def v400 : W := 0x1c0c1c383871e278b472e8e5c54
def v401 : W := 0x1c0c1c383871e278b472e8c5c74
def v402 : W := 0xe003e007c00e01800a801500280
def v403 : W := 0x1cfc1e383c71fc23a128c251956
def v404 : W := 0xfff3ffc7ff8fffd74fdd1fba3ab
def v405 : W := 0xeff3efc7df8e7da7ebad575ab93
def v406 : W := 0x20f00007fff0000200000ff6c00
def v407 : W := 0x1ffffff80000027df7fb6000000
def v408 : W := 0x1ffc0007fff0027ef0000ff6c00
def v409 : W := 0x20006000c00e000000000000000
def v410 : W := 0x20f00007fff0018640000ff6c00
def v411 : W := 0x20f3fff80000018547fb6000000
def v412 : W := 0x20f3fff80000000107fb6000000
def v413 : W := 0x2c006c00d806600000000000000
def v414 : W := 0x20fc6238c47e1c23a128c251956
def v415 : W := 0xd30f93f807f01e481446a00d445
def v416 : W := 0xd30c03ff27f01e481006a88d445
def v417 : W := 0x2c006c00d80fe1900a9015202a8
def v418 : W := 0x2c006c00f80fe00000000000000
def v419 : W := 0x2c006c00f807e19002900da00a8
def v420 : W := 0x2c006c07f80fe00008001da02a8
def v421 : W := 0x2c007c00d80fe19002900520088
def v422 : W := 0x2c007c00d80fe00000000000000
def v423 : W := 0x2c007c00d807e19006d005200a8
def v424 : W := 0x2c03fc00d80fe0000ed010002a8
def v425 : W := 0x2cf00000000001b4e0000000000
def v426 : W := 0x2c03fc07f80fe1900ed01da02a8
def v427 : W := 0xd30f93f800099e481c46b009265
def v428 : W := 0x2cf00007fff00022a0000ff6c00
def v429 : W := 0x2c006c00f80fe19002900520088
def v430 : W := 0xd30c000727f99e481804988d665
def v431 : W := 0x2cf06c00d80601b7e3b94772982
def v432 : W := 0x3cfc7e38fc7ffda7e3a9c7539d6
def v433 : W := 0x2cf06c00d80661b7e3b94752992
def v434 : W := 0x2cf06c00d80661b7e3a94772992
def v435 : W := 0x2cf06c00d80661b7e3b9477299a
def v436 : W := 0x2cf06c00d80661b7e3b94772912
def v437 : W := 0xd0039007200982400c401880220
def v438 : W := 0x2cf3fff800000021a7fb6000000
def v439 : W := 0x2cfc6e38dc767c23a128c251956
def v440 : W := 0xff0fffffffffffd81ed6bdad6ed
def v441 : W := 0x2ffffff8000001bdf7fb6000000
def v442 : W := 0x2ffc0007fff001bef0000ff6c00
def v443 : W := 0xfffc7c07fff7e3fef6d00ff6ca8
def v444 : W := 0x3c007c00f807e19002900520088
def v445 : W := 0x3c007c000000000000000000000
def v446 : W := 0x3c000000f800000000000000000
def v447 : W := 0x3c007c00f807e00000000000000
def v448 : W := 0x3c007c00f807e250045008a0028
def v449 : W := 0xc3ff83f80000002df12b6000000
def v450 : W := 0xc3fc000707f0002ef0000256c00
def v451 : W := 0xfffffff8f807e3fdf7fb6da00a8
def v452 : W := 0x3cfc1238fc799c22a0008251844
def v453 : W := 0x3cfc0238fc701c23a128c251956
def v454 : W := 0x3cfc7e3824799c21a128c001044
def v455 : W := 0x3cfc7e3804701c23a128c251956
def v456 : W := 0xc30f83ff07f81e481c46b88d665
def v457 : W := 0xc30f93ff07f99e481c46b88d665
def v458 : W := 0xc30f83ff27f99e481c46b88d665
def v459 : W := 0xc3f3e3c7078e1d874b8d171a383
def v460 : W := 0xc3f383c7c78e1d874b8d171a383
def v461 : W := 0xc3f383c707881d874b8d171a383
def v462 : W := 0xd3fc000727f003fef0000ff6c00
def v463 : W := 0xd30f83ff27f01e481c46b88d665
def v464 : W := 0xc3fffff8000003fdf7fb6000000
def v465 : W := 0xd30f93ff27f19e481c46b88d665
def v466 : W := 0xd30f93ff07f01e481c46b88d665
def v467 : W := 0xe3f383c7c7801d874b8d171a383
def v468 : W := 0xdfff9ff8000003fdf7fb6000000
def v469 : W := 0xd3ff93f8000003fdf7fb6000000
def v470 : W := 0xdffc00073ff003fef0000ff6c00
def v471 : W := 0xe3f3e3c707801d874b8d171a383
def v472 : W := 0xe3f3e3c7c7861d874b8d171a383
def v473 : W := 0xefffeff8000003fdf7fb6000000
def v474 : W := 0xe3fc0007c7f003fef0000ff6c00
def v475 : W := 0xeffc0007dff003fef0000ff6c00
def v476 : W := 0xe3ffe3f8000003fdf7fb6000000
def v477 : W := 0xfffc000707f003fef0000ff6c00
def v478 : W := 0xffff83f8000003fdf7fb6000000
def v479 : W := 0xfffffff8c00e03fdf7fb6000000
def v480 : W := 0xfffc6c07fff663fef0000ff6c00
def v481 : W := 0xfffffff8f80003fdf7fb6000000
def v482 : W := 0xfffc6007fffe03fef0000ff6c00
def v483 : W := 0xfffc7c07fff003fef0000ff6c00
def v484 : W := 0xeff3efc7df8e7d874b8d171a383
def v485 : W := 0xdf0f9fff3ff9fe481c46b88d665
def v486 : W := 0xfff3ffc7c78e1d874b8d171a383
def v487 : W := 0xd30fffff27fffe481c46b88d665
def v488 : W := 0xd30f93fffffffe481c46b88d665
def v489 : W := 0x3cfffe38fc7ffc23aff8d251bfe
def v490 : W := 0x3cfc7e38fc7ffdb3a3b8c7719de
def v491 : W := 0x3cfc7e3ffc7ffc23a928dff1bfe
def v492 : W := 0x3cfc7e38fc7ffe73a578caf197e
def v493 : W := 0xc30381c7038003dc5c463dae621
def v494 : W := 0xc30381c7038003cc5ec73d8e6a1
def v495 : W := 0xfcfffe3ffc7ffff3aff8dff1bfe
def v496 : W := 0xc30381c7038003dc5ed7388c621
def v497 : W := 0xfff3e3c7ff8e1d874b8d171a383
def v498 : W := 0xfffffff8d80663fdf7fb6000000
def v499 : W := 0xc3fc0007fff003fef0000ff6c00
def v500 : W := 0x3fc023804701c2ff128c251956
def v501 : W := 0x3c007c00f80fe000000008a0028
def v502 : W := 0xfcfffe38fc7ffff3a7f8c251956
def v503 : W := 0xfcfc7e3ffc7ffff3a128cff1956
def v504 : W := 0xfcfffe3ffc7ffe63ad68dad1b76
def v505 : W := 0xfcfffe3ffc7ffda3aba8d751bd6
def v506 : W := 0x3c007c00f80fe00000000520088
def v507 : W := 0x3c007c00f80fe19002900000000
def v508 : W := 0x3c007c00f80fe01000100020008
def v509 : W := 0x3c007c00f80fe00004500000028
def v510 : W := 0x3c007c00f80fe00002900000088
def v511 : W := 0x3c007c00f80fe000080010002a8
def v512 : W := 0x3c007c00f80fe19000000520000
def v513 : W := 0x3c007c00f80fe18002800500080
def v514 : W := 0xc3fc000707f0026ef0000ad6c00
def v515 : W := 0xc3f383c707801c07490d121a303
def v516 : W := 0xc3ff83f80000026df56b6000000
def v517 : W := 0xc30f83ff07f01c081806b00d645
def v518 : W := 0x3c007c00f80fe24004400880020
def v519 : W := 0xfff3ffc7ff8ffd974b9d173a38b
def v520 : W := 0xfffc7c07ffffe3fef2900ff6c88
def v521 : W := 0x3c007c00f80fe25004500000000
def v522 : W := 0x3c007c00f80fe250000008a0000
def v523 : W := 0xc3ff83f8000001adf3ab6000000
def v524 : W := 0xc3fc000707f001aef0000756c00
def v525 : W := 0x3c007c07f80fe00008001880220
def v526 : W := 0x3c007c00f80fe3d006d00da00a8
def v527 : W := 0x3c007c07f80fe00008001500280
def v528 : W := 0x3c007c07f80fe00000000da0000
def v529 : W := 0xfffffff8f80fe3fdf7fb6520088
def v530 : W := 0x3c03fc00f80fe1900ed015202a8
def v531 : W := 0x3c03fc00f80fe0000c401000220
def v532 : W := 0x3c007c07f80fe3d00ed01da02a8
def v533 : W := 0x3c007c07f80fe2500c501da02a8
def v534 : W := 0x3c007e00fc0ffc0000000000000
def v535 : W := 0x3c03fc00f80fe0000a801000280
def v536 : W := 0x3c03fc00f80fe00006d00000000
def v537 : W := 0x3c0c7c00fc7fe00000000000000
def v538 : W := 0x3c03fc00f80fe3d00ed01da02a8
def v539 : W := 0x3c03fc00f80fe2500ed018a02a8
def v540 : W := 0x3c03fc07f80fe0000ed01da02a8
def v541 : W := 0x3c0c7e38f80fe00000000000000
def v542 : W := 0x3cfc000000000020a0000000000
def v543 : W := 0x3cfc0007fff00022a0000ad4c00
def v544 : W := 0xfffc7e3ffffffe6bb128cad5d56
def v545 : W := 0xfffc7e3ffffffda7e128c753956
def v546 : W := 0x3cfc0007fff00022a0000752800
def v547 : W := 0x3cfc0007fff001b6e0000ff6c00
def v548 : W := 0x3cfc0007fff003fef0000ff6c00
def v549 : W := 0x3cfc0007fff0027ab0000ff6c00
def v550 : W := 0xfffffff8fc7ffda7e3a9c251956
def v551 : W := 0x3cfffff8fc7ffc23a7fbe251956
def v552 : W := 0x3cfc7c38fc7ffc23a128c251956
def v553 : W := 0xfffffff8fc7ffe6bb56ae251956
def v554 : W := 0x3cfc7e38f87ffc23a128c251956
def v555 : W := 0x3cfc7e3ffffffc23a128cff7d56
def v556 : W := 0x3c007c07f80fe1900a901da02a8
def v557 : W := 0x3cfffff800000279b7fb6000000
def v558 : W := 0x3cfffff800000021a3a94000000
def v559 : W := 0x3cfc7e38fc7ffc22a0008251844
def v560 : W := 0x3cfffff800000021a56a6000000
def v561 : W := 0x3cfffff8000001b5e7fb6000000
def v562 : W := 0x3ffffff80000002df7fb6000000
def v563 : W := 0x3ffc0007fff0002ef0000ff6c00
def v564 : W := 0x3cfffff8000003fdf7fb6000000
def v565 : W := 0xe3ffe3ffc7fe1d8f5b8fb71f7c7
def v566 : W := 0xd3ff93ff27f99e4f5d4fba9f767
def v567 : W := 0xf3fff3ff27f99fcd5fcfb88d665
def v568 : W := 0xf3ff93ffe7f99fce5c46bf9f665
def v569 : W := 0xf3fff3ffe7ff9e4b1d4eba9d767
def v570 : W := 0xf3fff3ffe7ff9d874b8d971b3c7
def v571 : W := 0xffffffffffffffdf5fdfbfbf7ef
def v572 : W := 0xc30f83ff27f99c081806b88d665
def v573 : W := 0xc30f93ff07f99c081c46b00d665
def v574 : W := 0xc3f383c707881c064804121a201
def v575 : W := 0xc3f383c707881c05490d1008201
def v576 : W := 0xc3f3e3c7078e1c074b8d121a383
def v577 : W := 0xc3f383c7c78e1c07490d171a383
def v578 : W := 0xc3fc023f07f01ffff128cff7d56
def v579 : W := 0xc3ff83ff07f01e6bbd6efaddf77
def v580 : W := 0xc3ff83ff07f01da7ebadd75bbd7
def v581 : W := 0xc3ff83f804701ffff7fbe251956
def v582 : W := 0xc3ff83ff07f81c23a92cd259b57
def v583 : W := 0x3cfc7e38fc7ffc21a128c001044
def v584 : W := 0xd30393c727899e400c441888221
def v585 : W := 0xd3ff93ff27f99e6efc46badfe65
def v586 : W := 0xffff93fffff99e6abc46badde65
def v587 : W := 0xd30f83ff27f81e481806b88d645
def v588 : W := 0xd30f83c727f81e481804188c601
def v589 : W := 0xd30f900727f982481c401884620
def v590 : W := 0xd3ff93ff27f99e6dfd6ff88d665
def v591 : W := 0xd30f93ff27f81e481c46388c601
def v592 : W := 0xd30f93ff200982481c423880220
def v593 : W := 0xd30f93ff07881e481c463008201
def v594 : W := 0xd30f93ff07f81e481c46b00d645
def v595 : W := 0xd30f93ff27f01e481446a88d445
def v596 : W := 0xd30f93ff27f99c000c46b009265
def v597 : W := 0xd30f93ff27f99c000804988d665
def v598 : W := 0xd30f93ff27f99e481442a885444
def v599 : W := 0xd30f93ff27f99e400c449889265
def v600 : W := 0xd30f93ff27f99c081806b00d645
def v601 : W := 0xd30f93ff27f99e481c46b009245
def v602 : W := 0xd30f93ff27f99e481804988d645
def v603 : W := 0xffffffff27f99e69bd6ef88d665
def v604 : W := 0xd3ff93f80000024d554b2000000
def v605 : W := 0xd3fc000727f0026cf0000884400
def v606 : W := 0xd3fc000727f0024e50000a96400
def v607 : W := 0xd30fffff27f0024917fb6884400
def v608 : W := 0xd3fc023f27f01e6bb128cad5d56
def v609 : W := 0xd3fc0007fff0026ef0000ff6c00
def v610 : W := 0xd3ff93f80000026cf4422000000
def v611 : W := 0xd3fffff80000026df7fb6000000
def v612 : W := 0xd3ff93f804701e6bb56ae251956
def v613 : W := 0xdffc00073ff0027ef0000af6c00
def v614 : W := 0xffff83c7fff81ffef8041ffee01
def v615 : W := 0xe3f000000000018440000000000
def v616 : W := 0xe303e3c7c78e1d800a841508281
def v617 : W := 0xe3f3e3c7fffe1d874b8d1ffef83
def v618 : W := 0xf3ffe3c7e7fe1fcf5b8d1f9e783
def v619 : W := 0xe3ffe3c7c7fe1daffb8d175ef83
def v620 : W := 0xe3f00007c7f0018640000756c00
def v621 : W := 0xffffe3c7fffe1da7eb8d175ab83
def v622 : W := 0xe3f00007fff0018640000752800
def v623 : W := 0xe3f00007e7f0018640000f96400
def v624 : W := 0xe3f381c7c78e1d864a85171a383
def v625 : W := 0xe3f00007fff003de50000ff6c00
def v626 : W := 0xe3f383c7c7881c0208041218201
def v627 : W := 0xdfff9ff80000027df57b6000000
def v628 : W := 0xd30f93fffff0024a14422ff6c00
def v629 : W := 0xffffffff07881ffdffff7008201
def v630 : W := 0xe3f383c7c7881d87490d171a303
def v631 : W := 0xe3f383c7c7881d864a85171a281
def v632 : W := 0xe3f3e1c7c78e1d874b8d171a383
def v633 : W := 0xe3f383c7c78e1d864804171a383
def v634 : W := 0xe3f3ffffc78e1d874fff771a383
def v635 : W := 0xf3fff3ffc78e1fcf5fcf371a383
def v636 : W := 0xe3ffe3ffc78e1daffbaf771a383
def v637 : W := 0xffffffffc78e1da7ebad571a383
def v638 : W := 0xe3f3e3c7038e1d854b8d150a383
def v639 : W := 0xe3f3e3c707881c01090c1008201
def v640 : W := 0xe3f3e3c707881d874b8d121a303
def v641 : W := 0xe3f3e3c707881d854b8d150a281
def v642 : W := 0xe3f3e3c7c38e1d874b8d171a383
def v643 : W := 0xe3f3e3c7078e1d854b8d1008383
def v644 : W := 0xe3f3e3c7c78e1d8743890712102
def v645 : W := 0xe3f3e3c7c78e1c03090c171a383
def v646 : W := 0xe3f3e3c7c7881d874b8d171a201
def v647 : W := 0xe3f3e3c7c78e1d830b8c1718383
def v648 : W := 0xe3f3e3c7c78e1c07490d121a303
def v649 : W := 0xe3f3e3c7c78e1c030b8d1218383
def v650 : W := 0xe3f3e3c7c78e1d864a84171a281
def v651 : W := 0xe3f3e3c7c78e1d854b8d1508281
def v652 : W := 0xe3f3fff8000003dd57fb6000000
def v653 : W := 0xe3f3f3f80000018547cb2000000
def v654 : W := 0xe3f3e3c7c78e1d874b8d1218303
def v655 : W := 0xe3f3e3c7c78e1d87490c171a303
def v656 : W := 0xe3f3e3f80000018543ab6000000
def v657 : W := 0xe3f3fff80000018543a94000000
def v658 : W := 0xe3fc0007c7f0018e50000716400
def v659 : W := 0xe3f3e3c7c7801d87438d071a103
def v660 : W := 0xeff00007fff003fef0000ff6c00
def v661 : W := 0xe3fffff8000001adf7fb6000000
def v662 : W := 0xe3ffe3f80000018d538b2000000
def v663 : W := 0xe3fc0007fff001aef0000ff6c00
def v664 : W := 0xec03fc07d80fe1900ed015202a8
def v665 : W := 0xec03ec07f80fe3d00ed01da02a8
def v666 : W := 0xec03ec07f80fe1900a901da02a8
def v667 : W := 0xeff00007fff001b6e0000ff6c00
def v668 : W := 0xec03fc07d80fe3d00ed01da02a8
def v669 : W := 0xf3fc000727f003cc50000884400
def v670 : W := 0xeff3fff8000003fdf7fb6000000
def v671 : W := 0xeff3fff8000001b5e7fb6000000
def v672 : W := 0xeffc0007dff001bef0000776c00
def v673 : W := 0xefffeff8000001bdf3bb6000000
def v674 : W := 0xf3fc0007e7f0024a10000a94400
def v675 : W := 0xf3fc0007e7f0018640000712000
def v676 : W := 0xf3fc0007e7f003de50000fb6400
def v677 : W := 0xfc006c07f80663d002900da0088
def v678 : W := 0xf3fff3f8000003edf7eb6000000
def v679 : W := 0xf3fff3f800000249154a2000000
def v680 : W := 0xf3ff93f8000003cc54422000000
def v681 : W := 0xf3fc0007fff003ce50000ff6c00
def v682 : W := 0xf3fff3f80000018543890000000
def v683 : W := 0xf3fff3f8000003dd57db2000000
def v684 : W := 0xf3fffff8000003cd57fb6000000
def v685 : W := 0xfc001c07f801e3d004500da0028
def v686 : W := 0xfc007c07f807e3d006d00da00a8
def v687 : W := 0xfc007c00f80fe3d000000000000
def v688 : W := 0xfc006c07f80fe3d00a901da02a8
def v689 : W := 0xfc007c07f80fe24000000880000
def v690 : W := 0xfc007c07f80fe18000000500000
def v691 : W := 0xfffffffff80fe3fdf7fb6da0000
def v692 : W := 0xfc007c07f80fe3d004500da0028
def v693 : W := 0xfc007c07f80fe3d002900da0088
def v694 : W := 0xf3fc0007e7f003eef0000fd6c00
def v695 : W := 0xfffffc07ffffe3fef6d00ff6c00
def v696 : W := 0xfc03fc00f807e3d006d00da00a8
def v697 : W := 0xfc03fc003801e3d006d008a0028
def v698 : W := 0xfc03fc00d80fe3d00ed015202a8
def v699 : W := 0xfc03fc00d80663d006d00520088
def v700 : W := 0xfc03fc00f80fe24004400000000
def v701 : W := 0xfc03fc00f80fe18002800000000
def v702 : W := 0xfc03fc07f80fe00008001000200
def v703 : W := 0xfc03fc07f80003d006d00da0000
def v704 : W := 0xfc03fc00f80fe3d006d008a0028
def v705 : W := 0xfc03fc00f80fe3d006d00520088
def v706 : W := 0xfc03fc00f80fe3d00ed010002a8
def v707 : W := 0xfc03fc07f807e3d00ed01da02a8
def v708 : W := 0xfc03fc07f80fe1800ed015002a8
def v709 : W := 0xfc03fc07f80fe1800a801da02a8
def v710 : W := 0xfcf00007fff003f6e0000ff6c00
def v711 : W := 0xfc03fc07f80fe3c00ec01d802a0
def v712 : W := 0xfc03fc07f80fe2400c401da02a8
def v713 : W := 0xfc03fc07f80fe2500c5018a0228
def v714 : W := 0xfc03fc07f80fe2400ed018802a8
def v715 : W := 0xfc03fc07f80fe3d00c401da0220
def v716 : W := 0xfc03fc07f80fe3d00a801da0280
def v717 : W := 0xfc03fc07f80fe3d006d00da0000
def v718 : W := 0xfc03fc07f80fe3d00ed01880220
def v719 : W := 0xfc03fc07f80fe3d00ed01500280
def v720 : W := 0xfff00007fff003d640000ff6c00
def v721 : W := 0xfcfc0007fff003f2a0000ff6c00
def v722 : W := 0xfcf3fff8000003f5e7fb6000000
def v723 : W := 0xfcfffff8000003f1a7fb6000000
def v724 : W := 0xfff3fff8000003d547fb6000000
def v725 : W := 0xfffc0007038003fcf0000da6400
def v726 : W := 0xfffc0000387003fcf00008e4c00
def v727 : W := 0xfffc000727f00268b0000884400
def v728 : W := 0xfc03fc07f80fe1900a901520288
def v729 : W := 0xfffc00073ff003fcf00008e4c00
def v730 : W := 0xfffc000727f003fef0000ad6c00
def v731 : W := 0xfffc000727f003fcf0000da6400
def v732 : W := 0xfffc00073bf003fcf0000de6c00
def v733 : W := 0xfffc000727f99ffcf804988d665
def v734 : W := 0xfffc0007f80003fcf0000da0000
def v735 : W := 0xfffc0007e7f003fef0000f96400
def v736 : W := 0xfffc0007c7f003fef0000756c00
def v737 : W := 0xfffc0007fff00022a0000250800
def v738 : W := 0xfffc0007fbf003fef0000ff6c00
def v739 : W := 0xfffc0007fff0026ab0000ff6c00
def v740 : W := 0xfffc0007fff001b6e0000772800
def v741 : W := 0xfffc0007fff001a6e0000ff6c00
def v742 : W := 0xfffc0007fff001aef0000756c00
def v743 : W := 0xfffc0007fff003de50000fb6400
def v744 : W := 0xfffc0007fff0027ab0000af4c00
def v745 : W := 0xfffc0007fff0026ef0000ad6c00
def v746 : W := 0xfffc0007fff003f6e0000ff2800
def v747 : W := 0xfffc0007fff003eef0000fd6c00
def v748 : W := 0xfffffdf8000003fdf7fb6000000
def v749 : W := 0xffff93f8000003fcf6d32000000
def v750 : W := 0xfffc0007fff003fef0000752800
def v751 : W := 0xfffc0007fff003fcf0000da4400
def v752 : W := 0xfffc0007fff003fef0000ad4c00
def v753 : W := 0xffff93f800000268b4422000000
def v754 : W := 0xffff9ff8000003fcf4726000000
def v755 : W := 0xffff9df8000003fcf6f36000000
def v756 : W := 0xffff93f8000003fdf56b6000000
def v757 : W := 0xfffff3f8000003fdf7cb2000000
def v758 : W := 0xffffe3f8000003fdf3ab6000000
def v759 : W := 0xfffffff800000269b7fb6000000
def v760 : W := 0xfffffff8000001adf3ab6000000
def v761 : W := 0xfffffff800000021a1284000000
def v762 : W := 0xfffffff8000001a5e7fb6000000
def v763 : W := 0xfffffff8000001b5e3b94000000
def v764 : W := 0xfffffff8000003dd57db2000000
def v765 : W := 0xfffffff800000279b57a6000000
def v766 : W := 0xfffffff80000026df56b6000000
def v767 : W := 0xfffffff8000003f5e7f94000000
def v768 : W := 0xfffffff8000003edf7eb6000000
def v769 : W := 0xfffc0007fff003fab0000ff4c00
def v770 : W := 0xfffffff8000663fdf7fb6000088
def v771 : W := 0xfffffff8000003fdf7fb6522000
def v772 : W := 0xfffffff8000003fdf3a94000000
def v773 : W := 0xfffffff8000003fcf6d22000000
def v774 : W := 0xfffffff8000003fdf56a6000000
def v775 : W := 0xfffffff8000003fdf7fb6520088
def v776 : W := 0xfffffff8000003fdf7fb6502080
def v777 : W := 0xfffffff8000003fdf7fb68a4400
def v778 : W := 0xfffffff8000003fdf7fb68a0028
def v779 : W := 0xfffffff8000003fdf7fb6884420
def v780 : W := 0xfffffff8000603fdf7fb6000182
def v781 : W := 0xfffffff80001e3fdf7fb6000028
def v782 : W := 0xfffffff807f003fdf7fb6004400
def v783 : W := 0xfffffff8007003fdf7fb6044c00
def v784 : W := 0xfffffff8000e1ffdf7fb6000102
def v785 : W := 0xfffffff8000663fdf7fb6000112
def v786 : W := 0xfffffff804081ffdf7fb6000000
def v787 : W := 0xfffffff8038003fdf7fb6006400
def v788 : W := 0xfffffff8180063fdf7fb6040810
def v789 : W := 0xfffffff8180063fdf7fb6020008
def v790 : W := 0xfffffff8180003fdf7fb6060800
def v791 : W := 0xfffffff8200183fdf7fb6880020
def v792 : W := 0xfffffff83871e3fdf7fb68e4c28
def v793 : W := 0xfffffff8380003fdf7fb68a0000
def v794 : W := 0xfffffff8247003fdf7fb6000000
def v795 : W := 0xfffffff8387003fdf7fb6040800
def v796 : W := 0xfffffff8d80003fdf7fb6520000
def v797 : W := 0xfffffff8c00603fdf7fb6500080
def v798 : W := 0xffffffff038003fdf7fb6884400
def v799 : W := 0xffffffff038003fdf7fb6502000
def v800 : W := 0xffffffff000003fdf7fb6da0000
def v801 : W := 0xffffffff200003fdf7fb6880000
def v802 : W := 0xffffffff078003fdf7fb6000000
def v803 : W := 0xffffffff27f003fdf7fb6da6400
def v804 : W := 0xfffffff8207003fdf7fb6884400
def v805 : W := 0xfffc0007fff003fef4422ff6c20
def v806 : W := 0xfffffffff87003fdf7fb6de4c00
def v807 : W := 0xfffffffff801e3fdf7fb6da0028
def v808 : W := 0xffffffffc00003fdf7fb6500000
def v809 : W := 0xffffffff3ff003fdf7fb68e4c00
def v810 : W := 0xfffffffff80663fdf7fb6da0088
def v811 : W := 0xfffc0007fff003fef2810ff6c80
def v812 : W := 0xfffffffffff003fdf7fb6da4400
def v813 : W := 0xfffc0007fff003fef2910ff6c00
def v814 : W := 0xfffc0007fff003fef2900ff6c88
def v815 : W := 0xfffc0007fffe1ffef0000ff6d02
def v816 : W := 0xfffc0007fff603fef0000ff6d82
def v817 : W := 0xfffc0007fff003fef4522ff6c00
def v818 : W := 0xfffc0007fff003fef4500ff6c28
def v819 : W := 0xfffc0007fff1e3fef0000ff6c28
def v820 : W := 0xfffc0007fff663fef0000ff6d12
def v821 : W := 0xfffc0007fff663fef0000ff6c88
def v822 : W := 0xfffc01c7fff003fef0032ff6c00
def v823 : W := 0xfffc003ffff003fef0226ff6c00
def v824 : W := 0xfffc03fffff003fef0022ff6c00
def v825 : W := 0xfffc0207fff81ffef0000ff6c00
def v826 : W := 0xfffc1c07fff003fef4500ff6c00
def v827 : W := 0xfffc0c07fff063fef0204ff6c10
def v828 : W := 0xfffc0c07fff063fef0100ff6c08
def v829 : W := 0xfffc1007fff183fef4400ff6c20
def v830 : W := 0xfffc123ffff003fef0000ff6c00
def v831 : W := 0xfffc103ffff003fef4422ff6c00
def v832 : W := 0xfffc1c3ffff003fef0204ff6c00
def v833 : W := 0xfffc1c38000003fcf4726000000
def v834 : W := 0xfffc6007fff603fef2800ff6c80
def v835 : W := 0xfffc1c3ffff1e3fef4726ff6c28
def v836 : W := 0xfffc6c07fff003fef2900ff6c00
def v837 : W := 0xfffc0c07fff003fef0304ff6c00
def v838 : W := 0xffffffff3bf003fdf7fb6de6c00
def v839 : W := 0xfffffff8000003f9b7fa6000000
def v840 : W := 0xffff81c7fff003fef2810ff6c00
def v841 : W := 0xffff8007fff003fef6d00ff6c00
def v842 : W := 0xffff81c0000003fcf6d32000000
def v843 : W := 0xffff81c7fff003fef4422ff6c00
def v844 : W := 0xffff9007fff003fef4400ff6c00
def v845 : W := 0xffff83c7fff003fef0000ff6c00
def v846 : W := 0xffff93f800099ffcfc46b009265
def v847 : W := 0xffff9ffffff003fef4726ff6c00
def v848 : W := 0xffff93fffff003fef6d32ff6c00
def v849 : W := 0xffff9dfffff003fef6f36ff6c00
def v850 : W := 0xfffffc07f80fe3fcfed01da02a8
def v851 : W := 0xfffffc00000003fcf6d00000000
def v852 : W := 0xffffe007fff003fef2800ff6c00
def v853 : W := 0xfc03fc07f80fe3d81ed23da02a8
def v854 : W := 0xfffffc07fff663fef6d00ff6c88
def v855 : W := 0xfffffc3ffff003fef6f26ff6c00
def v856 : W := 0xfc03fc07f80fe3d44ed11da02a8
def v857 : W := 0xfc03fc07f80fe3d44ed01da22a8
def v858 : W := 0xfffffffffff003fef6d22ff6c00
def v859 : W := 0xfc03fc07f80fe3d81ed01da46a8
def v860 : W := 0xfc03fc07f80fe3d44ed11da22a8
def v861 : W := 0xfc03fdc7f80fe3d00ed33da02a8
def v862 : W := 0xfc03fc07fb8fe3d00ed41dac6a9
def v863 : W := 0xfc03fc07fb8fe3d00ed01da66a8
def v864 : W := 0xfc03fc07f80fe3d81ed23da46a8
def v865 : W := 0xfc03fc07fb8fe3d00ed41daa2a9
def v866 : W := 0xfc03fc07ffffe3d00ed01da46a8
def v867 : W := 0xfc03fc07ff8fffd00ed41da82a9
def v868 : W := 0xfc03fe07fc0fffd00ed01da02a8
def v869 : W := 0xfc03fdc7f80fe3d00ed63da82a9
def v870 : W := 0xfc03fdc7f80fe3d00ed51da82a9
def v871 : W := 0xfc03fffff80fe3d00ed23da02a8
def v872 : W := 0xfc03ffc7f80fffd00ed41da82a9
def v873 : W := 0xfffffc07fff1e3fef6d00ff6c28
def v874 : W := 0xff03fdc0f80fe3dc56d32000000
def v875 : W := 0xff03fc07fb8fe3d44ed01da22a8
def v876 : W := 0xfc0ffc3ff80fe3d81ed23da02a8
def v877 : W := 0xfc0ffc07fc7fe3d00ed01da02a8
def v878 : W := 0xfc0ffe3ff80fe3d00ed01da02a8
def v879 : W := 0xff03fc07f80fe3dc5ed01da02a8
def v880 : W := 0xff007c07fb8fe3dc50000da6400
def v881 : W := 0xff03fc07fb8fe3d81ed01da46a8
def v882 : W := 0xff03fc07ff8fe3d00ed01da02a8
def v883 : W := 0xff03fdc7fb8fe3d00ed41da82a9
def v884 : W := 0xff03fdc7f80fe3d81ed23da02a8
def v885 : W := 0xff03fdc7f80fe3d44ed11da02a8
def v886 : W := 0xff03fdc7fb8fe2481c46388c621
def v887 : W := 0xff03fdc7fb8fe1844a85150a281
def v888 : W := 0xff03fdc7fb8fe3dc5ed33da66a8
def v889 : W := 0xff03fdc7fb8fe3dc5ed63dae6a9
def v890 : W := 0xff03fdc7fb8fe3dc5ed51dae6a9
def v891 : W := 0xff0ffc07ffffe3dc5ed01da66a8
def v892 : W := 0xff03ffc7ff8fffd81ed63dac6a9
def v893 : W := 0xff03fdc7fb8fe3dc5ed73dae6a9
def v894 : W := 0xff03fdc7fb8fe3dc5ed73dac6a9
def v895 : W := 0xff03ffc7f80fe3d00ed01da02a8
def v896 : W := 0xff03ffc7ff8fffd44ed51daa2a9
def v897 : W := 0xff0ffc07f80fe3d81ed01da02a8
def v898 : W := 0xff0c0007fff003d810000da4400
def v899 : W := 0xff0ffff8000003d816d22000000
def v900 : W := 0xff0fffc7ffffffd81ed41dac6a9
def v901 : W := 0xff0ffdc7ffffe3d81ed63dac6a9
def v902 : W := 0xff0fffffff8fffd81ed63da82a9
def v903 : W := 0xff0ffffffb8fe3d81ed63dac6a9
def v904 : W := 0xff0ffffff80fe3dc5ed33da02a8
def v905 : W := 0xff0fffffffffe3d81ed23da46a8
def v906 : W := 0xff03fdc7fb8fe3dc5ed73daa2a9
def v907 : W := 0xfc0ffc07f87fe3d81ed01da46a8
def v908 : W := 0xe3f3e3c7c78e1d974b9d171a383
def v909 : W := 0xe3f3e3c7c78e1d974b8d173a383
def v910 : W := 0xe3f3e3c7df8e1d874b8d177ab83
def v911 : W := 0xe3f3e3c7c78ffd874b8d171a3ab
def v912 : W := 0xe3f3e3c7c78e1d974b9d173a38b
def v913 : W := 0xe3f3e3c7df8e7d874b8d175ab93
def v914 : W := 0xe3f3e3c7df8e7d874b8d173a38b
def v915 : W := 0xec03ec07d80e61900a901520288
def v916 : W := 0xe3f3efc7c78e7d874bad571a393
def v917 : W := 0xe3f3efc7c78e1d874bbd571a383
def v918 : W := 0xe3f3e3c7fffe1d874b8d175ab83
def v919 : W := 0xe3f3efc7c78e7d874b9d171a38b
def v920 : W := 0xe3f3ffffc78e1d874bad571a383
def v921 : W := 0xeff3efc7c78e1d974b9d171a383
def v922 : W := 0xeff3e3c7df8e1d974b8d173a383
def v923 : W := 0xf3ffe3c7e7fe1d874b8d171a383
def v924 : W := 0xf3fff3ffc78e1d874b8d171a383
def v925 : W := 0xd30f9fff27f9fe481c56b88d66d
def v926 : W := 0xd30f93ff27fffe481c46b88d6ed
def v927 : W := 0xd30f93ff27f99e581c56b88d665
def v928 : W := 0xd30f93ff27f99e581c46b8ad665
def v929 : W := 0xd30f93ff27f99e581c56b8ad66d
def v930 : W := 0xd30f93ff3ff9fe481c46b8ad66d
def v931 : W := 0xdf0f93ff3ff99e581c46b8ad665
def v932 : W := 0xdc039c073809e2500c5018a0228
def v933 : W := 0xdf0f9fff27f99e581c56b88d665
def v934 : W := 0xc30381c7038003dc5ed73dae6a9
def v935 : W := 0xc30381c7038003dc5ed73dac6a9
def v936 : W := 0xc30381c7038003dc5ed63dae6a9
def v937 : W := 0xfffffff8fc7ffc23a128c251956
def v938 : W := 0xfffc7e3ffffffc23a128c251956
def v939 : W := 0xfc007c07f80fe3d008001da02a8
def v940 : W := 0x25814522000000
def v941 : W := 0x19440000522000
def v942 : W := 0x0
def v943 : W := 0x19002900520088
def v944 : W := 0x18442810502080
def v945 : W := 0x250045008a0028
def v946 : W := 0x24814422884420
def v947 : W := 0x19442910000000
def v948 : W := 0x258100008a4400
def v949 : W := 0xfe000080010002a8
def v950 : W := 0xe1c0008041008383
def v951 : W := 0xffc0000008001156
def v952 : W := 0x7f0000200000256c00
def v953 : W := 0x7801c020004021a103
def v954 : W := 0x7f01c000004800d445
def v955 : W := 0xc40e1c0200000210102
def v956 : W := 0x38700000000008e4c00
def v957 : W := 0x3801e000000008a0028
def v958 : W := 0x24799c0000008001044
def v959 : W := 0xc006000200000712182
def v960 : W := 0x3871e00000008041854
def v961 : W := 0xd806600200000250912
def v962 : W := 0xd806600000000520088
def v963 : W := 0xd800000200000772800
def v964 : W := 0xfc70000200000250800
def v965 : W := 0x72009800008001880220
def v966 : W := 0x70000000008001da02a8
def v967 : W := 0x7038000000804188c621
def v968 : W := 0x7038000000804150a281
def v969 : W := 0x70380000000000da6400
def v970 : W := 0x707881c0008041008201
def v971 : W := 0x727f0000000000884400
def v972 : W := 0x7c780000200000712000
def v973 : W := 0x7c00e000008001500280
def v974 : W := 0x7f800000000000da0000
def v975 : W := 0x7ff8ffc0208041fba3ab
def v976 : W := 0x7fc7ffc0208009ff1bfe
def v977 : W := 0x7fffe1c0208041ffef83
def v978 : W := 0x7ffffe00208001ff6ea8
def v979 : W := 0x6c000000000103b94000000
def v980 : W := 0x3c000001c01010d0008103
def v981 : W := 0x7fffffc0200008ff7d56
def v982 : W := 0x20004081c0000000000000
def v983 : W := 0x1c000001e00004500000028
def v984 : W := 0x3f800001c000006a009045
def v985 : W := 0x3f800000001012b6000000
def v986 : W := 0x123800099c0000008001044
def v987 : W := 0x60000006000103890000182
def v988 : W := 0x1c380001e0000020c001054
def v989 : W := 0x1c380000000004726000000
def v990 : W := 0x6200000e1c0101080000102
def v991 : W := 0x7e380000000101284000000
def v992 : W := 0x6c000006600101284000112
def v993 : W := 0x6c000006600002900000088
def v994 : W := 0x7fffffc0008049dad6ed
def v995 : W := 0x393f80000000004422000000
def v996 : W := 0x381c0000000000c463008221
def v997 : W := 0x381c0000000000a851008281
def v998 : W := 0x381c00000000006d32000000
def v999 : W := 0x39000000980000c401000220
def v1000 : W := 0x383c000081c0008041008201
def v1001 : W := 0x3e3c00000000103890000000
def v1002 : W := 0x3e000000e00000a801000280
def v1003 : W := 0x393ff27f99c000c46b88d665
def v1004 : W := 0x3fc07f80fe0000ed01da02a8
def v1005 : W := 0x3ffc0000ffc010fdd10083ab
def v1006 : W := 0x3fe38000ffc010ff8d0013fe
def v1007 : W := 0x3fff8000ffc000ed6b0092ed
def v1008 : W := 0x3fff8000e1c010fff7008383
def v1009 : W := 0x3fff8000fe0010ffb70002a8
def v1010 : W := 0x3fff8000ffc0107fbe001156
def v1011 : W := 0xc000000700028b0000044c00
def v1012 : W := 0xc003800000028b0226000000
def v1013 : W := 0x3fc000000000006d00000000
def v1014 : W := 0xf000000000000741090212102
def v1015 : W := 0xf0000000000026e0000252800
def v1016 : W := 0xf0000000000025e1294000000
def v1017 : W := 0xc0038007000081002a005444
def v1018 : W := 0x38000000000000ed010002a8
def v1019 : W := 0x3f000000780000640000212000
def v1020 : W := 0x30c000007f0000810000004400
def v1021 : W := 0x30001c0038000044005000a001
def v1022 : W := 0x30001c00000000c50032000000
def v1023 : W := 0x30000000380000c50000006400
def v1024 : W := 0x30003c007801c0000040008001
def v1025 : W := 0x30001c0038000081006200c401
def v1026 : W := 0x30c03f80000000810022000000
def v1027 : W := 0x30c03ff27f99c081806b88d665
def v1028 : W := 0x30f93f807f99c081c46b00d665
def v1029 : W := 0x3f003c00000000541090000000
def v1030 : W := 0x3f3e3c0078e1c074b8d121a383
def v1031 : W := 0x3f003c7c78e1c07490d171a383
def v1032 : W := 0x3fc03c007f01c2ff10d025ed03
def v1033 : W := 0x3fc03f807f0002ff12b6256c00
def v1034 : W := 0x3fc03f807801c2ff12f621a103
def v1035 : W := 0x3fc03f807f01c2ef006a25fc45
def v1036 : W := 0x3fc03f807f01c2df12fe00d445
def v1037 : W := 0xc000c001800601000100020008
def v1038 : W := 0xc000c0000000030a0304000000
def v1039 : W := 0xc00000018000030a0000060800
def v1040 : W := 0x100c103f27f99e481c46b88d665
def v1041 : W := 0x100c10382071800000008001044
def v1042 : W := 0x100c00002070024810000884400
def v1043 : W := 0x100c10380000024814422000000
def v1044 : W := 0x100c00002470000000000000000
def v1045 : W := 0x100c12380000000000000000000
def v1046 : W := 0x100f93f820799e481c46b88d665
def v1047 : W := 0x100c123f27f99c000804988d665
def v1048 : W := 0x100c1238fc7ffc0200008251956
def v1049 : W := 0x100c123824799e481442a885464
def v1050 : W := 0x100c7e38247ffc010128c001156
def v1051 : W := 0x130c13f827f19e481446a88d465
def v1052 : W := 0x100f93f824799c000c46b009265
def v1053 : W := 0x130c13f827f99c081006a00d445
def v1054 : W := 0x1c001c000000025004500000000
def v1055 : W := 0x1c0c000038700020a0000040800
def v1056 : W := 0x1c0c000000000278b0000000000
def v1057 : W := 0x1c0c1c3800000020a0204000000
def v1058 : W := 0x1c00000038000250000008a0000
def v1059 : W := 0x100010002001824004400880020
def v1060 : W := 0x1c0c7e38387ffc21a128c041956
def v1061 : W := 0x1c0c1c383871e270a470c8e187c
def v1062 : W := 0x1c0c1c38fc7ffc22a020c251956
def v1063 : W := 0x1c0c1c383871e278b472e041854
def v1064 : W := 0x1c0c1c383871e278b020c8e5c54
def v1065 : W := 0x1c0c1e383c79fc20a020c041854
def v1066 : W := 0x20f060000000018543890000000
def v1067 : W := 0x20006000c006018002800500080
def v1068 : W := 0x1ffc00003ff0027ef0000af6c00
def v1069 : W := 0x1ffc1ff80000027df57b6000000
def v1070 : W := 0x20f00000c000018640000712000
def v1071 : W := 0x20f00000c400000200000210000
def v1072 : W := 0x20f06000c006000301080210102
def v1073 : W := 0x20f06007c78e1d874b8d171a383
def v1074 : W := 0x20f062000000000101080000000
def v1075 : W := 0x20f3e3c0c00e1d874b8d171a383
def v1076 : W := 0x20f06207c78e1c03090c171a383
def v1077 : W := 0x20f06200fc7ffc0301088251956
def v1078 : W := 0x20f06200c40e1d8743890712182
def v1079 : W := 0x20f07e38c40ffc030128c211156
def v1080 : W := 0x2c000000d800019000000520000
def v1081 : W := 0x23f063c0c7861d87438d071a183
def v1082 : W := 0x20f3e3c0c40e1c030b8d1218383
def v1083 : W := 0x23f063c0c78e1c07410d021a103
def v1084 : W := 0x2c006c000000019002900000000
def v1085 : W := 0x2cf00000d8000022a0000250800
def v1086 : W := 0x2cf06c0000000021a1284000000
def v1087 : W := 0x2cf06000d80601b7e3890772982
def v1088 : W := 0x2cf06c00d80001b7e3b94772800
def v1089 : W := 0x2cf06c00c00601b7e3b94712182
def v1090 : W := 0x2cf06c00d80661b7e1284772912
def v1091 : W := 0x2cf06c00d80661b3a3b8477099a
def v1092 : W := 0x2cf06e00dc0e7c23a1284250912
def v1093 : W := 0x2cf06c00fc7ffc23a128c251956
def v1094 : W := 0x2cf06c00d80661b7e3b94250912
def v1095 : W := 0x2cf07e38d80ffc23a128c251956
def v1096 : W := 0x2ffc0000dff001bef0000776c00
def v1097 : W := 0x2ffc6ff8000001bdf3bb6000000
def v1098 : W := 0x3cfc0000f87003fef0000ff6c00
def v1099 : W := 0x3cfc0000fc7001b6e0000772800
def v1100 : W := 0x3cfc0000fc7ffc22a0008251956
def v1101 : W := 0x3cfc0000fc70027ab0000af4c00
def v1102 : W := 0x3cfc6c00fc766023a1284250912
def v1103 : W := 0x3cfc1c38fc71e022a020c251854
def v1104 : W := 0x3cfc6200fc7e1c23a1080250902
def v1105 : W := 0x3cfc7c38f877e023a128c251956
def v1106 : W := 0x3cfc7c38000003fdf7fb6000000
def v1107 : W := 0x3cfc7e3800000279b57a6000000
def v1108 : W := 0x3cfc7e38000001b5e3b94000000
def v1109 : W := 0x3cfc7e38000ffc21a128c001156
def v1110 : W := 0x3cfc7e38fc7ffdb7e3b9c251956
def v1111 : W := 0x3cfc7e38fc700023a1284250800
def v1112 : W := 0x3cfc7e38c40e1c23a1284210102
def v1113 : W := 0x3cfc7e383871e021a128c041854
def v1114 : W := 0x3cfc7e38d8066023a1284250912
def v1115 : W := 0x3cfc7e38fc7ffdb7e128c773956
def v1116 : W := 0x3cfc7e38fc7ffe7bb128caf5d56
def v1117 : W := 0x3cfc7e38fc7ffe7bb57ae251956
def v1118 : W := 0x3ffc7ff80000002df12b6000000
def v1119 : W := 0x3ffc0000fff0002ef0000256c00
def v1120 : W := 0xc0038007000002400c401880220
def v1121 : W := 0xc0038000000003d006d00000000
def v1122 : W := 0xc0000007000003d000000da0000
def v1123 : W := 0xc0038007000001800a801500280
def v1124 : W := 0xc0038007f80fe3d00ed01da02a8
def v1125 : W := 0xc00380070008000008001000200
def v1126 : W := 0xc003fc07000fe3d00ed01da02a8
def v1127 : W := 0xc30381c00000024814422000000
def v1128 : W := 0xc30000070380024810000884400
def v1129 : W := 0xc30000070380018440000502000
def v1130 : W := 0xc30000070780000000000000000
def v1131 : W := 0xc30381c00000018442810000000
def v1132 : W := 0xc30381c70380000008041008201
def v1133 : W := 0xc30381c7038003dc5a851dae681
def v1134 : W := 0xc30381c7038003dc5ed7350a281
def v1135 : W := 0xc30383c00000000000000000000
def v1136 : W := 0xc30381c7c78e1d864a85171a383
def v1137 : W := 0xc30381c727f99e481c46b88d665
def v1138 : W := 0xc3000000000003dc50000000000
def v1139 : W := 0xc30383c7c78e1c020804171a383
def v1140 : W := 0xc30383c707881d844a85150a281
def v1141 : W := 0xc30383c727f99c000804988d665
def v1142 : W := 0xc30383c707881e481c46388c621
def v1143 : W := 0xc303e3c7038e1d854b8d150a383
def v1144 : W := 0xc30393ff07899c000c46b009265
def v1145 : W := 0xc30393ff03899e481c46b88d665
def v1146 : W := 0xc303e3c7078e1c010b8d1008383
def v1147 : W := 0xd003900727f99e400c44988d665
def v1148 : W := 0xd00000072000024000000880000
def v1149 : W := 0xd00390000000024004400000000
def v1150 : W := 0xd0039007200983d00ed01da02a8
def v1151 : W := 0xd00f923f24799e400c409881264
def v1152 : W := 0xd003fc07200fe2400ed018802a8
def v1153 : W := 0xd00393ff20099e400c46b889265
def v1154 : W := 0xd0039007f80fe2400c401da02a8
def v1155 : W := 0xd00f903f207982481c42b885664
def v1156 : W := 0xd30c00000000024810000000000
def v1157 : W := 0xd30c000727f003dc50000da6400
def v1158 : W := 0xd30f81c727f002481c46388c621
def v1159 : W := 0xd30c123f27f99e4810008885444
def v1160 : W := 0xd30c103f27f182481442a885464
def v1161 : W := 0xd30f91ff23f182481c46b88d665
def v1162 : W := 0xd30f93f824799e481442a001044
def v1163 : W := 0xd30f93f8000003dc56d32000000
def v1164 : W := 0xd30f93f8207182481442a885464
def v1165 : W := 0xd30f93ff038002481c46388c621
def v1166 : W := 0xd30f93ff27f99fcc5ec7bd8f6e5
def v1167 : W := 0xd30f93ff27f99fdc5ed7b88d665
def v1168 : W := 0xd30f93ff27f99fdc5c46bdaf665
def v1169 : W := 0xd30f93fffffffe481c46bdad6ed
def v1170 : W := 0xd30fffff27fffe481ed6b88d6ed
def v1171 : W := 0xdc039c073801e3d00ed01da02a8
def v1172 : W := 0xe003e0000000018002800000000
def v1173 : W := 0xdf0f9ff800000278b4726000000
def v1174 : W := 0xdf0c00073ff00278b00008e4c00
def v1175 : W := 0xdf0c00073bf003fcf0000de6c00
def v1176 : W := 0xdf0f9df8000003fcf6f36000000
def v1177 : W := 0xe0000007c000018000000500000
def v1178 : W := 0xe003e007c00e03d00ed01da02a8
def v1179 : W := 0xe003e3c7c00e1d810b8d1508383
def v1180 : W := 0xe003e007f80fe1800a801da02a8
def v1181 : W := 0xe003e007c78e1d820a84171a383
def v1182 : W := 0xe003fc07c00fe1800ed015002a8
def v1183 : W := 0xe3f00007c78003de50000fb6400
def v1184 : W := 0xe0f3e207c40e1d830b881710382
def v1185 : W := 0xe3f06007c786018743890712182
def v1186 : W := 0xe3f00007c78e1d864804171a383
def v1187 : W := 0xe3f003c7c7801d87410d071a103
def v1188 : W := 0xe3f381c7c78001864a85171a281
def v1189 : W := 0xe3f06207c78e1d8741080712102
def v1190 : W := 0xe3f3e3c0000e1d854b8d1008383
def v1191 : W := 0xe3f3e1c7c38601874b8d171a383
def v1192 : W := 0xe3f3e007c78e01864a801712280
def v1193 : W := 0xe3f3e3c0000003dd57db2000000
def v1194 : W := 0xe3f3e3c0c40e1d8743890210102
def v1195 : W := 0xe3f3e3c0c006018743890712182
def v1196 : W := 0xe3f3e3c007801d87438d021a103
def v1197 : W := 0xe3f3e3c7038001854b8d150a281
def v1198 : W := 0xe3f3e3c7c00e01854b891500280
def v1199 : W := 0xe3f3e3c7c780018743890712000
def v1200 : W := 0xe0f3e007c00e01874b891712382
def v1201 : W := 0xd30f93ff27f99fd81ed6bdad6ed
def v1202 : W := 0xe3f3e3c7c78e1fdf5b8d1fbe783
def v1203 : W := 0xe3f3e3c7c78e1fd74fdd1fba3ab
def v1204 : W := 0xe3f3e3c7c78e1fcf5fcf3f9e7a3
def v1205 : W := 0xe3f3e3c7ff8ffd874b8d1fba3ab
def v1206 : W := 0xe3f3e3c7c78e1fdf5fdf371a383
def v1207 : W := 0xe3f3ffc7c78ffd874fdd171a3ab
def v1208 : W := 0xeff3efc0000001b5e3b94000000
def v1209 : W := 0xec03ec07d80663d00ed01da02a8
def v1210 : W := 0xeff3e3c7df8e1db7eb8d177ab83
def v1211 : W := 0xeff00007df8001b6e0000772800
def v1212 : W := 0xeff00007db8003fef0000ff6c00
def v1213 : W := 0xeff3edc0000003fdf7fb6000000
def v1214 : W := 0xf30ff3ffe7ff9fc81ec6bd8d6e5
def v1215 : W := 0xeff3efc7c78e1db7ebbd571a383
def v1216 : W := 0xf003f007e00f83c00ec01d802a0
def v1217 : W := 0xf3f3f3c7e78f9fc74fcd1f9a3a3
def v1218 : W := 0xfc000000000003d000000000000
def v1219 : W := 0xfc039007f80983d00c401da0220
def v1220 : W := 0xfc038007f80003d00ed01da02a8
def v1221 : W := 0xfc03e007f80e03d00a801da0280
def v1222 : W := 0xfc03fc07c00e03d00ed01500280
def v1223 : W := 0xfc03fc07200983d00ed01880220
def v1224 : W := 0xfc03fc07000003d00ed01da02a8
def v1225 : W := 0xfc0ffc3ff87fe3f0aef0dde1afc
def v1226 : W := 0xfc03fe3ff80fffd10ff8dda13fe
def v1227 : W := 0xfc03fc07ffffe3d20ed01ff6ea8
def v1228 : W := 0xfc03fc07ff8fffd20ed41fba3ab
def v1229 : W := 0xfc03fc07fc7fffd20ed09ff1bfe
def v1230 : W := 0xfc03fc07ffffffd00ed49dad6ed
def v1231 : W := 0xfc0c0007f87003f8b0000de4c00
def v1232 : W := 0xfc03fffff80fe3d10ffb7da02a8
def v1233 : W := 0xfc03ffc7f80fffd10fdd1da83ab
def v1234 : W := 0xfc03fffff80fffd00ed6bda92ed
def v1235 : W := 0xfc0ffc3ff80fe3f8bef27da02a8
def v1236 : W := 0xfc0ffc38000003f8b6f26000000
def v1237 : W := 0xfc0ffc07f87fe3f8bed01de4ea8
def v1238 : W := 0xfc0ffc3ff87fe3d81ed2bda56ec
def v1239 : W := 0xfcf3fc07f80fe3f3aff85ff0bba
def v1240 : W := 0xfcf3fc00000003f5e7f94000000
def v1241 : W := 0xfcf00007f80003f6e0000ff2800
def v1242 : W := 0xfc0ffe3ffc7fffd00ed09da12ec
def v1243 : W := 0xfcf3fc07f80fe3d74fd91fb23aa
def v1244 : W := 0xfcf3fe07fc0fffd30fd81fb03aa
def v1245 : W := 0xfcf3fc07f80fe3f6eed01ff2aa8
def v1246 : W := 0xfcf3fc07f80fe3f5eff95da02a8
def v1247 : W := 0xfcfc0007fc7003f2a0000ff0800
def v1248 : W := 0xfcfffe38000003f1a7f84000000
def v1249 : W := 0xfcfffc07fc7fe3f2aed01ff0aa8
def v1250 : W := 0xfcfffe3ff80fe3f1aff85da02a8
def v1251 : W := 0xff0f93fffff99fd81c46bdad665
def v1252 : W := 0xff0fffff27f99fd81ed6b88d665
def v1253 : W := 0xfff3ffc0000003d547d90000000
def v1254 : W := 0xfff3e3c7ff8e1fd74b8d1fba383
def v1255 : W := 0xfff00007ff8003d640000fb2000
def v1256 : W := 0xfff3fc07ff8fe3d64ed01fb22a8
def v1257 : W := 0xfff3ffc7f80fe3d54fd91da02a8
def v1258 : W := 0xfff3ffc7c78e1fd74fdd171a383
def v1259 : W := 0xfffc000007f003fef0000256c00
def v1260 : W := 0xfffc0000fc7003fef0000250800
def v1261 : W := 0xfffc0000d80003fef0000772800
def v1262 : W := 0xfffc0007c78003fef0000712000
def v1263 : W := 0xfffc6c07fff663fff1284ff6d12
def v1264 : W := 0xfffc123ffff99ffef0008ff7c44
def v1265 : W := 0xfffc03c7fff01ffff10d0ffed03
def v1266 : W := 0xfffc0007ffffe3fef8001ff6ea8
def v1267 : W := 0xfffc0007fffe1ffef8041ffef83
def v1268 : W := 0xfffc0007fffffffef0008ff7d56
def v1269 : W := 0xfffc03fffff01ffef006afffc45
def v1270 : W := 0xfffc03fffff003fff12b6ff6c00
def v1271 : W := 0xfffc03f8000003fdf12b6000000
def v1272 : W := 0xfffc6007fff603fff3890ff6d82
def v1273 : W := 0xfffc1c3ffff1e3fef020cff7c54
def v1274 : W := 0xfffc6c07fff003fff3b94ff6c00
def v1275 : W := 0xfffc6c00000003fdf3b94000000
def v1276 : W := 0xfffc6207fffe1ffff1080ff6d02
def v1277 : W := 0xfffc7e38fc7ffffff128c251956
def v1278 : W := 0xfffc7e38000003fdf1284000000
def v1279 : W := 0xfffc7e3ffff003fff1284ff6c00
def v1280 : W := 0xffff8007fff003fefed01ff6ea8
def v1281 : W := 0xffff81c7fff003fefc463ffee21
def v1282 : W := 0xffff81c7fff003fefa851ffee81
def v1283 : W := 0xffff9007fff983fefc401ff6e20
def v1284 : W := 0xffffe3c0000003fdf3890000000
def v1285 : W := 0xffffe007fffe03fefa801ff6e80
def v1286 : W := 0xffffe3c7fff003fff3890ff6c00
def v1287 : W := 0xffffe3c7c78e1ffffb8d171a383
def v1288 : W := 0xfffff3ffffff9fffffcfbffffe7
def v1289 : W := 0xffffffc7ffffffffffdd1ffefab
def v1290 : W := 0xfffffe3ffffffffffff8dff7ffe
def v1291 : W := 0xfffffff8000ffffdf7fbe001156
def v1292 : W := 0xfffffff8000e1ffdffff7008383
def v1293 : W := 0xfffffff8000fe3fdfffb70002a8
def v1294 : W := 0xfffffff807f003fff7fb6256c00
def v1295 : W := 0xfffffff807801ffff7ff621a103
def v1296 : W := 0xfffffff807f01ffdf7ffe00d445
def v1297 : W := 0xfffffff8c00603fff7fb6712182
def v1298 : W := 0xfffffff824799ffdf7fbe001044
def v1299 : W := 0xfffffff83871e3fdf7fbe041854
def v1300 : W := 0xfffffff8d80003fff7fb6772800
def v1301 : W := 0xfffffff8c40e1ffff7fb6210102
def v1302 : W := 0xfffffff8d80663fff7fb6250912
def v1303 : W := 0xfffffffffc7ffffffffbfff1bfe
def v1304 : W := 0xfffffff8fc7003fff7fb6250800
def v1305 : W := 0xffffffff000003fdfffb7da02a8
def v1306 : W := 0xffffffff038003fdffff788c621
def v1307 : W := 0xffffffff038003fdffff750a281
def v1308 : W := 0xffffffff200983fdfffb7880220
def v1309 : W := 0xffffffffc00e03fdfffb7500280
def v1310 : W := 0xffffffffc78003fff7fb6712000
def v1311 : W := 0xffffffffe7ff9fffffffff9f7e7
def v1312 : W := 0xffffffffffffffefffefffdfff7
def v1313 : W := 0xffffffffffffe3fffffb7ff6ea8
def v1314 : W := 0xfffffffffff99fffffffffffe65
def v1315 : W := 0xffffffffff8fffffffff7fba3ab
def v1316 : W := 0xfffffffffffe1fffffff7ffef83
def v1317 : W := 0xfffffffffffffffff7fbeff7d56
def v1318 : W := 0xfffffffffffffffdfffffdad6ed
def v1319 : W := 0xfffffffffffffffbbffefffdfff
def v1320 : W := 0xfffffffffffffff7effddffbbff
def v1321 : W := 0xfffffffffffffffefed6bfffeed
def v1322 : W := 0xfffffffffffffffffffff75bbd7
def v1323 : W := 0xfffffffffffffffffd6efffff77
def v1324 : W := 0xfffffffffffffffffbaddffffd7
def v1325 : W := 0xfffffffffffffffffffffaddf77

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 108, Nat.testBit (3941133000 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v0,v6,v7,v3] (.node [v8,v9,v4,v5] .nil .nil) .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4ll : BinaryTree (List W) := (.node [v10,v11,v1,v2,v5] (.node [v12,v13,v0,v1,v2] (.node [v14,v15,v0,v2,v3] (.node [v16,v17,v0,v2,v3] (.node [v18,v19,v0,v3,v4] (.node [v20,v17,v0,v2,v3] .nil .nil) .nil) (.node [v21,v2,v22,v3,v4] (.node [v23,v1,v24,v3,v4] .nil .nil) .nil)) (.node [v25,v1,v24,v3,v5] (.node [v26,v15,v0,v2,v3] (.node [v27,v19,v0,v3,v5] .nil .nil) .nil) (.node [v12,v28,v0,v1,v2] (.node [v29,v2,v22,v3,v5] .nil .nil) .nil))) (.node [v28,v19,v0,v4,v5] (.node [v28,v30,v0,v1,v5] (.node [v28,v31,v0,v1,v4] (.node [v12,v0,v1,v2,v3] .nil .nil) .nil) (.node [v28,v17,v0,v2,v5] (.node [v28,v15,v0,v2,v4] .nil .nil) .nil)) (.node [v28,v1,v24,v4,v5] (.node [v28,v32,v1,v2,v4] (.node [v28,v11,v1,v2,v5] .nil .nil) .nil) (.node [v33,v34,v0,v1,v2] (.node [v28,v2,v22,v4,v5] .nil .nil) .nil)))) (.node [v35,v15,v0,v3,v4] (.node [v36,v37,v0,v1,v2] (.node [v38,v2,v22,v4,v5] (.node [v39,v1,v24,v4,v5] (.node [v40,v32,v1,v2,v4] .nil .nil) .nil) (.node [v34,v0,v1,v2,v41] (.node [v34,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v42,v13,v43,v4,v5] (.node [v36,v0,v1,v2,v44] (.node [v36,v0,v1,v2,v5] .nil .nil) .nil) (.node [v45,v17,v0,v3,v5] (.node [v42,v43,v46,v4,v5] .nil .nil) .nil))) (.node [v30,v13,v0,v1,v5] (.node [v31,v0,v1,v47,v3] (.node [v31,v13,v0,v1,v4] (.node [v48,v22,v3,v4,v5] .nil .nil) .nil) (.node [v31,v0,v1,v3,v49] (.node [v31,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v30,v0,v1,v3,v50] (.node [v30,v0,v1,v3,v5] (.node [v30,v0,v1,v51,v3] .nil .nil) .nil) (.node [v52,v0,v53,v4,v5] (.node [v54,v0,v1,v2,v3] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := (.node [v17,v0,v2,v3,v5] (.node [v55,v24,v3,v4,v5] (.node [v56,v13,v57,v4,v5] (.node [v52,v0,v1,v4,v58] (.node [v52,v0,v1,v4,v5] (.node [v52,v0,v1,v59,v4] .nil .nil) .nil) (.node [v52,v0,v60,v4,v5] (.node [v52,v0,v1,v61,v5] .nil .nil) .nil)) (.node [v62,v17,v0,v2,v5] (.node [v63,v15,v0,v2,v4] (.node [v56,v57,v64,v4,v5] .nil .nil) .nil) (.node [v65,v15,v0,v2,v3] (.node [v66,v15,v0,v2,v3] .nil .nil) .nil))) (.node [v15,v0,v2,v67,v4] (.node [v15,v0,v2,v3,v68] (.node [v15,v0,v69,v3,v4] (.node [v15,v13,v0,v2,v4] .nil .nil) .nil) (.node [v15,v0,v2,v3,v70] (.node [v15,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v17,v13,v0,v2,v5] (.node [v17,v71,v0,v2,v3] (.node [v72,v17,v0,v2,v3] .nil .nil) .nil) (.node [v17,v0,v2,v3,v73] (.node [v17,v0,v74,v3,v5] .nil .nil) .nil)))) (.node [v19,v0,v75,v3,v5] (.node [v76,v0,v2,v4,v5] (.node [v76,v0,v77,v4,v5] (.node [v17,v0,v2,v78,v5] (.node [v17,v0,v2,v3,v79] .nil .nil) .nil) (.node [v76,v0,v80,v2,v4] (.node [v76,v0,v81,v2,v5] .nil .nil) .nil)) (.node [v76,v0,v82,v4,v5] (.node [v76,v0,v2,v83,v5] (.node [v76,v0,v2,v4,v84] .nil .nil) .nil) (.node [v19,v13,v0,v4,v5] (.node [v19,v85,v0,v4,v5] .nil .nil) .nil))) (.node [v13,v32,v1,v2,v4] (.node [v19,v0,v86,v4,v5] (.node [v19,v0,v3,v4,v5] (.node [v19,v0,v87,v3,v4] .nil .nil) .nil) (.node [v13,v11,v1,v2,v5] (.node [v8,v13,v88,v4,v5] .nil .nil) .nil)) (.node [v89,v2,v22,v4,v5] (.node [v13,v2,v22,v4,v5] (.node [v13,v1,v24,v4,v5] .nil .nil) .nil) (.node [v90,v1,v24,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by decide +kernel
def tree_4l : BinaryTree (List W) := .node [v52,v0,v1,v91,v5] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rl : BinaryTree (List W) := (.node [v0,v1,v92,v4,v5] (.node [v0,v93,v94,v95,v5] (.node [v96,v88,v3,v4,v5] (.node [v97,v57,v3,v4,v5] (.node [v98,v43,v3,v4,v5] (.node [v99,v11,v1,v2,v5] .nil .nil) .nil) (.node [v100,v0,v3,v4,v5] (.node [v101,v32,v1,v2,v3] .nil .nil) .nil)) (.node [v0,v102,v94,v4,v103] (.node [v0,v104,v1,v2,v3] (.node [v0,v88,v75,v87,v3] .nil .nil) .nil) (.node [v0,v93,v2,v94,v103] (.node [v0,v102,v94,v105,v5] .nil .nil) .nil))) (.node [v0,v106,v74,v3,v73] (.node [v0,v107,v94,v95,v4] (.node [v0,v107,v2,v94,v105] (.node [v0,v108,v1,v2,v5] .nil .nil) .nil) (.node [v0,v109,v3,v4,v5] (.node [v0,v110,v1,v2,v4] .nil .nil) .nil)) (.node [v0,v6,v69,v3,v4] (.node [v0,v6,v74,v3,v5] (.node [v0,v111,v69,v3,v68] .nil .nil) .nil) (.node [v0,v1,v112,v2,v3] (.node [v0,v6,v2,v3,v113] .nil .nil) .nil)))) (.node [v0,v1,v2,v114,v115] (.node [v0,v1,v69,v3,v70] (.node [v0,v1,v7,v3,v115] (.node [v0,v1,v116,v3,v5] (.node [v0,v1,v117,v4,v5] .nil .nil) .nil) (.node [v0,v1,v118,v3,v4] (.node [v0,v1,v74,v3,v79] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v119] (.node [v0,v1,v2,v3,v120] (.node [v0,v1,v2,v3,v121] .nil .nil) .nil) (.node [v0,v1,v2,v122,v4] (.node [v0,v1,v2,v123,v5] .nil .nil) .nil))) (.node [v0,v2,v124,v4,v125] (.node [v0,v2,v126,v4,v5] (.node [v0,v127,v2,v4,v5] (.node [v0,v1,v95,v105,v103] .nil .nil) .nil) (.node [v0,v2,v128,v105,v5] (.node [v0,v2,v129,v130,v5] .nil .nil) .nil)) (.node [v0,v2,v94,v4,v131] (.node [v0,v2,v94,v4,v132] (.node [v0,v2,v133,v4,v103] .nil .nil) .nil) (.node [v0,v2,v94,v4,v58] (.node [v0,v2,v94,v4,v134] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := (.node [v135,v1,v2,v105,v5] (.node [v0,v136,v94,v4,v5] (.node [v0,v2,v94,v105,v103] (.node [v0,v2,v94,v137,v5] (.node [v0,v2,v94,v138,v5] (.node [v0,v2,v94,v139,v5] .nil .nil) .nil) (.node [v0,v2,v94,v105,v5] (.node [v0,v2,v94,v61,v5] .nil .nil) .nil)) (.node [v0,v140,v94,v4,v5] (.node [v0,v2,v141,v142,v5] (.node [v0,v2,v141,v4,v143] .nil .nil) .nil) (.node [v0,v144,v95,v4,v5] (.node [v0,v145,v94,v4,v5] .nil .nil) .nil))) (.node [v135,v146,v2,v4,v5] (.node [v0,v94,v95,v4,v103] (.node [v0,v94,v95,v4,v5] (.node [v0,v147,v9,v4,v5] .nil .nil) .nil) (.node [v148,v11,v1,v2,v3] (.node [v0,v94,v95,v105,v5] .nil .nil) .nil)) (.node [v135,v107,v1,v2,v4] (.node [v135,v93,v1,v2,v5] (.node [v135,v102,v1,v4,v5] .nil .nil) .nil) (.node [v135,v1,v2,v4,v103] (.node [v135,v1,v2,v4,v5] .nil .nil) .nil)))) (.node [v1,v24,v64,v4,v5] (.node [v11,v1,v2,v149,v5] (.node [v11,v1,v2,v150,v5] (.node [v135,v2,v94,v4,v5] (.node [v135,v1,v95,v4,v5] .nil .nil) .nil) (.node [v11,v1,v2,v3,v151] (.node [v11,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v32,v1,v2,v3,v152] (.node [v32,v1,v2,v3,v4] (.node [v32,v1,v2,v153,v4] .nil .nil) .nil) (.node [v57,v24,v3,v4,v5] (.node [v32,v1,v2,v154,v4] .nil .nil) .nil))) (.node [v2,v22,v46,v4,v5] (.node [v1,v24,v3,v4,v5] (.node [v1,v24,v3,v4,v155] (.node [v1,v24,v3,v156,v5] .nil .nil) .nil) (.node [v43,v22,v3,v4,v5] (.node [v1,v24,v157,v4,v5] .nil .nil) .nil)) (.node [v2,v22,v3,v4,v5] (.node [v2,v22,v3,v4,v158] (.node [v2,v22,v3,v159,v5] .nil .nil) .nil) (.node [v2,v22,v160,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v2,v94,v4,v103] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v161,v32,v1,v2,v4] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5llllll : BinaryTree (List W) := (.node [v162,v163,v1,v2,v3,v4] (.node [v162,v13,v164,v1,v2,v4] (.node [v165,v0,v107,v1,v2,v4] (.node [v166,v0,v1,v2,v167,v4] (.node [v168,v0,v1,v2,v3,v169] .nil .nil) (.node [v170,v0,v1,v171,v3,v4] .nil .nil)) (.node [v162,v28,v164,v1,v2,v4] (.node [v165,v0,v2,v94,v4,v5] .nil .nil) .nil)) (.node [v162,v0,v1,v2,v3,v152] (.node [v162,v101,v164,v1,v2,v3] (.node [v162,v161,v164,v1,v2,v4] .nil .nil) .nil) (.node [v162,v172,v1,v2,v3,v4] (.node [v162,v0,v1,v2,v3,v70] .nil .nil) .nil))) (.node [v173,v0,v1,v2,v3,v4] (.node [v162,v32,v1,v2,v3,v4] (.node [v162,v164,v1,v2,v3,v152] (.node [v162,v164,v1,v2,v3,v4] .nil .nil) (.node [v162,v164,v1,v2,v154,v4] .nil .nil)) (.node [v174,v0,v1,v2,v3,v4] (.node [v162,v175,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v176,v177,v0,v2,v3,v4] (.node [v176,v177,v13,v0,v2,v4] (.node [v176,v28,v177,v0,v2,v4] .nil .nil) .nil) (.node [v176,v15,v0,v2,v3,v4] (.node [v176,v178,v0,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllll : everyKey (rowOK 4 tree_4) tree_5llllll = true := by decide +kernel
def tree_5lllllr : BinaryTree (List W) := (.node [v179,v180,v0,v1,v3,v49] (.node [v181,v0,v1,v2,v3,v4] (.node [v176,v0,v182,v2,v3,v4] (.node [v176,v0,v183,v2,v3,v4] (.node [v176,v0,v1,v2,v3,v68] .nil .nil) (.node [v176,v0,v184,v2,v3,v4] .nil .nil)) (.node [v181,v28,v0,v1,v2,v4] (.node [v185,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v179,v180,v13,v0,v1,v4] (.node [v179,v28,v180,v0,v1,v4] (.node [v186,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v179,v180,v0,v1,v3,v4] (.node [v179,v180,v0,v1,v47,v3] .nil .nil) .nil))) (.node [v179,v0,v1,v187,v3,v4] (.node [v179,v0,v1,v2,v3,v49] (.node [v179,v188,v0,v1,v3,v4] (.node [v179,v189,v0,v1,v3,v4] .nil .nil) (.node [v179,v31,v0,v1,v3,v4] .nil .nil)) (.node [v179,v0,v1,v2,v67,v4] (.node [v179,v0,v1,v2,v3,v70] .nil .nil) .nil)) (.node [v190,v0,v1,v2,v3,v4] (.node [v191,v0,v1,v2,v3,v4] (.node [v179,v0,v1,v192,v3,v4] .nil .nil) .nil) (.node [v193,v28,v0,v1,v2,v4] (.node [v194,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllr : everyKey (rowOK 4 tree_4) tree_5lllllr = true := by decide +kernel
def tree_5lllll : BinaryTree (List W) := .node [v176,v0,v1,v69,v3,v4] tree_5llllll tree_5lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by
  change (_ && everyKey _ tree_5llllll && everyKey _ tree_5lllllr) = true
  rw [ok_tree_5llllll, ok_tree_5lllllr]
  decide +kernel
def tree_5llllrl : BinaryTree (List W) := (.node [v195,v0,v1,v80,v2,v4] (.node [v18,v0,v88,v147,v3,v4] (.node [v18,v27,v0,v1,v2,v3] (.node [v196,v0,v1,v2,v3,v4] (.node [v197,v0,v1,v2,v3,v4] .nil .nil) (.node [v198,v0,v1,v2,v3,v4] .nil .nil)) (.node [v18,v13,v0,v1,v2,v4] (.node [v18,v28,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v195,v199,v0,v1,v2,v4] (.node [v18,v0,v1,v2,v3,v4] (.node [v18,v0,v1,v2,v75,v3] .nil .nil) .nil) (.node [v195,v0,v107,v1,v2,v4] (.node [v195,v34,v0,v1,v2,v4] .nil .nil) .nil))) (.node [v200,v0,v201,v1,v2,v3] (.node [v200,v202,v0,v1,v2,v3] (.node [v200,v202,v28,v0,v1,v2] (.node [v195,v0,v2,v94,v4,v5] .nil .nil) (.node [v200,v202,v13,v0,v1,v2] .nil .nil)) (.node [v200,v203,v0,v1,v2,v3] (.node [v200,v12,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v200,v0,v1,v2,v3,v204] (.node [v200,v0,v1,v74,v3,v5] (.node [v200,v0,v1,v205,v2,v3] .nil .nil) .nil) (.node [v200,v0,v1,v2,v3,v73] (.node [v200,v0,v1,v2,v3,v206] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrl : everyKey (rowOK 4 tree_4) tree_5llllrl = true := by decide +kernel
def tree_5llllrr : BinaryTree (List W) := (.node [v23,v56,v1,v3,v4,v207] (.node [v16,v0,v1,v2,v3,v4] (.node [v16,v13,v0,v1,v2,v4] (.node [v16,v28,v0,v1,v2,v4] (.node [v208,v0,v1,v2,v3,v4] .nil .nil) (.node [v16,v45,v0,v1,v3,v4] .nil .nil)) (.node [v16,v0,v1,v74,v3,v4] (.node [v16,v0,v106,v2,v3,v130] .nil .nil) .nil)) (.node [v23,v25,v0,v1,v2,v3] (.node [v209,v0,v1,v2,v3,v4] (.node [v210,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v23,v39,v0,v1,v2,v4] (.node [v23,v28,v0,v1,v2,v4] .nil .nil) .nil))) (.node [v21,v29,v0,v1,v2,v3] (.node [v23,v0,v1,v2,v64,v4] (.node [v23,v13,v0,v1,v2,v4] (.node [v23,v55,v0,v2,v3,v4] .nil .nil) (.node [v23,v0,v57,v2,v3,v4] .nil .nil)) (.node [v23,v0,v1,v2,v3,v4] (.node [v23,v0,v1,v2,v3,v156] .nil .nil) .nil)) (.node [v21,v42,v2,v3,v4,v211] (.node [v21,v38,v0,v1,v2,v4] (.node [v21,v28,v0,v1,v2,v4] .nil .nil) .nil) (.node [v21,v13,v0,v1,v2,v4] (.node [v21,v48,v0,v1,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrr : everyKey (rowOK 4 tree_4) tree_5llllrr = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := .node [v200,v0,v1,v2,v3,v70] tree_5llllrl tree_5llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by
  change (_ && everyKey _ tree_5llllrl && everyKey _ tree_5llllrr) = true
  rw [ok_tree_5llllrl, ok_tree_5llllrr]
  decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v193,v0,v1,v2,v3,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrll : BinaryTree (List W) := (.node [v212,v0,v93,v1,v2,v5] (.node [v213,v0,v1,v2,v3,v4] (.node [v214,v0,v1,v2,v3,v4] (.node [v21,v0,v1,v2,v3,v159] (.node [v21,v0,v1,v2,v46,v4] .nil .nil) (.node [v21,v0,v1,v2,v3,v4] .nil .nil)) (.node [v215,v0,v1,v2,v3,v4] (.node [v216,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v217,v0,v1,v2,v3,v4] (.node [v218,v0,v1,v2,v3,v4] (.node [v219,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v220,v0,v1,v221,v3,v5] (.node [v222,v0,v1,v2,v223,v5] .nil .nil) .nil))) (.node [v224,v148,v225,v1,v2,v3] (.node [v224,v99,v225,v1,v2,v5] (.node [v224,v28,v225,v1,v2,v5] (.node [v212,v0,v2,v94,v4,v5] .nil .nil) (.node [v224,v13,v225,v1,v2,v5] .nil .nil)) (.node [v224,v0,v1,v2,v3,v79] (.node [v224,v0,v1,v2,v3,v151] .nil .nil) .nil)) (.node [v224,v225,v1,v2,v3,v5] (.node [v224,v226,v1,v2,v3,v5] (.node [v224,v227,v1,v2,v3,v5] .nil .nil) .nil) (.node [v224,v225,v1,v2,v149,v5] (.node [v224,v225,v1,v2,v3,v151] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrll : everyKey (rowOK 4 tree_4) tree_5lllrll = true := by decide +kernel
def tree_5lllrlr : BinaryTree (List W) := (.node [v228,v0,v229,v2,v3,v5] (.node [v228,v230,v0,v2,v3,v5] (.node [v231,v0,v1,v2,v3,v115] (.node [v232,v0,v1,v2,v3,v5] (.node [v224,v175,v1,v2,v3,v5] .nil .nil) (.node [v233,v0,v1,v2,v3,v5] .nil .nil)) (.node [v228,v230,v13,v0,v2,v5] (.node [v228,v28,v230,v0,v2,v5] .nil .nil) .nil)) (.node [v228,v0,v1,v74,v3,v5] (.node [v228,v17,v0,v2,v3,v5] (.node [v228,v234,v0,v2,v3,v5] .nil .nil) .nil) (.node [v228,v0,v235,v2,v3,v5] (.node [v228,v0,v1,v2,v3,v73] .nil .nil) .nil))) (.node [v236,v237,v13,v0,v1,v5] (.node [v238,v0,v1,v2,v3,v5] (.node [v239,v0,v1,v2,v3,v5] (.node [v228,v0,v240,v2,v3,v5] .nil .nil) (.node [v238,v28,v0,v1,v2,v5] .nil .nil)) (.node [v236,v28,v237,v0,v1,v5] (.node [v241,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v236,v237,v0,v1,v3,v50] (.node [v236,v237,v0,v1,v3,v5] (.node [v236,v237,v0,v1,v51,v3] .nil .nil) .nil) (.node [v236,v188,v0,v1,v3,v5] (.node [v236,v242,v0,v1,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlr : everyKey (rowOK 4 tree_4) tree_5lllrlr = true := by decide +kernel
def tree_5lllrl : BinaryTree (List W) := .node [v224,v11,v1,v2,v3,v5] tree_5lllrll tree_5lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by
  change (_ && everyKey _ tree_5lllrll && everyKey _ tree_5lllrlr) = true
  rw [ok_tree_5lllrll, ok_tree_5lllrlr]
  decide +kernel
def tree_5lllrrl : BinaryTree (List W) := (.node [v243,v0,v1,v2,v3,v5] (.node [v244,v0,v1,v2,v3,v5] (.node [v236,v0,v1,v245,v3,v5] (.node [v236,v0,v1,v2,v3,v79] (.node [v236,v0,v1,v2,v3,v50] .nil .nil) (.node [v236,v0,v1,v2,v78,v5] .nil .nil)) (.node [v246,v0,v1,v2,v3,v5] (.node [v236,v0,v1,v247,v3,v5] .nil .nil) .nil)) (.node [v248,v28,v0,v1,v2,v5] (.node [v249,v0,v1,v2,v3,v5] (.node [v250,v0,v1,v2,v3,v115] .nil .nil) .nil) (.node [v251,v0,v1,v2,v3,v5] (.node [v248,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v252,v253,v0,v1,v2,v5] (.node [v27,v0,v88,v147,v3,v5] (.node [v27,v28,v0,v1,v2,v5] (.node [v254,v0,v1,v2,v3,v5] .nil .nil) (.node [v27,v13,v0,v1,v2,v5] .nil .nil)) (.node [v27,v0,v1,v2,v3,v5] (.node [v27,v0,v1,v2,v87,v3] .nil .nil) .nil)) (.node [v252,v0,v1,v81,v2,v5] (.node [v252,v0,v93,v1,v2,v5] (.node [v252,v36,v0,v1,v2,v5] .nil .nil) .nil) (.node [v202,v12,v0,v1,v2,v3] (.node [v252,v0,v2,v94,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrl : everyKey (rowOK 4 tree_4) tree_5lllrrl = true := by decide +kernel
def tree_5lllrrr : BinaryTree (List W) := (.node [v26,v0,v1,v69,v3,v5] (.node [v202,v0,v1,v2,v3,v79] (.node [v202,v0,v1,v2,v255,v3] (.node [v202,v0,v256,v1,v2,v3] (.node [v202,v0,v257,v1,v2,v3] .nil .nil) (.node [v202,v0,v1,v69,v3,v4] .nil .nil)) (.node [v202,v0,v1,v2,v3,v258] (.node [v202,v0,v1,v2,v3,v68] .nil .nil) .nil)) (.node [v26,v35,v0,v1,v3,v5] (.node [v26,v28,v0,v1,v2,v5] (.node [v259,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v26,v0,v111,v2,v3,v125] (.node [v26,v13,v0,v1,v2,v5] .nil .nil) .nil))) (.node [v25,v56,v1,v3,v5,v207] (.node [v260,v0,v1,v2,v3,v5] (.node [v261,v0,v1,v2,v3,v5] (.node [v26,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v25,v39,v0,v1,v2,v5] (.node [v25,v28,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v25,v0,v57,v2,v3,v5] (.node [v25,v13,v0,v1,v2,v5] (.node [v25,v55,v0,v2,v3,v5] .nil .nil) .nil) (.node [v25,v0,v1,v2,v3,v155] (.node [v25,v0,v1,v2,v64,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrr : everyKey (rowOK 4 tree_4) tree_5lllrrr = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := .node [v202,v262,v0,v1,v2,v3] tree_5lllrrl tree_5lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by
  change (_ && everyKey _ tree_5lllrrl && everyKey _ tree_5lllrrr) = true
  rw [ok_tree_5lllrrl, ok_tree_5lllrrr]
  decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v236,v30,v0,v1,v3,v5] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v21,v0,v1,v43,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrlll : BinaryTree (List W) := (.node [v263,v0,v1,v2,v3,v5] (.node [v29,v0,v1,v2,v46,v5] (.node [v29,v48,v0,v1,v3,v5] (.node [v29,v38,v0,v1,v2,v5] (.node [v29,v28,v0,v1,v2,v5] .nil .nil) (.node [v29,v42,v2,v3,v5,v211] .nil .nil)) (.node [v29,v0,v1,v43,v3,v5] (.node [v29,v13,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v264,v0,v1,v2,v3,v5] (.node [v29,v0,v1,v2,v3,v5] (.node [v29,v0,v1,v2,v3,v158] .nil .nil) .nil) (.node [v265,v0,v1,v2,v3,v5] (.node [v266,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v12,v0,v1,v2,v3,v5] (.node [v12,v0,v1,v2,v3] (.node [v267,v0,v1,v2,v3,v5] (.node [v268,v0,v1,v2,v3,v5] .nil .nil) (.node [v269,v0,v1,v2,v3,v5] .nil .nil)) (.node [v12,v0,v1,v2,v3,v4] (.node [v12,v0,v1,v2,v3,v169] .nil .nil) .nil)) (.node [v270,v0,v271,v2,v4,v5] (.node [v272,v0,v1,v273,v4,v5] (.node [v12,v0,v1,v2,v3,v115] .nil .nil) .nil) (.node [v274,v0,v1,v2,v4,v5] (.node [v275,v0,v276,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlll : everyKey (rowOK 4 tree_4) tree_5llrlll = true := by decide +kernel
def tree_5llrllr : BinaryTree (List W) := (.node [v28,v277,v0,v1,v4,v5] (.node [v278,v0,v1,v2,v4,v5] (.node [v279,v0,v1,v2,v280,v5] (.node [v281,v0,v1,v2,v4,v5] (.node [v282,v0,v1,v283,v4,v5] .nil .nil) (.node [v284,v0,v1,v2,v3,v4] .nil .nil)) (.node [v285,v0,v1,v2,v3,v5] (.node [v285,v28,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v28,v33,v0,v1,v2,v5] (.node [v28,v286,v0,v1,v2,v4] (.node [v287,v0,v1,v2,v4,v288] .nil .nil) .nil) (.node [v28,v289,v290,v0,v4,v5] (.node [v28,v37,v0,v1,v2,v4] .nil .nil) .nil))) (.node [v28,v56,v1,v4,v5,v207] (.node [v28,v291,v292,v1,v4,v5] (.node [v28,v45,v0,v1,v4,v5] (.node [v28,v42,v2,v4,v5,v211] .nil .nil) (.node [v28,v35,v0,v1,v4,v5] .nil .nil)) (.node [v28,v293,v0,v2,v4,v5] (.node [v28,v48,v0,v1,v4,v5] .nil .nil) .nil)) (.node [v28,v55,v0,v2,v4,v5] (.node [v28,v294,v295,v2,v4,v5] (.node [v28,v65,v0,v1,v2,v5] .nil .nil) .nil) (.node [v28,v13,v146,v2,v4,v5] (.node [v28,v71,v0,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllr : everyKey (rowOK 4 tree_4) tree_5llrllr = true := by decide +kernel
def tree_5llrll : BinaryTree (List W) := .node [v296,v0,v1,v2,v3,v5] tree_5llrlll tree_5llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by
  change (_ && everyKey _ tree_5llrlll && everyKey _ tree_5llrllr) = true
  rw [ok_tree_5llrlll, ok_tree_5llrllr]
  decide +kernel
def tree_5llrlrl : BinaryTree (List W) := (.node [v28,v97,v1,v2,v4,v5] (.node [v28,v13,v2,v94,v4,v5] (.node [v28,v13,v1,v2,v4,v103] (.node [v28,v13,v107,v1,v2,v4] (.node [v28,v13,v93,v1,v2,v5] .nil .nil) (.node [v28,v13,v1,v2,v4,v5] .nil .nil)) (.node [v28,v13,v1,v95,v4,v5] (.node [v28,v13,v1,v2,v105,v5] .nil .nil) .nil)) (.node [v28,v297,v1,v2,v4,v5] (.node [v28,v298,v1,v2,v4,v5] (.node [v28,v299,v1,v2,v4,v5] .nil .nil) .nil) (.node [v28,v300,v1,v2,v4,v5] (.node [v28,v98,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v28,v0,v88,v147,v4,v5] (.node [v28,v301,v1,v2,v4,v302] (.node [v28,v101,v0,v1,v2,v5] (.node [v28,v303,v1,v2,v304,v5] .nil .nil) (.node [v28,v305,v1,v2,v4,v5] .nil .nil)) (.node [v28,v0,v148,v1,v2,v4] (.node [v28,v306,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v28,v0,v53,v2,v4,v5] (.node [v28,v0,v307,v2,v4,v5] (.node [v28,v0,v146,v2,v4,v5] .nil .nil) .nil) (.node [v28,v0,v308,v1,v4,v5] (.node [v28,v0,v102,v1,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrl : everyKey (rowOK 4 tree_4) tree_5llrlrl = true := by decide +kernel
def tree_5llrlrr : BinaryTree (List W) := (.node [v28,v0,v1,v171,v4,v309] (.node [v28,v0,v1,v81,v2,v5] (.node [v28,v0,v111,v2,v4,v125] (.node [v28,v0,v107,v1,v2,v4] (.node [v28,v0,v93,v1,v2,v5] .nil .nil) (.node [v28,v0,v106,v2,v130,v5] .nil .nil)) (.node [v28,v0,v1,v310,v2,v5] (.node [v28,v0,v57,v2,v4,v5] .nil .nil) .nil)) (.node [v28,v0,v1,v221,v311,v5] (.node [v28,v0,v1,v80,v2,v4] (.node [v28,v0,v1,v312,v2,v4] .nil .nil) .nil) (.node [v28,v0,v1,v74,v4,v5] (.node [v28,v0,v1,v47,v2,v5] .nil .nil) .nil))) (.node [v28,v0,v1,v2,v313,v4] (.node [v28,v0,v1,v2,v51,v4] (.node [v28,v0,v1,v43,v4,v5] (.node [v28,v0,v1,v69,v4,v5] .nil .nil) .nil) (.node [v28,v0,v1,v2,v91,v5] (.node [v28,v0,v1,v2,v314,v5] .nil .nil) .nil)) (.node [v28,v0,v1,v2,v87,v4] (.node [v28,v0,v1,v2,v75,v5] (.node [v28,v0,v1,v2,v59,v4] .nil .nil) .nil) (.node [v28,v0,v1,v2,v68,v5] (.node [v28,v0,v1,v2,v169,v115] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrr : everyKey (rowOK 4 tree_4) tree_5llrlrr = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := .node [v28,v0,v77,v1,v4,v5] tree_5llrlrl tree_5llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by
  change (_ && everyKey _ tree_5llrlrl && everyKey _ tree_5llrlrr) = true
  rw [ok_tree_5llrlrl, ok_tree_5llrlrr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v28,v13,v102,v1,v4,v5] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrll : BinaryTree (List W) := (.node [v28,v0,v1,v2,v4,v315] (.node [v28,v0,v1,v2,v4,v50] (.node [v28,v0,v1,v2,v4,v158] (.node [v28,v0,v1,v2,v4,v73] (.node [v28,v0,v1,v2,v159,v5] .nil .nil) (.node [v28,v0,v1,v2,v4,v155] .nil .nil)) (.node [v28,v0,v1,v2,v4,v58] (.node [v28,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v28,v0,v1,v2,v4,v151] (.node [v28,v0,v1,v2,v4,v103] (.node [v28,v0,v1,v2,v4,v84] .nil .nil) .nil) (.node [v28,v0,v1,v2,v4,v44] (.node [v28,v0,v1,v2,v4,v79] .nil .nil) .nil))) (.node [v28,v0,v1,v2,v41,v5] (.node [v28,v0,v1,v2,v105,v5] (.node [v28,v0,v1,v2,v49,v5] (.node [v28,v0,v1,v2,v61,v5] .nil .nil) (.node [v28,v0,v1,v2,v83,v5] .nil .nil)) (.node [v28,v0,v1,v2,v70,v5] (.node [v28,v0,v1,v2,v152,v5] .nil .nil) .nil)) (.node [v28,v0,v1,v95,v4,v5] (.node [v28,v0,v1,v82,v4,v5] (.node [v28,v0,v1,v2,v316,v5] .nil .nil) .nil) (.node [v28,v0,v2,v94,v4,v5] (.node [v28,v0,v60,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrll : everyKey (rowOK 4 tree_4) tree_5llrrll = true := by decide +kernel
def tree_5llrrlr : BinaryTree (List W) := (.node [v317,v0,v1,v2,v4,v5] (.node [v28,v318,v1,v2,v4,v5] (.node [v28,v319,v1,v2,v4,v5] (.node [v28,v320,v1,v2,v4,v5] (.node [v28,v321,v1,v2,v4,v5] .nil .nil) (.node [v28,v322,v1,v2,v4,v5] .nil .nil)) (.node [v28,v323,v1,v2,v4,v5] (.node [v28,v135,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v324,v0,v1,v2,v4,v5] (.node [v28,v325,v1,v2,v4,v5] (.node [v28,v326,v1,v2,v4,v5] .nil .nil) .nil) (.node [v327,v0,v1,v2,v4,v5] (.node [v328,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v329,v13,v1,v2,v4,v5] (.node [v330,v0,v1,v2,v4,v5] (.node [v331,v0,v1,v2,v4,v5] (.node [v332,v0,v1,v2,v4,v5] .nil .nil) (.node [v333,v0,v1,v2,v4,v5] .nil .nil)) (.node [v334,v0,v1,v2,v4,v5] (.node [v335,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v336,v0,v1,v2,v4,v5] (.node [v337,v0,v1,v2,v4,v5] (.node [v338,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v286,v0,v1,v2,v3,v4] (.node [v339,v13,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrlr : everyKey (rowOK 4 tree_4) tree_5llrrlr = true := by decide +kernel
def tree_5llrrl : BinaryTree (List W) := .node [v28,v340,v1,v2,v4,v5] tree_5llrrll tree_5llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by
  change (_ && everyKey _ tree_5llrrll && everyKey _ tree_5llrrlr) = true
  rw [ok_tree_5llrrll, ok_tree_5llrrlr]
  decide +kernel
def tree_5llrrrl : BinaryTree (List W) := (.node [v341,v0,v2,v46,v4,v5] (.node [v341,v76,v0,v2,v4,v5] (.node [v341,v342,v0,v2,v4,v84] (.node [v341,v342,v0,v80,v2,v4] (.node [v341,v342,v0,v81,v2,v5] .nil .nil) (.node [v341,v342,v0,v2,v4,v5] .nil .nil)) (.node [v341,v342,v0,v82,v4,v5] (.node [v341,v342,v0,v2,v83,v5] .nil .nil) .nil)) (.node [v341,v0,v77,v3,v4,v5] (.node [v341,v89,v0,v2,v4,v5] (.node [v341,v85,v0,v2,v4,v5] .nil .nil) .nil) (.node [v341,v0,v43,v3,v4,v5] (.node [v341,v0,v271,v2,v4,v5] .nil .nil) .nil))) (.node [v343,v344,v0,v1,v4,v58] (.node [v343,v344,v0,v1,v91,v5] (.node [v345,v0,v1,v2,v3,v5] (.node [v341,v0,v2,v94,v4,v5] .nil .nil) (.node [v343,v344,v0,v53,v4,v5] .nil .nil)) (.node [v343,v344,v0,v1,v4,v5] (.node [v343,v344,v0,v1,v59,v4] .nil .nil) .nil)) (.node [v343,v52,v0,v1,v4,v5] (.node [v343,v344,v0,v60,v4,v5] (.node [v343,v344,v0,v1,v61,v5] .nil .nil) .nil) (.node [v343,v90,v0,v1,v4,v5] (.node [v343,v85,v0,v1,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrl : everyKey (rowOK 4 tree_4) tree_5llrrrl = true := by decide +kernel
def tree_5llrrrr : BinaryTree (List W) := (.node [v253,v0,v1,v2,v3,v151] (.node [v253,v36,v0,v1,v2,v5] (.node [v343,v0,v1,v95,v4,v5] (.node [v343,v0,v1,v283,v4,v5] (.node [v343,v0,v57,v3,v4,v5] .nil .nil) (.node [v343,v0,v1,v64,v4,v5] .nil .nil)) (.node [v346,v0,v1,v2,v3,v115] (.node [v347,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v253,v99,v0,v1,v2,v5] (.node [v253,v62,v0,v1,v2,v5] (.node [v253,v348,v0,v1,v2,v5] .nil .nil) .nil) (.node [v253,v0,v1,v2,v349,v5] (.node [v253,v0,v1,v2,v150,v5] .nil .nil) .nil))) (.node [v350,v0,v1,v2,v3,v5] (.node [v253,v0,v1,v2,v280,v5] (.node [v253,v0,v1,v2,v3,v44] (.node [v253,v0,v1,v2,v3,v79] .nil .nil) .nil) (.node [v350,v0,v1,v2,v153,v5] (.node [v253,v0,v1,v2,v105,v5] .nil .nil) .nil)) (.node [v33,v13,v0,v1,v2,v5] (.node [v351,v0,v1,v2,v3,v5] (.node [v352,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v33,v0,v1,v2,v3,v5] (.node [v33,v0,v1,v2,v353,v354] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrr : everyKey (rowOK 4 tree_4) tree_5llrrrr = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := .node [v343,v0,v53,v3,v4,v5] tree_5llrrrl tree_5llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by
  change (_ && everyKey _ tree_5llrrrl && everyKey _ tree_5llrrrr) = true
  rw [ok_tree_5llrrrl, ok_tree_5llrrrr]
  decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v341,v342,v0,v77,v4,v5] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v28,v0,v1,v2,v156,v5] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v25,v0,v1,v2,v3,v5] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrllll : BinaryTree (List W) := (.node [v199,v0,v1,v2,v3,v41] (.node [v199,v63,v0,v1,v2,v4] (.node [v10,v0,v1,v2,v4,v5] (.node [v355,v0,v1,v2,v4,v5] (.node [v356,v0,v1,v2,v4,v5] .nil .nil) (.node [v10,v303,v1,v2,v304,v5] .nil .nil)) (.node [v199,v357,v0,v1,v2,v4] (.node [v199,v34,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v199,v0,v1,v2,v153,v4] (.node [v199,v0,v1,v2,v358,v4] (.node [v199,v161,v0,v1,v2,v4] .nil .nil) .nil) (.node [v199,v0,v1,v2,v3,v70] (.node [v199,v0,v1,v2,v3,v152] .nil .nil) .nil))) (.node [v359,v0,v88,v3,v4,v5] (.node [v360,v0,v1,v2,v4,v5] (.node [v199,v0,v1,v2,v4,v103] (.node [v199,v0,v1,v2,v4,v288] .nil .nil) (.node [v361,v0,v1,v2,v4,v5] .nil .nil)) (.node [v40,v0,v1,v2,v4,v5] (.node [v40,v301,v1,v2,v4,v302] .nil .nil) .nil)) (.node [v39,v55,v0,v2,v4,v5] (.node [v39,v56,v1,v4,v5,v207] (.node [v362,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v39,v0,v1,v2,v156,v5] (.node [v39,v0,v57,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllll : everyKey (rowOK 4 tree_4) tree_5lrllll = true := by decide +kernel
def tree_5lrlllr : BinaryTree (List W) := (.node [v363,v0,v1,v2,v4,v5] (.node [v38,v0,v1,v2,v4,v5] (.node [v38,v0,v1,v43,v4,v5] (.node [v38,v42,v2,v4,v5,v211] (.node [v39,v0,v1,v2,v4,v5] .nil .nil) (.node [v38,v48,v0,v1,v4,v5] .nil .nil)) (.node [v38,v0,v1,v2,v4,v158] (.node [v38,v0,v1,v2,v159,v5] .nil .nil) .nil)) (.node [v364,v0,v1,v2,v4,v5] (.node [v365,v0,v1,v2,v4,v5] (.node [v366,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v367,v0,v1,v2,v4,v5] (.node [v368,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v369,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v2,v4,v5] (.node [v34,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v2,v353,v4] .nil .nil) (.node [v34,v0,v1,v2,v4] .nil .nil)) (.node [v369,v0,v1,v2,v150,v4] (.node [v34,v0,v1,v2,v4,v354] .nil .nil) .nil)) (.node [v36,v0,v1,v2,v370,v5] (.node [v371,v0,v1,v2,v3,v4] (.node [v372,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v0,v1,v2,v4,v5] (.node [v36,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllr : everyKey (rowOK 4 tree_4) tree_5lrlllr = true := by decide +kernel
def tree_5lrlll : BinaryTree (List W) := .node [v39,v0,v1,v2,v4,v155] tree_5lrllll tree_5lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by
  change (_ && everyKey _ tree_5lrllll && everyKey _ tree_5lrlllr) = true
  rw [ok_tree_5lrllll, ok_tree_5lrlllr]
  decide +kernel
def tree_5lrllrl : BinaryTree (List W) := (.node [v289,v0,v1,v75,v3,v5] (.node [v289,v290,v13,v0,v4,v5] (.node [v37,v0,v1,v2,v3,v4] (.node [v37,v13,v0,v1,v2,v4] (.node [v36,v0,v1,v2,v5] .nil .nil) (.node [v37,v0,v1,v2,v370,v373] .nil .nil)) (.node [v374,v0,v2,v94,v4,v5] (.node [v375,v0,v88,v3,v4,v5] .nil .nil) .nil)) (.node [v289,v19,v0,v3,v4,v5] (.node [v289,v376,v0,v3,v4,v5] (.node [v289,v290,v0,v3,v4,v5] .nil .nil) .nil) (.node [v289,v0,v1,v51,v3,v4] (.node [v289,v0,v1,v47,v3,v5] .nil .nil) .nil))) (.node [v277,v0,v1,v3,v4,v5] (.node [v289,v0,v377,v3,v4,v5] (.node [v289,v0,v378,v3,v4,v5] (.node [v289,v0,v1,v87,v3,v4] .nil .nil) (.node [v289,v0,v379,v3,v4,v5] .nil .nil)) (.node [v380,v0,v1,v3,v4,v5] (.node [v381,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v42,v0,v43,v3,v4,v5] (.node [v42,v13,v2,v4,v5,v211] (.node [v42,v48,v3,v4,v5,v211] .nil .nil) .nil) (.node [v42,v2,v22,v3,v4,v5] (.node [v42,v43,v3,v4,v5,v211] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrl : everyKey (rowOK 4 tree_4) tree_5lrllrl = true := by decide +kernel
def tree_5lrllrr : BinaryTree (List W) := (.node [v344,v0,v2,v94,v4,v5] (.node [v382,v13,v1,v2,v4,v5] (.node [v42,v2,v3,v4,v5,v211] (.node [v42,v2,v3,v4,v158,v211] (.node [v42,v2,v3,v159,v5,v211] .nil .nil) (.node [v42,v2,v3,v4,v5,v383] .nil .nil)) (.node [v384,v0,v1,v2,v4,v5] (.node [v385,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v344,v52,v0,v1,v4,v5] (.node [v386,v0,v2,v94,v4,v5] (.node [v386,v0,v102,v1,v4,v5] .nil .nil) .nil) (.node [v344,v0,v77,v1,v4,v5] (.node [v344,v0,v102,v1,v4,v5] .nil .nil) .nil))) (.node [v45,v0,v106,v3,v130,v5] (.node [v387,v0,v1,v3,v4,v5] (.node [v237,v30,v0,v1,v3,v5] (.node [v388,v0,v1,v2,v4,v5] .nil .nil) (.node [v237,v0,v1,v3,v389,v5] .nil .nil)) (.node [v45,v13,v0,v1,v4,v5] (.node [v390,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v180,v31,v0,v1,v3,v4] (.node [v45,v0,v1,v3,v4,v5] (.node [v45,v0,v1,v3,v4,v73] .nil .nil) .nil) (.node [v391,v0,v1,v3,v4,v5] (.node [v180,v0,v1,v3,v4,v392] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrr : everyKey (rowOK 4 tree_4) tree_5lrllrr = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := .node [v42,v2,v46,v4,v5,v211] tree_5lrllrl tree_5lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by
  change (_ && everyKey _ tree_5lrllrl && everyKey _ tree_5lrllrr) = true
  rw [ok_tree_5lrllrl, ok_tree_5lrllrr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v36,v0,v1,v2,v373,v5] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrll : BinaryTree (List W) := (.node [v48,v13,v0,v1,v4,v5] (.node [v291,v0,v57,v3,v4,v5] (.node [v393,v0,v1,v3,v4,v5] (.node [v35,v0,v1,v3,v68,v5] (.node [v35,v0,v111,v3,v4,v125] .nil .nil) (.node [v35,v0,v1,v3,v4,v5] .nil .nil)) (.node [v291,v90,v292,v1,v4,v5] (.node [v291,v13,v292,v1,v4,v5] .nil .nil) .nil)) (.node [v291,v292,v1,v157,v4,v5] (.node [v291,v292,v1,v3,v4,v5] (.node [v291,v394,v1,v3,v4,v5] .nil .nil) .nil) (.node [v395,v290,v0,v3,v4,v5] (.node [v291,v1,v24,v3,v4,v5] .nil .nil) .nil))) (.node [v396,v0,v1,v3,v4,v5] (.node [v48,v0,v1,v3,v4,v5] (.node [v48,v0,v1,v3,v159,v5] (.node [v48,v0,v1,v46,v4,v5] .nil .nil) (.node [v48,v0,v1,v3,v4,v158] .nil .nil)) (.node [v397,v0,v1,v3,v4,v5] (.node [v398,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v399,v0,v1,v3,v4,v5] (.node [v400,v0,v1,v3,v4,v5] (.node [v401,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v31,v0,v1,v2,v3,v4] (.node [v31,v0,v1,v171,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrll : everyKey (rowOK 4 tree_4) tree_5lrlrll = true := by decide +kernel
def tree_5lrlrlr : BinaryTree (List W) := (.node [v52,v0,v1,v4,v5] (.node [v30,v0,v1,v3,v5] (.node [v30,v0,v1,v2,v3,v5] (.node [v31,v0,v1,v3,v4,v309] (.node [v31,v0,v1,v3,v4,v5] .nil .nil) (.node [v30,v0,v1,v221,v3,v5] .nil .nil)) (.node [v30,v0,v1,v3,v311,v5] (.node [v30,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v52,v0,v1,v2,v4,v5] (.node [v52,v0,v1,v402,v4,v5] (.node [v403,v13,v1,v2,v4,v5] .nil .nil) .nil) (.node [v52,v0,v1,v404,v4,v5] (.node [v52,v0,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v290,v0,v405,v3,v4,v5] (.node [v406,v0,v1,v2,v3,v5] (.node [v407,v0,v1,v2,v3,v4] (.node [v408,v0,v1,v2,v3,v5] .nil .nil) (.node [v409,v0,v1,v95,v4,v5] .nil .nil)) (.node [v290,v19,v0,v3,v4,v5] (.node [v410,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v56,v13,v1,v4,v5,v207] (.node [v56,v55,v3,v4,v5,v207] (.node [v293,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v56,v57,v3,v4,v5,v207] (.node [v56,v0,v57,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlr : everyKey (rowOK 4 tree_4) tree_5lrlrlr = true := by decide +kernel
def tree_5lrlrl : BinaryTree (List W) := .node [v31,v0,v1,v3,v4] tree_5lrlrll tree_5lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by
  change (_ && everyKey _ tree_5lrlrll && everyKey _ tree_5lrlrlr) = true
  rw [ok_tree_5lrlrll, ok_tree_5lrlrlr]
  decide +kernel
def tree_5lrlrrl : BinaryTree (List W) := (.node [v342,v76,v0,v2,v4,v5] (.node [v411,v0,v1,v2,v3,v4] (.node [v56,v1,v3,v4,v5,v383] (.node [v56,v1,v3,v156,v5,v207] (.node [v56,v1,v64,v4,v5,v207] .nil .nil) (.node [v56,v1,v3,v4,v155,v207] .nil .nil)) (.node [v412,v0,v1,v2,v3,v4] (.node [v56,v1,v3,v4,v5,v207] .nil .nil) .nil)) (.node [v413,v0,v1,v2,v4,v103] (.node [v413,v0,v146,v2,v4,v5] (.node [v414,v13,v1,v2,v4,v5] .nil .nil) .nil) (.node [v413,v0,v1,v95,v4,v5] (.node [v413,v0,v1,v2,v105,v5] .nil .nil) .nil))) (.node [v342,v0,v1,v2,v61,v5] (.node [v342,v0,v415,v2,v4,v5] (.node [v342,v0,v53,v2,v4,v5] (.node [v342,v0,v146,v2,v4,v5] .nil .nil) (.node [v342,v0,v416,v2,v4,v5] .nil .nil)) (.node [v342,v0,v1,v2,v4,v103] (.node [v342,v0,v1,v2,v4,v58] .nil .nil) .nil)) (.node [v417,v0,v1,v2,v4,v5] (.node [v342,v0,v1,v95,v4,v5] (.node [v342,v0,v1,v2,v105,v5] .nil .nil) .nil) (.node [v418,v0,v1,v2,v4,v5] (.node [v419,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrl : everyKey (rowOK 4 tree_4) tree_5lrlrrl = true := by decide +kernel
def tree_5lrlrrr : BinaryTree (List W) := (.node [v62,v0,v106,v2,v130,v5] (.node [v63,v0,v1,v2,v70,v5] (.node [v63,v0,v1,v80,v2,v4] (.node [v63,v65,v0,v1,v2,v5] (.node [v420,v0,v1,v2,v4,v5] .nil .nil) (.node [v63,v0,v111,v2,v4,v125] .nil .nil)) (.node [v63,v0,v1,v2,v4,v354] (.node [v63,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v421,v0,v1,v2,v4,v5] (.node [v422,v0,v1,v2,v4,v5] (.node [v423,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v62,v71,v0,v1,v2,v4] (.node [v424,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v425,v0,v1,v2,v3,v115] (.node [v62,v0,v1,v2,v4,v79] (.node [v62,v0,v1,v2,v4,v5] (.node [v62,v0,v1,v81,v2,v5] .nil .nil) .nil) (.node [v426,v0,v1,v2,v4,v5] (.node [v62,v0,v1,v2,v373,v5] .nil .nil) .nil)) (.node [v230,v0,v1,v2,v3,v79] (.node [v230,v0,v427,v2,v3,v5] (.node [v230,v17,v0,v2,v3,v5] .nil .nil) .nil) (.node [v65,v13,v0,v1,v2,v5] (.node [v428,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrr : everyKey (rowOK 4 tree_4) tree_5lrlrrr = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := .node [v429,v0,v1,v2,v4,v5] tree_5lrlrrl tree_5lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by
  change (_ && everyKey _ tree_5lrlrrl && everyKey _ tree_5lrlrrr) = true
  rw [ok_tree_5lrlrrl, ok_tree_5lrlrrr]
  decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v56,v1,v24,v3,v4,v5] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v35,v13,v0,v1,v4,v5] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrlll : BinaryTree (List W) := (.node [v294,v2,v22,v3,v4,v5] (.node [v294,v13,v295,v2,v4,v5] (.node [v177,v0,v430,v2,v3,v4] (.node [v65,v0,v1,v2,v67,v5] (.node [v65,v0,v1,v2,v3,v5] .nil .nil) (.node [v177,v15,v0,v2,v3,v4] .nil .nil)) (.node [v431,v0,v2,v3,v4,v5] (.node [v177,v0,v1,v2,v3,v70] .nil .nil) .nil)) (.node [v294,v432,v2,v3,v4,v5] (.node [v294,v0,v43,v3,v4,v5] (.node [v294,v89,v295,v2,v4,v5] .nil .nil) .nil) (.node [v294,v295,v2,v160,v4,v5] (.node [v294,v295,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v433,v0,v2,v3,v4,v5] (.node [v55,v0,v2,v3,v4,v155] (.node [v55,v0,v2,v64,v4,v5] (.node [v55,v13,v0,v2,v4,v5] .nil .nil) (.node [v55,v0,v2,v3,v156,v5] .nil .nil)) (.node [v434,v0,v2,v3,v4,v5] (.node [v55,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v15,v0,v111,v2,v3,v4] (.node [v435,v0,v2,v3,v4,v5] (.node [v436,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v15,v0,v2,v3,v4] (.node [v15,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlll : everyKey (rowOK 4 tree_4) tree_5lrrlll = true := by decide +kernel
def tree_5lrrllr : BinaryTree (List W) := (.node [v76,v0,v437,v2,v4,v5] (.node [v438,v0,v1,v2,v3,v4] (.node [v17,v0,v2,v3,v4,v5] (.node [v17,v0,v106,v2,v3,v5] (.node [v15,v0,v2,v3,v4,v125] .nil .nil) (.node [v17,v0,v1,v2,v3,v5] .nil .nil)) (.node [v17,v0,v2,v3,v5] (.node [v17,v0,v2,v3,v130,v5] .nil .nil) .nil)) (.node [v71,v0,v1,v2,v3,v4] (.node [v71,v0,v106,v2,v3,v130] (.node [v71,v13,v0,v1,v2,v4] .nil .nil) .nil) (.node [v439,v13,v1,v2,v4,v5] (.node [v71,v0,v1,v2,v78,v4] .nil .nil) .nil))) (.node [v19,v0,v88,v3,v4,v5] (.node [v76,v0,v2,v4,v5] (.node [v76,v0,v2,v3,v4,v5] (.node [v76,v0,v1,v2,v4,v5] .nil .nil) (.node [v76,v0,v2,v440,v4,v5] .nil .nil)) (.node [v441,v0,v1,v2,v3,v4] (.node [v442,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v19,v0,v147,v3,v4,v5] (.node [v19,v0,v2,v3,v4,v5] (.node [v19,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v8,v13,v1,v2,v4,v5] (.node [v19,v0,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllr : everyKey (rowOK 4 tree_4) tree_5lrrllr = true := by decide +kernel
def tree_5lrrll : BinaryTree (List W) := .node [v15,v0,v2,v3,v4,v5] tree_5lrrlll tree_5lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by
  change (_ && everyKey _ tree_5lrrlll && everyKey _ tree_5lrrllr) = true
  rw [ok_tree_5lrrlll, ok_tree_5lrrllr]
  decide +kernel
def tree_5lrrlrl : BinaryTree (List W) := (.node [v85,v0,v1,v2,v443,v5] (.node [v85,v0,v53,v2,v4,v5] (.node [v444,v0,v1,v2,v4,v5] (.node [v445,v0,v1,v2,v4,v103] (.node [v446,v0,v1,v2,v105,v5] .nil .nil) (.node [v447,v0,v1,v2,v4,v5] .nil .nil)) (.node [v85,v0,v88,v147,v4,v5] (.node [v448,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v85,v0,v449,v1,v2,v4] (.node [v85,v0,v450,v1,v2,v5] (.node [v85,v0,v77,v1,v4,v5] .nil .nil) .nil) (.node [v85,v0,v1,v2,v4,v451] (.node [v85,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v13,v301,v1,v2,v4,v302] (.node [v13,v101,v0,v1,v2,v5] (.node [v85,v0,v2,v440,v4,v5] (.node [v85,v0,v1,v404,v4,v5] .nil .nil) (.node [v13,v303,v1,v2,v304,v5] .nil .nil)) (.node [v13,v452,v1,v2,v4,v5] (.node [v13,v453,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v13,v0,v148,v1,v2,v4] (.node [v13,v454,v1,v2,v4,v5] (.node [v13,v455,v1,v2,v4,v5] .nil .nil) .nil) (.node [v13,v0,v146,v102,v4,v5] (.node [v13,v0,v88,v147,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrl : everyKey (rowOK 4 tree_4) tree_5lrrlrl = true := by decide +kernel
def tree_5lrrlrr : BinaryTree (List W) := (.node [v13,v0,v102,v1,v4,v103] (.node [v13,v0,v456,v2,v4,v5] (.node [v13,v0,v146,v2,v105,v5] (.node [v13,v0,v146,v2,v4,v5] (.node [v13,v0,v146,v107,v2,v4] .nil .nil) (.node [v13,v0,v146,v2,v4,v103] .nil .nil)) (.node [v13,v0,v53,v2,v4,v5] (.node [v13,v0,v146,v95,v4,v5] .nil .nil) .nil)) (.node [v13,v0,v102,v93,v1,v5] (.node [v13,v0,v457,v2,v4,v5] (.node [v13,v0,v458,v2,v4,v5] .nil .nil) .nil) (.node [v13,v0,v102,v1,v4,v5] (.node [v13,v0,v102,v107,v1,v4] .nil .nil) .nil))) (.node [v13,v0,v459,v1,v4,v5] (.node [v13,v0,v77,v1,v4,v5] (.node [v13,v0,v102,v94,v4,v5] (.node [v13,v0,v102,v1,v105,v5] .nil .nil) .nil) (.node [v13,v0,v460,v1,v4,v5] (.node [v13,v0,v461,v1,v4,v5] .nil .nil) .nil)) (.node [v13,v0,v93,v1,v2,v103] (.node [v13,v0,v93,v1,v2,v5] (.node [v13,v0,v93,v107,v1,v2] .nil .nil) .nil) (.node [v13,v0,v93,v2,v94,v5] (.node [v13,v0,v93,v1,v95,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrr : everyKey (rowOK 4 tree_4) tree_5lrrlrr = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := .node [v13,v0,v146,v93,v2,v5] tree_5lrrlrl tree_5lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by
  change (_ && everyKey _ tree_5lrrlrl && everyKey _ tree_5lrrlrr) = true
  rw [ok_tree_5lrrlrl, ok_tree_5lrrlrr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v8,v0,v88,v3,v4,v5] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrll : BinaryTree (List W) := (.node [v13,v0,v1,v462,v2,v5] (.node [v13,v0,v463,v2,v4,v5] (.node [v13,v0,v107,v2,v94,v4] (.node [v13,v0,v107,v1,v2,v105] (.node [v13,v0,v107,v1,v2,v4] .nil .nil) (.node [v13,v0,v107,v1,v95,v4] .nil .nil)) (.node [v13,v0,v106,v2,v130,v5] (.node [v13,v0,v464,v1,v2,v4] .nil .nil) .nil)) (.node [v13,v0,v465,v2,v4,v5] (.node [v13,v0,v466,v2,v4,v5] (.node [v13,v0,v111,v2,v4,v125] .nil .nil) .nil) (.node [v13,v0,v1,v81,v2,v5] (.node [v13,v0,v57,v2,v4,v5] .nil .nil) .nil))) (.node [v13,v0,v1,v467,v4,v5] (.node [v13,v0,v1,v468,v2,v4] (.node [v13,v0,v1,v469,v2,v4] (.node [v13,v0,v1,v80,v2,v4] .nil .nil) (.node [v13,v0,v1,v470,v2,v5] .nil .nil)) (.node [v13,v0,v1,v47,v2,v5] (.node [v13,v0,v1,v221,v311,v5] .nil .nil) .nil)) (.node [v13,v0,v1,v471,v4,v5] (.node [v13,v0,v1,v171,v4,v309] (.node [v13,v0,v1,v74,v4,v5] .nil .nil) .nil) (.node [v13,v0,v1,v472,v4,v5] (.node [v13,v0,v1,v69,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrll : everyKey (rowOK 4 tree_4) tree_5lrrrll = true := by decide +kernel
def tree_5lrrrlr : BinaryTree (List W) := (.node [v13,v0,v1,v2,v156,v5] (.node [v13,v0,v1,v2,v473,v4] (.node [v13,v0,v1,v2,v59,v4] (.node [v13,v0,v1,v2,v91,v5] (.node [v13,v0,v1,v2,v51,v4] .nil .nil) (.node [v13,v0,v1,v2,v474,v5] .nil .nil)) (.node [v13,v0,v1,v2,v475,v5] (.node [v13,v0,v1,v2,v476,v4] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v169,v115] (.node [v13,v0,v1,v2,v87,v4] (.node [v13,v0,v1,v2,v75,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v68,v5] (.node [v13,v0,v1,v2,v477,v5] .nil .nil) .nil))) (.node [v13,v0,v1,v2,v4,v132] (.node [v13,v0,v1,v2,v4,v155] (.node [v13,v0,v1,v2,v4,v478] (.node [v13,v0,v1,v2,v159,v5] .nil .nil) (.node [v13,v0,v1,v2,v4,v73] .nil .nil)) (.node [v13,v0,v1,v2,v4,v5] (.node [v13,v0,v1,v2,v4,v158] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v4,v58] (.node [v13,v0,v1,v2,v4,v134] (.node [v13,v0,v1,v2,v4,v131] .nil .nil) .nil) (.node [v13,v0,v1,v2,v4,v479] (.node [v13,v0,v1,v2,v4,v50] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrlr : everyKey (rowOK 4 tree_4) tree_5lrrrlr = true := by decide +kernel
def tree_5lrrrl : BinaryTree (List W) := .node [v13,v0,v1,v43,v4,v5] tree_5lrrrll tree_5lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by
  change (_ && everyKey _ tree_5lrrrll && everyKey _ tree_5lrrrlr) = true
  rw [ok_tree_5lrrrll, ok_tree_5lrrrlr]
  decide +kernel
def tree_5lrrrrl : BinaryTree (List W) := (.node [v13,v0,v1,v2,v480,v5] (.node [v13,v0,v1,v2,v139,v5] (.node [v13,v0,v1,v2,v4,v151] (.node [v13,v0,v1,v2,v4,v481] (.node [v13,v0,v1,v2,v4,v84] .nil .nil) (.node [v13,v0,v1,v2,v4,v103] .nil .nil)) (.node [v13,v0,v1,v2,v4,v44] (.node [v13,v0,v1,v2,v4,v79] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v61,v5] (.node [v13,v0,v1,v2,v137,v5] (.node [v13,v0,v1,v2,v138,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v482,v5] (.node [v13,v0,v1,v2,v49,v5] .nil .nil) .nil))) (.node [v13,v0,v1,v2,v41,v5] (.node [v13,v0,v1,v2,v105,v103] (.node [v13,v0,v1,v2,v483,v5] (.node [v13,v0,v1,v2,v83,v5] .nil .nil) (.node [v13,v0,v1,v2,v105,v5] .nil .nil)) (.node [v13,v0,v1,v2,v70,v5] (.node [v13,v0,v1,v2,v152,v5] .nil .nil) .nil)) (.node [v13,v0,v1,v484,v4,v5] (.node [v13,v0,v1,v145,v4,v5] (.node [v13,v0,v1,v140,v4,v5] .nil .nil) .nil) (.node [v13,v0,v1,v136,v4,v5] (.node [v13,v0,v1,v82,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrrl = true := by decide +kernel
def tree_5lrrrrr : BinaryTree (List W) := (.node [v13,v0,v2,v94,v4,v103] (.node [v13,v0,v485,v2,v4,v5] (.node [v13,v0,v1,v95,v105,v5] (.node [v13,v0,v1,v95,v4,v5] (.node [v13,v0,v1,v486,v4,v5] .nil .nil) (.node [v13,v0,v1,v95,v4,v103] .nil .nil)) (.node [v13,v0,v487,v2,v4,v5] (.node [v13,v0,v488,v2,v4,v5] .nil .nil) .nil)) (.node [v13,v0,v2,v128,v4,v5] (.node [v13,v0,v2,v144,v4,v5] (.node [v13,v0,v60,v2,v4,v5] .nil .nil) .nil) (.node [v13,v0,v2,v94,v4,v5] (.node [v13,v0,v2,v133,v4,v5] .nil .nil) .nil))) (.node [v13,v489,v1,v2,v4,v5] (.node [v13,v490,v1,v2,v4,v5] (.node [v13,v0,v94,v95,v4,v5] (.node [v13,v0,v2,v94,v105,v5] .nil .nil) .nil) (.node [v13,v491,v1,v2,v4,v5] (.node [v13,v492,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v13,v493,v1,v2,v4,v5] (.node [v13,v494,v1,v2,v4,v5] (.node [v13,v135,v1,v2,v4,v5] .nil .nil) .nil) (.node [v13,v146,v2,v495,v4,v5] (.node [v13,v496,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrrr = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := .node [v13,v0,v1,v497,v4,v5] tree_5lrrrrl tree_5lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by
  change (_ && everyKey _ tree_5lrrrrl && everyKey _ tree_5lrrrrr) = true
  rw [ok_tree_5lrrrrl, ok_tree_5lrrrrr]
  decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v13,v0,v1,v2,v4,v498] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v13,v0,v499,v1,v2,v5] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v65,v0,v111,v2,v3,v125] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v500,v0,v1,v2,v4,v5] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rlllll : BinaryTree (List W) := (.node [v501,v0,v1,v2,v4,v5] (.node [v13,v1,v2,v495,v4,v5] (.node [v13,v1,v2,v502,v4,v5] (.node [v13,v107,v1,v2,v495,v4] (.node [v13,v93,v1,v2,v495,v5] .nil .nil) (.node [v13,v1,v2,v503,v4,v5] .nil .nil)) (.node [v13,v1,v2,v504,v4,v5] (.node [v13,v1,v2,v505,v4,v5] .nil .nil) .nil)) (.node [v13,v1,v495,v95,v4,v5] (.node [v13,v1,v2,v495,v105,v5] (.node [v13,v1,v2,v495,v4,v103] .nil .nil) .nil) (.node [v506,v0,v1,v2,v4,v5] (.node [v13,v2,v495,v94,v4,v5] .nil .nil) .nil))) (.node [v507,v0,v1,v2,v4,v5] (.node [v508,v0,v1,v2,v4,v5] (.node [v509,v0,v1,v2,v4,v5] (.node [v510,v0,v1,v2,v4,v5] .nil .nil) (.node [v511,v0,v1,v2,v4,v5] .nil .nil)) (.node [v512,v0,v1,v2,v4,v5] (.node [v513,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v89,v0,v514,v1,v2,v5] (.node [v89,v0,v515,v1,v4,v5] (.node [v89,v0,v146,v2,v4,v5] .nil .nil) .nil) (.node [v89,v0,v1,v2,v4,v5] (.node [v89,v0,v516,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllll : everyKey (rowOK 4 tree_4) tree_5rlllll = true := by decide +kernel
def tree_5rllllr : BinaryTree (List W) := (.node [v90,v0,v1,v2,v142,v5] (.node [v90,v0,v517,v2,v4,v5] (.node [v518,v0,v1,v2,v4,v5] (.node [v89,v0,v1,v519,v4,v5] (.node [v89,v0,v1,v2,v520,v5] .nil .nil) (.node [v89,v0,v2,v440,v4,v5] .nil .nil)) (.node [v521,v0,v1,v2,v4,v5] (.node [v522,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v90,v0,v523,v1,v2,v4] (.node [v90,v0,v524,v1,v2,v5] (.node [v90,v0,v102,v1,v4,v5] .nil .nil) .nil) (.node [v90,v0,v1,v2,v4,v143] (.node [v90,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v525,v0,v1,v2,v4,v5] (.node [v299,v164,v1,v2,v3,v4] (.node [v90,v0,v2,v141,v4,v5] (.node [v90,v0,v1,v404,v4,v5] .nil .nil) (.node [v526,v0,v1,v2,v4,v5] .nil .nil)) (.node [v527,v0,v1,v2,v4,v5] (.node [v528,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v161,v0,v1,v2,v4,v5] (.node [v161,v0,v107,v1,v2,v4] (.node [v161,v101,v0,v1,v2,v5] .nil .nil) .nil) (.node [v161,v0,v1,v2,v152,v5] (.node [v161,v0,v1,v2,v4,v354] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllr : everyKey (rowOK 4 tree_4) tree_5rllllr = true := by decide +kernel
def tree_5rllll : BinaryTree (List W) := .node [v89,v0,v1,v2,v4,v529] tree_5rlllll tree_5rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by
  change (_ && everyKey _ tree_5rlllll && everyKey _ tree_5rllllr) = true
  rw [ok_tree_5rlllll, ok_tree_5rllllr]
  decide +kernel
def tree_5rlllrl : BinaryTree (List W) := (.node [v530,v0,v1,v2,v4,v5] (.node [v531,v0,v1,v2,v4,v5] (.node [v298,v225,v1,v2,v3,v5] (.node [v532,v0,v1,v2,v4,v5] (.node [v533,v0,v1,v2,v4,v5] .nil .nil) (.node [v534,v0,v1,v2,v4,v5] .nil .nil)) (.node [v535,v0,v1,v2,v4,v5] (.node [v536,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v99,v0,v1,v2,v4,v5] (.node [v99,v0,v93,v1,v2,v5] (.node [v99,v0,v148,v1,v2,v4] .nil .nil) .nil) (.node [v99,v0,v1,v2,v373,v5] (.node [v99,v0,v1,v2,v4,v151] .nil .nil) .nil))) (.node [v98,v2,v3,v4,v5,v211] (.node [v537,v0,v1,v2,v4,v5] (.node [v538,v0,v1,v2,v4,v5] (.node [v539,v0,v1,v2,v4,v5] .nil .nil) (.node [v540,v0,v1,v2,v4,v5] .nil .nil)) (.node [v541,v0,v1,v2,v4,v5] (.node [v297,v292,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v542,v0,v1,v2,v3,v115] (.node [v97,v1,v3,v4,v5,v207] (.node [v300,v295,v2,v3,v4,v5] .nil .nil) .nil) (.node [v303,v0,v1,v2,v3,v79] (.node [v303,v0,v1,v2,v3,v151] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrl : everyKey (rowOK 4 tree_4) tree_5rlllrl = true := by decide +kernel
def tree_5rlllrr : BinaryTree (List W) := (.node [v305,v1,v2,v3,v304,v5] (.node [v543,v0,v1,v2,v3,v5] (.node [v303,v1,v2,v3,v544,v5] (.node [v303,v1,v2,v150,v304,v5] (.node [v303,v11,v1,v2,v3,v5] .nil .nil) (.node [v303,v1,v2,v3,v545,v5] .nil .nil)) (.node [v546,v0,v1,v2,v3,v5] (.node [v303,v1,v2,v3,v304,v5] .nil .nil) .nil)) (.node [v547,v0,v1,v2,v3,v5] (.node [v101,v0,v1,v2,v154,v5] (.node [v101,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v548,v0,v1,v2,v3,v5] (.node [v549,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v301,v1,v2,v3,v4,v550] (.node [v301,v551,v1,v2,v3,v4] (.node [v301,v0,v1,v2,v3,v152] (.node [v552,v1,v2,v3,v4,v5] .nil .nil) (.node [v301,v0,v1,v2,v3,v70] .nil .nil)) (.node [v301,v1,v2,v153,v4,v302] (.node [v301,v32,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v306,v1,v2,v3,v4,v302] (.node [v301,v1,v2,v3,v4,v302] (.node [v301,v1,v2,v3,v4,v553] .nil .nil) .nil) (.node [v96,v1,v2,v3,v4,v5] (.node [v554,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrr : everyKey (rowOK 4 tree_4) tree_5rlllrr = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := .node [v303,v555,v1,v2,v3,v5] tree_5rlllrl tree_5rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by
  change (_ && everyKey _ tree_5rlllrl && everyKey _ tree_5rlllrr) = true
  rw [ok_tree_5rlllrl, ok_tree_5rlllrr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v556,v0,v1,v2,v4,v5] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrll : BinaryTree (List W) := (.node [v0,v32,v1,v2,v3,v4] (.node [v0,v557,v1,v2,v3,v4] (.node [v0,v148,v1,v2,v3,v4] (.node [v0,v558,v1,v2,v3,v4] (.node [v559,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v560,v1,v2,v3,v4] .nil .nil)) (.node [v0,v561,v1,v2,v3,v4] (.node [v0,v148,v1,v2,v149,v4] .nil .nil) .nil)) (.node [v0,v562,v1,v2,v3,v4] (.node [v0,v563,v1,v2,v3,v5] (.node [v0,v564,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v11,v1,v2,v3,v5] (.node [v0,v135,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v0,v88,v75,v147,v3,v5] (.node [v0,v88,v1,v87,v3,v4] (.node [v0,v88,v1,v51,v3,v4] (.node [v0,v88,v1,v47,v3,v5] .nil .nil) (.node [v0,v88,v1,v75,v3,v5] .nil .nil)) (.node [v0,v88,v565,v3,v4,v5] (.node [v0,v88,v566,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v88,v567,v3,v4,v5] (.node [v0,v88,v87,v147,v3,v4] (.node [v0,v88,v568,v3,v4,v5] .nil .nil) .nil) (.node [v0,v88,v569,v3,v4,v5] (.node [v0,v88,v570,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrll : everyKey (rowOK 4 tree_4) tree_5rllrll = true := by decide +kernel
def tree_5rllrlr : BinaryTree (List W) := (.node [v0,v146,v3,v95,v4,v5] (.node [v0,v146,v107,v2,v3,v4] (.node [v0,v517,v2,v3,v4,v5] (.node [v0,v88,v3,v4,v5,v571] (.node [v0,v88,v147,v86,v4,v5] .nil .nil) (.node [v0,v88,v440,v404,v4,v5] .nil .nil)) (.node [v0,v146,v93,v2,v3,v5] (.node [v0,v146,v102,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v146,v2,v3,v105,v5] (.node [v0,v146,v2,v3,v4,v103] (.node [v0,v146,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v146,v2,v440,v4,v5] (.node [v0,v146,v2,v94,v4,v5] .nil .nil) .nil))) (.node [v0,v53,v2,v440,v4,v5] (.node [v0,v53,v2,v3,v4,v5] (.node [v0,v53,v2,v91,v3,v5] (.node [v0,v307,v2,v3,v4,v5] .nil .nil) (.node [v0,v53,v2,v59,v3,v4] .nil .nil)) (.node [v0,v53,v2,v3,v61,v5] (.node [v0,v53,v2,v3,v4,v58] .nil .nil) .nil)) (.node [v0,v572,v2,v3,v4,v5] (.node [v0,v456,v2,v3,v4,v5] (.node [v0,v53,v3,v404,v4,v5] .nil .nil) .nil) (.node [v0,v573,v2,v3,v4,v5] (.node [v0,v458,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlr : everyKey (rowOK 4 tree_4) tree_5rllrlr = true := by decide +kernel
def tree_5rllrl : BinaryTree (List W) := .node [v0,v88,v147,v3,v4,v5] tree_5rllrll tree_5rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by
  change (_ && everyKey _ tree_5rllrll && everyKey _ tree_5rllrlr) = true
  rw [ok_tree_5rllrll, ok_tree_5rllrlr]
  decide +kernel
def tree_5rllrrl : BinaryTree (List W) := (.node [v0,v77,v1,v81,v3,v5] (.node [v0,v102,v1,v95,v4,v5] (.node [v0,v102,v1,v3,v4,v5] (.node [v0,v102,v93,v1,v3,v5] (.node [v0,v515,v1,v3,v4,v5] .nil .nil) (.node [v0,v102,v107,v1,v3,v4] .nil .nil)) (.node [v0,v102,v1,v3,v105,v5] (.node [v0,v102,v1,v3,v4,v103] .nil .nil) .nil)) (.node [v0,v308,v1,v3,v4,v5] (.node [v0,v102,v3,v94,v4,v5] (.node [v0,v102,v1,v404,v4,v5] .nil .nil) .nil) (.node [v0,v574,v1,v3,v4,v5] (.node [v0,v575,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v461,v1,v3,v4,v5] (.node [v0,v77,v1,v3,v83,v5] (.node [v0,v77,v1,v3,v4,v5] (.node [v0,v77,v1,v80,v3,v4] .nil .nil) (.node [v0,v77,v1,v3,v4,v84] .nil .nil)) (.node [v0,v77,v3,v440,v4,v5] (.node [v0,v77,v1,v404,v4,v5] .nil .nil) .nil)) (.node [v0,v576,v1,v3,v4,v5] (.node [v0,v460,v1,v3,v4,v5] (.node [v0,v577,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v450,v1,v2,v3,v5] (.node [v0,v459,v1,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrl : everyKey (rowOK 4 tree_4) tree_5rllrrl = true := by decide +kernel
def tree_5rllrrr : BinaryTree (List W) := (.node [v0,v516,v1,v2,v3,v4] (.node [v0,v93,v1,v3,v95,v5] (.node [v0,v93,v1,v2,v3,v103] (.node [v0,v93,v107,v1,v2,v3] (.node [v0,v514,v1,v2,v3,v5] .nil .nil) (.node [v0,v93,v1,v2,v3,v5] .nil .nil)) (.node [v0,v93,v1,v2,v373,v5] (.node [v0,v93,v1,v2,v105,v5] .nil .nil) .nil)) (.node [v0,v578,v1,v2,v4,v5] (.node [v0,v499,v1,v2,v3,v5] (.node [v0,v93,v2,v3,v94,v5] .nil .nil) .nil) (.node [v0,v523,v1,v2,v3,v4] (.node [v0,v449,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v107,v2,v3,v94,v4] (.node [v0,v107,v1,v2,v4,v103] (.node [v0,v107,v1,v2,v3,v105] (.node [v0,v107,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v107,v1,v3,v95,v4] (.node [v0,v107,v1,v2,v4,v354] .nil .nil) .nil)) (.node [v0,v579,v1,v2,v4,v5] (.node [v0,v580,v1,v2,v4,v5] (.node [v0,v581,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v464,v1,v2,v3,v4] (.node [v0,v582,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrr : everyKey (rowOK 4 tree_4) tree_5rllrrr = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := .node [v0,v524,v1,v2,v3,v5] tree_5rllrrl tree_5rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by
  change (_ && everyKey _ tree_5rllrrl && everyKey _ tree_5rllrrr) = true
  rw [ok_tree_5rllrrl, ok_tree_5rllrrr]
  decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v457,v2,v3,v4,v5] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v583,v1,v2,v3,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrlll : BinaryTree (List W) := (.node [v0,v106,v2,v3,v130,v79] (.node [v0,v106,v74,v3,v130,v5] (.node [v0,v106,v1,v74,v3,v5] (.node [v0,v276,v2,v440,v4,v5] (.node [v0,v437,v2,v440,v4,v5] .nil .nil) (.node [v0,v584,v2,v440,v4,v5] .nil .nil)) (.node [v0,v106,v585,v2,v3,v5] (.node [v0,v106,v1,v2,v3,v73] .nil .nil) .nil)) (.node [v0,v106,v2,v3,v113,v5] (.node [v0,v106,v2,v3,v73,v130] (.node [v0,v106,v2,v568,v3,v5] .nil .nil) .nil) (.node [v0,v106,v2,v3,v130,v5] (.node [v0,v106,v2,v3,v586,v5] .nil .nil) .nil))) (.node [v0,v111,v1,v2,v3,v68] (.node [v0,v587,v2,v3,v4,v5] (.node [v0,v588,v1,v221,v3,v5] (.node [v0,v106,v2,v78,v130,v5] .nil .nil) (.node [v0,v463,v2,v3,v4,v5] .nil .nil)) (.node [v0,v111,v1,v69,v3,v4] (.node [v0,v589,v2,v440,v4,v5] .nil .nil) .nil)) (.node [v0,v111,v2,v567,v3,v4] (.node [v0,v111,v69,v3,v4,v125] (.node [v0,v111,v590,v2,v3,v4] .nil .nil) .nil) (.node [v0,v111,v2,v3,v4,v113] (.node [v0,v111,v2,v3,v68,v125] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlll : everyKey (rowOK 4 tree_4) tree_5rlrlll = true := by decide +kernel
def tree_5rlrllr : BinaryTree (List W) := (.node [v0,v591,v2,v3,v4,v5] (.node [v0,v592,v2,v440,v4,v5] (.node [v0,v593,v1,v171,v3,v4] (.node [v0,v111,v2,v3,v70,v125] (.node [v0,v111,v2,v3,v4,v125] .nil .nil) (.node [v0,v111,v2,v67,v4,v125] .nil .nil)) (.node [v0,v594,v2,v3,v4,v5] (.node [v0,v466,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v6,v2,v3,v130,v5] (.node [v0,v6,v2,v3,v4,v125] (.node [v0,v6,v1,v2,v3,v169] .nil .nil) .nil) (.node [v0,v465,v2,v3,v4,v5] (.node [v0,v595,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v596,v2,v3,v4,v5] (.node [v0,v57,v2,v3,v4,v5] (.node [v0,v57,v2,v3,v156,v5] (.node [v0,v57,v2,v64,v4,v5] .nil .nil) (.node [v0,v57,v2,v3,v4,v155] .nil .nil)) (.node [v0,v597,v2,v3,v4,v5] (.node [v0,v57,v3,v404,v4,v5] .nil .nil) .nil)) (.node [v0,v598,v2,v3,v4,v5] (.node [v0,v599,v2,v3,v4,v5] (.node [v0,v600,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v601,v2,v3,v4,v5] (.node [v0,v602,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllr : everyKey (rowOK 4 tree_4) tree_5rlrllr = true := by decide +kernel
def tree_5rlrll : BinaryTree (List W) := .node [v0,v111,v2,v3,v4,v603] tree_5rlrlll tree_5rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by
  change (_ && everyKey _ tree_5rlrlll && everyKey _ tree_5rlrllr) = true
  rw [ok_tree_5rlrlll, ok_tree_5rlrllr]
  decide +kernel
def tree_5rlrlrl : BinaryTree (List W) := (.node [v0,v1,v604,v2,v3,v4] (.node [v0,v1,v81,v2,v3,v84] (.node [v0,v1,v605,v2,v3,v5] (.node [v0,v1,v606,v2,v3,v5] (.node [v0,v1,v607,v2,v3,v5] .nil .nil) (.node [v0,v1,v310,v2,v3,v5] .nil .nil)) (.node [v0,v1,v81,v2,v3,v5] (.node [v0,v1,v81,v80,v2,v3] .nil .nil) .nil)) (.node [v0,v1,v462,v2,v3,v5] (.node [v0,v1,v81,v82,v3,v5] (.node [v0,v1,v81,v2,v373,v5] .nil .nil) .nil) (.node [v0,v1,v608,v2,v4,v5] (.node [v0,v1,v609,v2,v3,v5] .nil .nil) .nil))) (.node [v0,v1,v469,v2,v3,v4] (.node [v0,v1,v80,v2,v3,v83] (.node [v0,v1,v610,v2,v3,v4] (.node [v0,v1,v312,v2,v3,v4] .nil .nil) (.node [v0,v1,v80,v2,v3,v4] .nil .nil)) (.node [v0,v1,v80,v82,v3,v4] (.node [v0,v1,v80,v2,v4,v354] .nil .nil) .nil)) (.node [v0,v1,v24,v3,v4,v5] (.node [v0,v1,v611,v2,v3,v4] (.node [v0,v1,v612,v2,v4,v5] .nil .nil) .nil) (.node [v0,v1,v470,v2,v3,v5] (.node [v0,v1,v613,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrl : everyKey (rowOK 4 tree_4) tree_5rlrlrl = true := by decide +kernel
def tree_5rlrlrr : BinaryTree (List W) := (.node [v0,v1,v221,v3,v614,v5] (.node [v0,v1,v221,v2,v3,v50] (.node [v0,v1,v273,v404,v4,v5] (.node [v0,v1,v402,v95,v4,v5] (.node [v0,v1,v468,v2,v3,v4] .nil .nil) (.node [v0,v1,v402,v404,v4,v5] .nil .nil)) (.node [v0,v1,v615,v2,v3,v115] (.node [v0,v1,v616,v404,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v221,v617,v3,v5] (.node [v0,v1,v221,v2,v78,v5] (.node [v0,v1,v221,v2,v3,v79] .nil .nil) .nil) (.node [v0,v1,v221,v618,v3,v5] (.node [v0,v1,v221,v619,v3,v5] .nil .nil) .nil))) (.node [v0,v1,v47,v2,v3,v5] (.node [v0,v1,v620,v2,v3,v5] (.node [v0,v1,v221,v3,v311,v5] (.node [v0,v1,v221,v3,v621,v5] .nil .nil) .nil) (.node [v0,v1,v622,v2,v3,v5] (.node [v0,v1,v623,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v7,v3,v4,v5] (.node [v0,v1,v624,v3,v4,v5] (.node [v0,v1,v625,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v626,v3,v4,v5] (.node [v0,v1,v467,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrr : everyKey (rowOK 4 tree_4) tree_5rlrlrr = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := .node [v0,v1,v627,v2,v3,v4] tree_5rlrlrl tree_5rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by
  change (_ && everyKey _ tree_5rlrlrl && everyKey _ tree_5rlrlrr) = true
  rw [ok_tree_5rlrlrl, ok_tree_5rlrlrr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v1,v628,v2,v3,v4] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrll : BinaryTree (List W) := (.node [v0,v1,v171,v3,v4,v629] (.node [v0,v1,v171,v2,v3,v49] (.node [v0,v1,v630,v3,v4,v5] (.node [v0,v1,v74,v3,v5,v115] (.node [v0,v1,v74,v3,v4,v5] .nil .nil) (.node [v0,v1,v631,v3,v4,v5] .nil .nil)) (.node [v0,v1,v632,v3,v4,v5] (.node [v0,v1,v633,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v171,v634,v3,v4] (.node [v0,v1,v171,v2,v67,v4] (.node [v0,v1,v171,v2,v3,v70] .nil .nil) .nil) (.node [v0,v1,v171,v635,v3,v4] (.node [v0,v1,v171,v636,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v69,v3,v4,v5] (.node [v0,v1,v471,v3,v4,v5] (.node [v0,v1,v171,v3,v4,v309] (.node [v0,v1,v171,v3,v4,v637] .nil .nil) (.node [v0,v1,v638,v3,v4,v5] .nil .nil)) (.node [v0,v1,v69,v3,v68,v5] (.node [v0,v1,v639,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v640,v3,v4,v5] (.node [v0,v1,v641,v3,v4,v5] (.node [v0,v1,v69,v3,v4,v115] .nil .nil) .nil) (.node [v0,v1,v642,v3,v4,v5] (.node [v0,v1,v643,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrll : everyKey (rowOK 4 tree_4) tree_5rlrrll = true := by decide +kernel
def tree_5rlrrlr : BinaryTree (List W) := (.node [v0,v1,v644,v3,v4,v5] (.node [v0,v1,v645,v3,v4,v5] (.node [v0,v1,v43,v3,v159,v5] (.node [v0,v1,v646,v3,v4,v5] (.node [v0,v1,v472,v3,v4,v5] .nil .nil) (.node [v0,v1,v43,v46,v4,v5] .nil .nil)) (.node [v0,v1,v43,v3,v4,v5] (.node [v0,v1,v43,v3,v4,v158] .nil .nil) .nil)) (.node [v0,v1,v647,v3,v4,v5] (.node [v0,v1,v648,v3,v4,v5] (.node [v0,v1,v649,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v650,v3,v4,v5] (.node [v0,v1,v651,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v652,v3,v4] (.node [v0,v1,v2,v653,v3,v4] (.node [v0,v1,v654,v3,v4,v5] (.node [v0,v1,v655,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v656,v3,v4] .nil .nil)) (.node [v0,v1,v2,v51,v3,v4] (.node [v0,v1,v2,v657,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v91,v59,v3] (.node [v0,v1,v2,v314,v3,v5] (.node [v0,v1,v2,v658,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v91,v3,v58] (.node [v0,v1,v2,v91,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrlr : everyKey (rowOK 4 tree_4) tree_5rlrrlr = true := by decide +kernel
def tree_5rlrrl : BinaryTree (List W) := .node [v0,v1,v659,v3,v4,v5] tree_5rlrrll tree_5rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by
  change (_ && everyKey _ tree_5rlrrll && everyKey _ tree_5rlrrlr) = true
  rw [ok_tree_5rlrrll, ok_tree_5rlrrlr]
  decide +kernel
def tree_5rlrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v660,v3,v5] (.node [v0,v1,v2,v661,v3,v4] (.node [v0,v1,v2,v59,v3,v4] (.node [v0,v1,v2,v662,v3,v4] (.node [v0,v1,v2,v663,v3,v5] .nil .nil) (.node [v0,v1,v2,v313,v3,v4] .nil .nil)) (.node [v0,v1,v2,v476,v3,v4] (.node [v0,v1,v2,v59,v3,v61] .nil .nil) .nil)) (.node [v0,v1,v2,v664,v4,v5] (.node [v0,v1,v2,v665,v4,v5] (.node [v0,v1,v2,v666,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v667,v3,v5] (.node [v0,v1,v2,v668,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v669,v3,v5] (.node [v0,v1,v2,v475,v3,v5] (.node [v0,v1,v2,v670,v3,v4] (.node [v0,v1,v2,v671,v3,v4] .nil .nil) (.node [v0,v1,v2,v672,v3,v5] .nil .nil)) (.node [v0,v1,v2,v473,v3,v4] (.node [v0,v1,v2,v673,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v75,v87,v3] (.node [v0,v1,v2,v674,v3,v5] (.node [v0,v1,v2,v675,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v676,v3,v5] (.node [v0,v1,v2,v75,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrl : everyKey (rowOK 4 tree_4) tree_5rlrrrl = true := by decide +kernel
def tree_5rlrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v677,v373,v5] (.node [v0,v1,v2,v678,v3,v4] (.node [v0,v1,v2,v679,v3,v4] (.node [v0,v1,v2,v680,v3,v4] (.node [v0,v1,v2,v681,v3,v5] .nil .nil) (.node [v0,v1,v2,v682,v3,v4] .nil .nil)) (.node [v0,v1,v2,v683,v3,v4] (.node [v0,v1,v2,v87,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v370,v373,v5] (.node [v0,v1,v2,v370,v105,v5] (.node [v0,v1,v2,v684,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v685,v373,v5] (.node [v0,v1,v2,v370,v373,v44] .nil .nil) .nil))) (.node [v0,v1,v2,v150,v4,v5] (.node [v0,v1,v2,v686,v4,v5] (.node [v0,v1,v2,v687,v4,v5] (.node [v0,v1,v2,v688,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v689,v4,v5] (.node [v0,v1,v2,v690,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v150,v373,v5] (.node [v0,v1,v2,v150,v105,v5] (.node [v0,v1,v2,v150,v4,v691] .nil .nil) .nil) (.node [v0,v1,v2,v692,v4,v5] (.node [v0,v1,v2,v693,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrr : everyKey (rowOK 4 tree_4) tree_5rlrrrr = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := .node [v0,v1,v2,v694,v3,v5] tree_5rlrrrl tree_5rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by
  change (_ && everyKey _ tree_5rlrrrl && everyKey _ tree_5rlrrrr) = true
  rw [ok_tree_5rlrrrl, ok_tree_5rlrrrr]
  decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v2,v474,v3,v5] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v74,v3,v4,v73] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v437,v2,v94,v4,v5] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrllll : BinaryTree (List W) := (.node [v0,v1,v2,v153,v695,v5] (.node [v0,v1,v2,v696,v4,v5] (.node [v0,v1,v2,v697,v4,v354] (.node [v0,v1,v2,v353,v4,v354] (.node [v0,v1,v2,v353,v4,v103] .nil .nil) (.node [v0,v1,v2,v353,v41,v354] .nil .nil)) (.node [v0,v1,v2,v698,v4,v5] (.node [v0,v1,v2,v699,v4,v354] .nil .nil) .nil)) (.node [v0,v1,v2,v153,v4,v5] (.node [v0,v1,v2,v700,v4,v5] (.node [v0,v1,v2,v701,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v153,v4,v354] (.node [v0,v1,v2,v153,v4,v103] .nil .nil) .nil))) (.node [v0,v1,v2,v702,v4,v5] (.node [v0,v1,v2,v703,v4,v354] (.node [v0,v1,v2,v704,v4,v5] (.node [v0,v1,v2,v705,v4,v5] .nil .nil) (.node [v0,v1,v2,v706,v4,v5] .nil .nil)) (.node [v0,v1,v2,v707,v4,v5] (.node [v0,v1,v2,v703,v373,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v64,v4,v5] (.node [v0,v1,v2,v64,v4,v155] (.node [v0,v1,v2,v64,v156,v5] .nil .nil) .nil) (.node [v0,v1,v2,v708,v4,v5] (.node [v0,v1,v2,v709,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllll : everyKey (rowOK 4 tree_4) tree_5rrllll = true := by decide +kernel
def tree_5rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v710,v5] (.node [v0,v1,v2,v711,v4,v5] (.node [v0,v1,v2,v712,v4,v5] (.node [v0,v1,v2,v46,v4,v158] (.node [v0,v1,v2,v46,v159,v5] .nil .nil) (.node [v0,v1,v2,v46,v4,v5] .nil .nil)) (.node [v0,v1,v2,v713,v4,v5] (.node [v0,v1,v2,v714,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v715,v4,v5] (.node [v0,v1,v2,v716,v4,v5] (.node [v0,v1,v2,v717,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v718,v4,v5] (.node [v0,v1,v2,v719,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v169,v79] (.node [v0,v1,v2,v3,v720,v5] (.node [v0,v1,v2,v3,v721,v5] (.node [v0,v1,v2,v3,v722,v4] .nil .nil) (.node [v0,v1,v2,v3,v723,v4] .nil .nil)) (.node [v0,v1,v2,v3,v169,v70] (.node [v0,v1,v2,v3,v724,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v725,v115] (.node [v0,v1,v2,v3,v726,v115] (.node [v0,v1,v2,v3,v169,v115] .nil .nil) .nil) (.node [v0,v1,v2,v3,v727,v5] (.node [v0,v1,v2,v3,v477,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllr : everyKey (rowOK 4 tree_4) tree_5rrlllr = true := by decide +kernel
def tree_5rrlll : BinaryTree (List W) := .node [v0,v1,v2,v728,v4,v5] tree_5rrllll tree_5rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by
  change (_ && everyKey _ tree_5rrllll && everyKey _ tree_5rrlllr) = true
  rw [ok_tree_5rrllll, ok_tree_5rrlllr]
  decide +kernel
def tree_5rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v156,v155] (.node [v0,v1,v2,v3,v729,v5] (.node [v0,v1,v2,v3,v730,v5] (.node [v0,v1,v2,v3,v68,v115] (.node [v0,v1,v2,v3,v68,v79] .nil .nil) (.node [v0,v1,v2,v3,v731,v5] .nil .nil)) (.node [v0,v1,v2,v3,v732,v5] (.node [v0,v1,v2,v3,v733,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v734,v115] (.node [v0,v1,v2,v3,v735,v5] (.node [v0,v1,v2,v3,v736,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v737,v5] (.node [v0,v1,v2,v3,v738,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v739,v5] (.node [v0,v1,v2,v3,v740,v5] (.node [v0,v1,v2,v3,v741,v5] (.node [v0,v1,v2,v3,v156,v5] .nil .nil) (.node [v0,v1,v2,v3,v742,v5] .nil .nil)) (.node [v0,v1,v2,v3,v159,v5] (.node [v0,v1,v2,v3,v159,v158] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v743,v5] (.node [v0,v1,v2,v3,v744,v5] (.node [v0,v1,v2,v3,v745,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v746,v5] (.node [v0,v1,v2,v3,v747,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrl : everyKey (rowOK 4 tree_4) tree_5rrllrl = true := by decide +kernel
def tree_5rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v748] (.node [v0,v1,v2,v3,v4,v749] (.node [v0,v1,v2,v3,v4,v478] (.node [v0,v1,v2,v3,v750,v5] (.node [v0,v1,v2,v3,v751,v5] .nil .nil) (.node [v0,v1,v2,v3,v752,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v73] (.node [v0,v1,v2,v3,v4,v753] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v754] (.node [v0,v1,v2,v3,v4,v755] (.node [v0,v1,v2,v3,v4,v756] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v757] (.node [v0,v1,v2,v3,v4,v758] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v759] (.node [v0,v1,v2,v3,v4,v760] (.node [v0,v1,v2,v3,v4,v155] (.node [v0,v1,v2,v3,v4,v761] .nil .nil) (.node [v0,v1,v2,v3,v4,v762] .nil .nil)) (.node [v0,v1,v2,v3,v4,v158] (.node [v0,v1,v2,v3,v4,v763] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v764] (.node [v0,v1,v2,v3,v4,v765] (.node [v0,v1,v2,v3,v4,v766] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v767] (.node [v0,v1,v2,v3,v4,v768] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrr : everyKey (rowOK 4 tree_4) tree_5rrllrr = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := .node [v0,v1,v2,v3,v769,v5] tree_5rrllrl tree_5rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by
  change (_ && everyKey _ tree_5rrllrl && everyKey _ tree_5rrllrr) = true
  rw [ok_tree_5rrllrl, ok_tree_5rrllrr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v68,v5] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v770] (.node [v0,v1,v2,v3,v4,v771] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v772] (.node [v0,v1,v2,v3,v4,v773] .nil .nil) (.node [v0,v1,v2,v3,v4,v774] .nil .nil)) (.node [v0,v1,v2,v3,v4,v775] (.node [v0,v1,v2,v3,v4,v776] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v777] (.node [v0,v1,v2,v3,v4,v778] (.node [v0,v1,v2,v3,v4,v779] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v780] (.node [v0,v1,v2,v3,v4,v781] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v782] (.node [v0,v1,v2,v3,v4,v783] (.node [v0,v1,v2,v3,v4,v784] (.node [v0,v1,v2,v3,v4,v785] .nil .nil) (.node [v0,v1,v2,v3,v4,v132] .nil .nil)) (.node [v0,v1,v2,v3,v4,v786] (.node [v0,v1,v2,v3,v4,v787] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v788] (.node [v0,v1,v2,v3,v4,v789] (.node [v0,v1,v2,v3,v4,v790] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v131] (.node [v0,v1,v2,v3,v4,v791] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrll : everyKey (rowOK 4 tree_4) tree_5rrlrll = true := by decide +kernel
def tree_5rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v481] (.node [v0,v1,v2,v3,v4,v792] (.node [v0,v1,v2,v3,v4,v58] (.node [v0,v1,v2,v3,v4,v793] (.node [v0,v1,v2,v3,v4,v794] .nil .nil) (.node [v0,v1,v2,v3,v4,v134] .nil .nil)) (.node [v0,v1,v2,v3,v4,v50] (.node [v0,v1,v2,v3,v4,v795] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v796] (.node [v0,v1,v2,v3,v4,v479] (.node [v0,v1,v2,v3,v4,v797] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v84] (.node [v0,v1,v2,v3,v4,v498] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v798] (.node [v0,v1,v2,v3,v4,v143] (.node [v0,v1,v2,v3,v4,v103] (.node [v0,v1,v2,v3,v4,v451] .nil .nil) (.node [v0,v1,v2,v3,v4,v529] .nil .nil)) (.node [v0,v1,v2,v3,v4,v799] (.node [v0,v1,v2,v3,v4,v800] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v801] (.node [v0,v1,v2,v3,v4,v802] (.node [v0,v1,v2,v3,v4,v151] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v803] (.node [v0,v1,v2,v3,v4,v79] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlr : everyKey (rowOK 4 tree_4) tree_5rrlrlr = true := by decide +kernel
def tree_5rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v804] tree_5rrlrll tree_5rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by
  change (_ && everyKey _ tree_5rrlrll && everyKey _ tree_5rrlrlr) = true
  rw [ok_tree_5rrlrll, ok_tree_5rrlrlr]
  decide +kernel
def tree_5rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v805,v5] (.node [v0,v1,v2,v3,v4,v806] (.node [v0,v1,v2,v3,v4,v807] (.node [v0,v1,v2,v3,v4,v808] (.node [v0,v1,v2,v3,v4,v809] .nil .nil) (.node [v0,v1,v2,v3,v4,v44] .nil .nil)) (.node [v0,v1,v2,v3,v4,v691] (.node [v0,v1,v2,v3,v4,v810] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v811,v5] (.node [v0,v1,v2,v3,v4,v812] (.node [v0,v1,v2,v3,v4,v315] .nil .nil) .nil) (.node [v0,v1,v2,v3,v813,v5] (.node [v0,v1,v2,v3,v814,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v815,v5] (.node [v0,v1,v2,v3,v816,v5] (.node [v0,v1,v2,v3,v817,v5] (.node [v0,v1,v2,v3,v818,v5] .nil .nil) (.node [v0,v1,v2,v3,v819,v5] .nil .nil)) (.node [v0,v1,v2,v3,v820,v5] (.node [v0,v1,v2,v3,v821,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v822,v5] (.node [v0,v1,v2,v3,v823,v5] (.node [v0,v1,v2,v3,v139,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v824,v5] (.node [v0,v1,v2,v3,v825,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrl : everyKey (rowOK 4 tree_4) tree_5rrlrrl = true := by decide +kernel
def tree_5rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v49,v5] (.node [v0,v1,v2,v3,v826,v5] (.node [v0,v1,v2,v3,v138,v5] (.node [v0,v1,v2,v3,v827,v5] (.node [v0,v1,v2,v3,v828,v5] .nil .nil) (.node [v0,v1,v2,v3,v829,v5] .nil .nil)) (.node [v0,v1,v2,v3,v830,v5] (.node [v0,v1,v2,v3,v831,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v61,v58] (.node [v0,v1,v2,v3,v61,v5] (.node [v0,v1,v2,v3,v137,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v832,v5] (.node [v0,v1,v2,v3,v833,v115] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v83,v5] (.node [v0,v1,v2,v3,v482,v5] (.node [v0,v1,v2,v3,v834,v5] (.node [v0,v1,v2,v3,v835,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v480,v5] (.node [v0,v1,v2,v3,v836,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v443,v5] (.node [v0,v1,v2,v3,v483,v5] (.node [v0,v1,v2,v3,v83,v84] .nil .nil) .nil) (.node [v0,v1,v2,v3,v105,v103] (.node [v0,v1,v2,v3,v105,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrr : everyKey (rowOK 4 tree_4) tree_5rrlrrr = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v837,v5] tree_5rrlrrl tree_5rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by
  change (_ && everyKey _ tree_5rrlrrl && everyKey _ tree_5rrlrrr) = true
  rw [ok_tree_5rrlrrl, ok_tree_5rrlrrr]
  decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v838] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v839] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v113,v115] (.node [v0,v1,v2,v3,v152,v354] (.node [v0,v1,v2,v3,v840,v5] (.node [v0,v1,v2,v3,v841,v5] (.node [v0,v1,v2,v3,v142,v5] .nil .nil) (.node [v0,v1,v2,v3,v842,v115] .nil .nil)) (.node [v0,v1,v2,v3,v152,v5] (.node [v0,v1,v2,v3,v843,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v73,v70] (.node [v0,v1,v2,v3,v844,v5] (.node [v0,v1,v2,v3,v845,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v846,v5] (.node [v0,v1,v2,v3,v73,v115] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v847,v5] (.node [v0,v1,v2,v3,v848,v5] (.node [v0,v1,v2,v3,v70,v125] (.node [v0,v1,v2,v3,v70,v5] .nil .nil) (.node [v0,v1,v2,v3,v70,v354] .nil .nil)) (.node [v0,v1,v2,v3,v849,v5] (.node [v0,v1,v2,v3,v130,v79] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v850,v115] (.node [v0,v1,v2,v3,v851,v115] (.node [v0,v1,v2,v3,v852,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v41,v354] (.node [v0,v1,v2,v3,v41,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlll : everyKey (rowOK 4 tree_4) tree_5rrrlll = true := by decide +kernel
def tree_5rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v853,v4,v5] (.node [v0,v1,v2,v3,v316,v5] (.node [v0,v1,v2,v3,v373,v79] (.node [v0,v1,v2,v3,v695,v5] (.node [v0,v1,v2,v3,v854,v5] .nil .nil) (.node [v0,v1,v2,v3,v373,v151] .nil .nil)) (.node [v0,v1,v2,v3,v855,v5] (.node [v0,v1,v2,v3,v373,v44] .nil .nil) .nil)) (.node [v0,v1,v2,v856,v4,v5] (.node [v0,v1,v2,v857,v4,v5] (.node [v0,v1,v2,v3,v5,v858] .nil .nil) .nil) (.node [v0,v1,v2,v859,v4,v5] (.node [v0,v1,v2,v860,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v861,v4,v5] (.node [v0,v1,v2,v862,v4,v5] (.node [v0,v1,v2,v863,v4,v5] (.node [v0,v1,v2,v864,v4,v5] .nil .nil) (.node [v0,v1,v2,v865,v4,v5] .nil .nil)) (.node [v0,v1,v2,v866,v4,v5] (.node [v0,v1,v2,v867,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v868,v4,v5] (.node [v0,v1,v2,v869,v4,v5] (.node [v0,v1,v2,v870,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v871,v4,v5] (.node [v0,v1,v2,v872,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllr : everyKey (rowOK 4 tree_4) tree_5rrrllr = true := by decide +kernel
def tree_5rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v873,v5] tree_5rrrlll tree_5rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by
  change (_ && everyKey _ tree_5rrrlll && everyKey _ tree_5rrrllr) = true
  rw [ok_tree_5rrrlll, ok_tree_5rrrllr]
  decide +kernel
def tree_5rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v874,v4,v5] (.node [v0,v1,v2,v875,v4,v5] (.node [v0,v1,v2,v223,v373,v5] (.node [v0,v1,v2,v876,v4,v5] (.node [v0,v1,v2,v877,v4,v5] .nil .nil) (.node [v0,v1,v2,v878,v4,v5] .nil .nil)) (.node [v0,v1,v2,v879,v4,v5] (.node [v0,v1,v2,v880,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v149,v4,v151] (.node [v0,v1,v2,v149,v4,v5] (.node [v0,v1,v2,v881,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v167,v4,v354] (.node [v0,v1,v2,v882,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v883,v4,v5] (.node [v0,v1,v2,v154,v152,v5] (.node [v0,v1,v2,v884,v4,v5] (.node [v0,v1,v2,v885,v4,v5] .nil .nil) (.node [v0,v1,v2,v154,v4,v5] .nil .nil)) (.node [v0,v1,v2,v886,v4,v5] (.node [v0,v1,v2,v887,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v888,v4,v5] (.node [v0,v1,v2,v160,v4,v5] (.node [v0,v1,v2,v157,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v889,v4,v5] (.node [v0,v1,v2,v890,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrl : everyKey (rowOK 4 tree_4) tree_5rrrlrl = true := by decide +kernel
def tree_5rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v891,v4,v5] (.node [v0,v1,v2,v892,v4,v5] (.node [v0,v1,v2,v9,v4,v5] (.node [v0,v1,v2,v893,v4,v5] (.node [v0,v1,v2,v894,v4,v5] .nil .nil) (.node [v0,v1,v2,v895,v4,v5] .nil .nil)) (.node [v0,v1,v2,v896,v4,v5] (.node [v0,v1,v2,v86,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v897,v4,v5] (.node [v0,v1,v2,v129,v4,v5] (.node [v0,v1,v2,v898,v373,v5] .nil .nil) .nil) (.node [v0,v1,v2,v78,v4,v79] (.node [v0,v1,v2,v78,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v67,v70,v5] (.node [v0,v1,v2,v899,v4,v354] (.node [v0,v1,v2,v900,v4,v5] (.node [v0,v1,v2,v901,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v67,v4,v5] (.node [v0,v1,v2,v124,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v902,v4,v5] (.node [v0,v1,v2,v903,v4,v5] (.node [v0,v1,v2,v904,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v94,v4,v103] (.node [v0,v1,v2,v905,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrr : everyKey (rowOK 4 tree_4) tree_5rrrlrr = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v906,v4,v5] tree_5rrrlrl tree_5rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by
  change (_ && everyKey _ tree_5rrrlrl && everyKey _ tree_5rrrlrr) = true
  rw [ok_tree_5rrrlrl, ok_tree_5rrrlrr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v907,v4,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrll : BinaryTree (List W) := (.node [v0,v1,v140,v3,v4,v5] (.node [v0,v1,v908,v3,v4,v5] (.node [v0,v1,v2,v440,v105,v5] (.node [v0,v1,v2,v440,v4,v103] (.node [v0,v1,v2,v440,v4,v58] .nil .nil) (.node [v0,v1,v2,v440,v61,v5] .nil .nil)) (.node [v0,v1,v909,v3,v4,v5] (.node [v0,v1,v2,v114,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v910,v3,v4,v5] (.node [v0,v1,v911,v3,v4,v5] (.node [v0,v1,v912,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v913,v3,v4,v5] (.node [v0,v1,v914,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v915,v404,v4,v5] (.node [v0,v1,v916,v3,v4,v5] (.node [v0,v1,v917,v3,v4,v5] (.node [v0,v1,v918,v3,v4,v5] .nil .nil) (.node [v0,v1,v919,v3,v4,v5] .nil .nil)) (.node [v0,v1,v920,v3,v4,v5] (.node [v0,v1,v145,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v484,v3,v4,v5] (.node [v0,v1,v921,v3,v4,v5] (.node [v0,v1,v922,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v82,v3,v4,v84] (.node [v0,v1,v82,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrll : everyKey (rowOK 4 tree_4) tree_5rrrrll = true := by decide +kernel
def tree_5rrrrlr : BinaryTree (List W) := (.node [v0,v1,v440,v95,v4,v5] (.node [v0,v1,v3,v486,v4,v5] (.node [v0,v1,v64,v95,v4,v5] (.node [v0,v1,v923,v3,v4,v5] (.node [v0,v1,v136,v3,v4,v5] .nil .nil) (.node [v0,v1,v924,v3,v4,v5] .nil .nil)) (.node [v0,v1,v3,v497,v4,v5] (.node [v0,v1,v64,v404,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v3,v95,v105,v5] (.node [v0,v1,v3,v95,v4,v103] (.node [v0,v1,v3,v95,v4,v5] .nil .nil) .nil) (.node [v0,v1,v94,v95,v4,v5] (.node [v0,v1,v3,v519,v4,v5] .nil .nil) .nil))) (.node [v0,v925,v2,v3,v4,v5] (.node [v0,v926,v2,v3,v4,v5] (.node [v0,v927,v2,v3,v4,v5] (.node [v0,v928,v2,v3,v4,v5] .nil .nil) (.node [v0,v929,v2,v3,v4,v5] .nil .nil)) (.node [v0,v488,v2,v3,v4,v5] (.node [v0,v930,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v931,v2,v3,v4,v5] (.node [v0,v932,v2,v440,v4,v5] (.node [v0,v487,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v485,v2,v3,v4,v5] (.node [v0,v933,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrlr : everyKey (rowOK 4 tree_4) tree_5rrrrlr = true := by decide +kernel
def tree_5rrrrl : BinaryTree (List W) := .node [v0,v1,v82,v3,v83,v5] tree_5rrrrll tree_5rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by
  change (_ && everyKey _ tree_5rrrrll && everyKey _ tree_5rrrrlr) = true
  rw [ok_tree_5rrrrll, ok_tree_5rrrrlr]
  decide +kernel
def tree_5rrrrrl : BinaryTree (List W) := (.node [v0,v2,v3,v94,v4,v103] (.node [v0,v2,v144,v3,v4,v5] (.node [v0,v60,v2,v3,v61,v5] (.node [v0,v60,v2,v3,v4,v5] (.node [v0,v60,v2,v59,v3,v4] .nil .nil) (.node [v0,v60,v2,v3,v4,v58] .nil .nil)) (.node [v0,v2,v22,v3,v4,v5] (.node [v0,v43,v3,v440,v4,v5] .nil .nil) .nil)) (.node [v0,v2,v3,v128,v4,v5] (.node [v0,v2,v46,v440,v4,v5] (.node [v0,v2,v46,v94,v4,v5] .nil .nil) .nil) (.node [v0,v2,v3,v94,v4,v5] (.node [v0,v2,v3,v133,v4,v5] .nil .nil) .nil))) (.node [v0,v2,v94,v4,v5,v103] (.node [v0,v2,v94,v404,v4,v5] (.node [v0,v2,v3,v141,v4,v5] (.node [v0,v2,v3,v94,v105,v5] .nil .nil) (.node [v0,v2,v94,v95,v4,v5] .nil .nil)) (.node [v0,v2,v94,v4,v373,v5] (.node [v0,v2,v94,v4,v105,v5] .nil .nil) .nil)) (.node [v0,v2,v94,v105,v5] (.node [v0,v2,v94,v4,v103] (.node [v0,v2,v94,v4,v5,v354] .nil .nil) .nil) (.node [v0,v94,v95,v4,v5] (.node [v0,v3,v94,v95,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrrl = true := by decide +kernel
def tree_5rrrrrr : BinaryTree (List W) := (.node [v295,v2,v22,v3,v4,v5] (.node [v11,v1,v2,v3,v5] (.node [v225,v11,v1,v2,v3,v5] (.node [v135,v1,v2,v495,v4,v5] (.node [v135,v1,v2,v3,v4,v5] .nil .nil) (.node [v135,v1,v2,v4,v5] .nil .nil)) (.node [v11,v1,v2,v3,v304,v5] (.node [v11,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v32,v1,v2,v3,v4,v5] (.node [v32,v1,v2,v3,v4] (.node [v164,v32,v1,v2,v3,v4] .nil .nil) .nil) (.node [v292,v1,v24,v3,v4,v5] (.node [v32,v1,v2,v3,v4,v302] .nil .nil) .nil))) (.node [v1,v24,v3,v4,v5,v207] (.node [v934,v1,v2,v3,v4,v5] (.node [v935,v1,v2,v3,v4,v5] (.node [v936,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1,v24,v3,v4,v5] (.node [v1,v24,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1,v2,v3,v4,v5,v937] (.node [v1,v2,v3,v4,v938,v5] (.node [v1,v2,v22,v3,v4,v5] .nil .nil) .nil) (.node [v2,v22,v3,v4,v5,v211] (.node [v2,v22,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrrr = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := .node [v319,v135,v1,v2,v4,v5] tree_5rrrrrl tree_5rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by
  change (_ && everyKey _ tree_5rrrrrl && everyKey _ tree_5rrrrrr) = true
  rw [ok_tree_5rrrrrl, ok_tree_5rrrrrr]
  decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v0,v60,v2,v91,v3,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v94,v105,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v520,v5] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v939,v4,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v13,v102,v1,v495,v4,v5] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v170,v0,v1,v2,v3,v4,v5] (.node [v940,v0,v1,v2,v3,v4,v5] (.node [v941,v0,v1,v2,v3,v4,v5] (.node [v942,v0,v1,v2,v3,v4,v5] (.node [v942,v13,v0,v1,v2,v4,v5] (.node [v942,v28,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v943,v0,v1,v2,v3,v4,v5] (.node [v944,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v945,v0,v1,v2,v3,v4,v5] (.node [v946,v0,v1,v2,v3,v4,v5] (.node [v947,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v948,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v166,v28,v0,v1,v2,v4,v5] (.node [v949,v0,v1,v2,v3,v4,v5] (.node [v950,v0,v1,v2,v3,v4,v5] (.node [v168,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v951,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v952,v0,v1,v2,v3,v4,v5] (.node [v953,v0,v1,v2,v3,v4,v5] (.node [v166,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v954,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v165,v0,v1,v2,v3,v4,v5] (.node [v955,v0,v1,v2,v3,v4,v5] (.node [v956,v0,v1,v2,v3,v4,v5] (.node [v957,v0,v1,v2,v3,v4,v5] (.node [v958,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v959,v0,v1,v2,v3,v4,v5] (.node [v960,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v961,v0,v1,v2,v3,v4,v5] (.node [v962,v0,v1,v2,v3,v4,v5] (.node [v963,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v165,v13,v0,v1,v2,v4,v5] .nil .nil))) (.node [v162,v28,v0,v1,v2,v4,v5] (.node [v162,v179,v0,v1,v2,v3,v4] (.node [v162,v176,v0,v1,v2,v3,v4] (.node [v964,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v162,v202,v0,v1,v2,v3,v4] .nil .nil)) (.node [v162,v0,v164,v1,v2,v3,v4] (.node [v162,v301,v1,v2,v3,v4,v5] (.node [v162,v13,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v162,v0,v111,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v176,v301,v0,v1,v2,v3,v4] (.node [v965,v0,v1,v2,v3,v4,v5] (.node [v966,v0,v1,v2,v3,v4,v5] (.node [v162,v0,v1,v2,v3,v4,v115] (.node [v162,v0,v1,v2,v3,v4,v302] (.node [v162,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v162,v164,v1,v2,v3,v4,v5] (.node [v162,v164,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v967,v0,v1,v2,v3,v4,v5] (.node [v968,v0,v1,v2,v3,v4,v5] (.node [v969,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v970,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v176,v199,v0,v1,v2,v3,v4] (.node [v176,v200,v0,v1,v2,v3,v4] (.node [v176,v179,v0,v1,v2,v3,v4] (.node [v971,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v176,v28,v0,v1,v2,v4,v5] .nil .nil)) (.node [v176,v177,v0,v2,v3,v4,v5] (.node [v176,v177,v0,v2,v3,v4] (.node [v176,v177,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v176,v13,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v179,v28,v0,v1,v2,v4,v5] (.node [v176,v0,v1,v2,v3,v4,v125] (.node [v176,v0,v1,v2,v3,v169,v4] (.node [v176,v0,v1,v171,v2,v3,v4] (.node [v176,v0,v111,v2,v3,v4,v5] .nil .nil) .nil) (.node [v176,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v972,v0,v1,v2,v3,v4,v5] (.node [v973,v0,v1,v2,v3,v4,v5] (.node [v176,v0,v1,v2,v3,v4,v354] .nil .nil) .nil) (.node [v179,v202,v0,v1,v2,v3,v4] .nil .nil))) (.node [v179,v13,v0,v1,v2,v4,v5] (.node [v179,v180,v0,v1,v3,v4] (.node [v179,v180,v0,v1,v2,v3,v4] (.node [v179,v199,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v179,v180,v0,v1,v3,v4,v5] .nil .nil)) (.node [v179,v0,v1,v171,v3,v4,v5] (.node [v179,v0,v111,v1,v2,v3,v4] (.node [v179,v301,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v179,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v162,v0,v1,v171,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v200,v202,v0,v1,v2,v3] (.node [v195,v342,v0,v1,v2,v4,v5] (.node [v974,v0,v1,v2,v3,v4,v5] (.node [v18,v0,v1,v2,v147,v3,v4] (.node [v179,v0,v1,v2,v3,v4,v115] (.node [v179,v0,v1,v2,v3,v4,v354] .nil .nil) .nil) (.node [v18,v0,v1,v2,v3,v4,v5] (.node [v18,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v195,v199,v0,v1,v2,v4] (.node [v195,v199,v0,v1,v2,v3,v4] (.node [v195,v28,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v195,v199,v0,v1,v2,v4,v5] .nil .nil))) (.node [v195,v0,v1,v2,v440,v4,v5] (.node [v195,v0,v1,v2,v3,v4,v5] (.node [v195,v0,v1,v2,v353,v4,v5] (.node [v195,v13,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v195,v0,v1,v2,v3,v4,v354] .nil .nil)) (.node [v200,v224,v0,v1,v2,v3,v5] (.node [v975,v0,v1,v2,v3,v4,v5] (.node [v976,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v200,v236,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v200,v0,v1,v2,v3,v169,v5] (.node [v200,v230,v0,v1,v2,v3,v5] (.node [v200,v28,v0,v1,v2,v4,v5] (.node [v200,v202,v0,v1,v2,v3,v5] (.node [v200,v202,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v200,v253,v0,v1,v2,v3,v5] .nil .nil)) (.node [v200,v0,v111,v1,v2,v3,v4] (.node [v200,v303,v0,v1,v2,v3,v5] (.node [v200,v13,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v200,v0,v1,v221,v2,v3,v5] .nil .nil))) (.node [v16,v0,v1,v2,v3,v4] (.node [v200,v0,v1,v2,v3,v130,v5] (.node [v200,v0,v1,v2,v3,v4,v115] (.node [v200,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v200,v0,v1,v2,v3,v373,v5] .nil .nil)) (.node [v977,v0,v1,v2,v3,v4,v5] (.node [v16,v0,v1,v2,v3,v4,v5] (.node [v16,v0,v1,v2,v3,v4,v130] .nil .nil) .nil) (.node [v978,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v979,v0,v1,v2,v3,v4,v5] (.node [v980,v0,v1,v2,v3,v4,v5] (.node [v21,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4,v5] (.node [v23,v0,v1,v2,v3,v4] (.node [v981,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v21,v0,v1,v2,v3,v4] (.node [v23,v0,v1,v2,v3,v4,v207] .nil .nil) .nil)) (.node [v222,v28,v0,v1,v2,v4,v5] (.node [v982,v0,v1,v2,v3,v4,v5] (.node [v21,v0,v1,v2,v3,v4,v211] .nil .nil) .nil) (.node [v222,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v983,v0,v1,v2,v3,v4,v5] (.node [v220,v0,v1,v2,v3,v4,v5] (.node [v984,v0,v1,v2,v3,v4,v5] (.node [v985,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v986,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v987,v0,v1,v2,v3,v4,v5] (.node [v988,v0,v1,v2,v3,v4,v5] (.node [v989,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v990,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v224,v303,v1,v2,v3,v4,v5] (.node [v991,v0,v1,v2,v3,v4,v5] (.node [v212,v13,v0,v1,v2,v4,v5] (.node [v992,v0,v1,v2,v3,v4,v5] (.node [v993,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v212,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v224,v28,v0,v1,v2,v4,v5] (.node [v224,v236,v0,v1,v2,v3,v5] (.node [v224,v228,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v224,v13,v0,v1,v2,v4,v5] .nil .nil))) (.node [v224,v0,v1,v2,v3,v304,v5] (.node [v224,v0,v1,v221,v2,v3,v5] (.node [v224,v0,v106,v1,v2,v3,v5] (.node [v224,v0,v225,v1,v2,v3,v5] .nil .nil) .nil) (.node [v224,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v224,v225,v1,v2,v3,v5] (.node [v224,v225,v1,v2,v3,v4,v5] (.node [v224,v0,v1,v2,v3,v5,v115] .nil .nil) .nil) (.node [v231,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v994,v0,v1,v2,v3,v4,v5] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v179,v0,v1,v2,v3,v4,v309] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v228,v0,v1,v2,v3,v373,v5] (.node [v228,v230,v0,v1,v2,v3,v5] (.node [v995,v0,v1,v2,v3,v4,v5] (.node [v996,v0,v1,v2,v3,v4,v5] (.node [v997,v0,v1,v2,v3,v4,v5] (.node [v998,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v999,v0,v1,v2,v3,v4,v5] (.node [v1000,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v228,v28,v0,v1,v2,v4,v5] (.node [v228,v202,v0,v1,v2,v3,v5] (.node [v228,v236,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v228,v253,v0,v1,v2,v3,v5] .nil .nil))) (.node [v228,v0,v106,v2,v3,v4,v5] (.node [v228,v13,v0,v1,v2,v4,v5] (.node [v228,v230,v0,v2,v3,v5] (.node [v228,v230,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v228,v303,v0,v1,v2,v3,v5] .nil .nil)) (.node [v228,v0,v1,v2,v3,v4,v5] (.node [v228,v0,v1,v2,v3,v169,v5] (.node [v228,v0,v1,v221,v2,v3,v5] .nil .nil) .nil) (.node [v228,v0,v1,v2,v3,v130,v5] .nil .nil)))) (.node [v236,v0,v106,v1,v2,v3,v5] (.node [v236,v237,v0,v1,v2,v3,v5] (.node [v1001,v0,v1,v2,v3,v4,v5] (.node [v1002,v0,v1,v2,v3,v4,v5] (.node [v1003,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v236,v253,v0,v1,v2,v3,v5] (.node [v236,v28,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v236,v13,v0,v1,v2,v4,v5] (.node [v236,v237,v0,v1,v3,v5] (.node [v236,v237,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v236,v303,v0,v1,v2,v3,v5] .nil .nil))) (.node [v236,v0,v1,v2,v3,v5,v115] (.node [v236,v0,v1,v2,v3,v311,v5] (.node [v236,v0,v1,v2,v3,v4,v5] (.node [v236,v0,v1,v221,v3,v4,v5] .nil .nil) .nil) (.node [v236,v0,v1,v2,v3,v373,v5] .nil .nil)) (.node [v27,v0,v1,v2,v3,v4,v5] (.node [v27,v0,v1,v2,v147,v3,v5] (.node [v250,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v27,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v202,v0,v1,v2,v3,v169,v4] (.node [v1004,v0,v1,v2,v3,v4,v5] (.node [v252,v13,v0,v1,v2,v4,v5] (.node [v252,v253,v0,v1,v2,v4,v5] (.node [v252,v253,v0,v1,v2,v3,v5] (.node [v252,v28,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v252,v342,v0,v1,v2,v4,v5] (.node [v252,v253,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v252,v0,v1,v2,v3,v373,v5] (.node [v252,v0,v1,v2,v3,v4,v5] (.node [v252,v0,v1,v2,v370,v4,v5] .nil .nil) .nil) (.node [v252,v0,v1,v2,v440,v4,v5] .nil .nil))) (.node [v202,v177,v0,v1,v2,v3,v4] (.node [v202,v28,v0,v1,v2,v4,v5] (.node [v1005,v0,v1,v2,v3,v4,v5] (.node [v1006,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v202,v199,v0,v1,v2,v3,v4] .nil .nil)) (.node [v202,v0,v106,v1,v2,v3,v5] (.node [v202,v301,v0,v1,v2,v3,v4] (.node [v202,v13,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v202,v0,v1,v171,v2,v3,v4] .nil .nil)))) (.node [v1007,v0,v1,v2,v3,v4,v5] (.node [v26,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v1,v2,v3,v4,v354] (.node [v202,v0,v1,v2,v3,v4,v125] (.node [v202,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v202,v0,v1,v2,v3,v5,v115] .nil .nil)) (.node [v1008,v0,v1,v2,v3,v4,v5] (.node [v26,v0,v1,v2,v3,v5,v125] (.node [v26,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v1009,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v29,v0,v1,v2,v3,v4,v5] (.node [v25,v0,v1,v2,v3,v5] (.node [v25,v0,v1,v2,v3,v4,v5] (.node [v1010,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v25,v0,v1,v2,v3,v5,v207] .nil .nil)) (.node [v1011,v0,v1,v2,v3,v4,v5] (.node [v29,v0,v1,v2,v3,v5,v211] (.node [v29,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v1012,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v1013,v0,v1,v2,v3,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v28,v289,v0,v1,v2,v4,v5] (.node [v282,v0,v1,v2,v3,v4,v5] (.node [v275,v28,v0,v1,v2,v4,v5] (.node [v270,v28,v0,v1,v2,v4,v5] (.node [v272,v0,v1,v2,v3,v4,v5] (.node [v272,v28,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1014,v0,v1,v2,v3,v4,v5] (.node [v270,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1015,v0,v1,v2,v3,v4,v5] (.node [v1016,v0,v1,v2,v3,v4,v5] (.node [v275,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v282,v28,v0,v1,v2,v4,v5] .nil .nil))) (.node [v28,v28,v0,v1,v2,v4,v5] (.node [v287,v28,v0,v1,v2,v4,v5] (.node [v279,v0,v1,v2,v3,v4,v5] (.node [v279,v28,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v287,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v28,v253,v0,v1,v2,v4,v5] (.node [v28,v343,v0,v1,v2,v4,v5] (.node [v28,v341,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v28,v199,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v28,v177,v0,v1,v2,v4,v5] (.node [v28,v291,v0,v1,v2,v4,v5] (.node [v28,v237,v0,v1,v2,v4,v5] (.node [v28,v344,v0,v1,v2,v4,v5] (.node [v28,v42,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v28,v180,v0,v1,v2,v4,v5] .nil .nil)) (.node [v28,v342,v0,v1,v2,v4,v5] (.node [v28,v56,v0,v1,v2,v4,v5] (.node [v28,v290,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v28,v230,v0,v1,v2,v4,v5] .nil .nil))) (.node [v28,v303,v0,v1,v2,v4,v5] (.node [v28,v13,v1,v2,v3,v4,v5] (.node [v28,v13,v0,v1,v2,v4,v5] (.node [v28,v294,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v28,v13,v1,v2,v4,v5] .nil .nil)) (.node [v28,v0,v319,v1,v2,v4,v5] (.node [v28,v0,v0,v1,v2,v4,v5] (.node [v28,v301,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v28,v0,v225,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v28,v0,v1,v2,v440,v4,v5] (.node [v28,v0,v1,v221,v2,v4,v5] (.node [v28,v0,v106,v1,v2,v4,v5] (.node [v28,v0,v88,v1,v2,v4,v5] (.node [v28,v0,v295,v1,v2,v4,v5] (.node [v28,v0,v292,v1,v2,v4,v5] .nil .nil) .nil) (.node [v28,v0,v276,v1,v2,v4,v5] (.node [v28,v0,v437,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v28,v0,v1,v402,v2,v4,v5] (.node [v28,v0,v1,v271,v2,v4,v5] (.node [v28,v0,v111,v1,v2,v4,v5] .nil .nil) .nil) (.node [v28,v0,v1,v273,v2,v4,v5] .nil .nil))) (.node [v28,v0,v1,v2,v353,v4,v5] (.node [v28,v0,v1,v2,v147,v4,v5] (.node [v28,v0,v1,v2,v283,v4,v5] (.node [v28,v0,v1,v171,v2,v4,v5] .nil .nil) .nil) (.node [v28,v0,v1,v2,v370,v4,v5] .nil .nil)) (.node [v28,v0,v1,v2,v223,v4,v5] (.node [v28,v0,v1,v2,v495,v4,v5] (.node [v28,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v28,v0,v1,v2,v167,v4,v5] .nil .nil)))) (.node [v28,v0,v1,v2,v4,v5,v302] (.node [v28,v0,v1,v2,v4,v130,v5] (.node [v28,v0,v1,v2,v4,v280,v5] (.node [v28,v0,v1,v2,v169,v4,v5] (.node [v28,v0,v1,v2,v404,v4,v5] .nil .nil) .nil) (.node [v28,v0,v1,v2,v4,v304,v5] .nil .nil)) (.node [v28,v0,v1,v2,v4,v5] (.node [v28,v0,v1,v2,v4,v373,v5] (.node [v28,v0,v1,v2,v4,v311,v5] .nil .nil) .nil) (.node [v28,v0,v1,v2,v4,v5,v288] .nil .nil))) (.node [v28,v0,v1,v2,v4,v5,v207] (.node [v28,v0,v1,v2,v4,v5,v354] (.node [v28,v0,v1,v2,v4,v5,v309] (.node [v28,v0,v1,v2,v4,v5,v125] .nil .nil) .nil) (.node [v28,v0,v1,v2,v4,v5,v115] .nil .nil)) (.node [v28,v319,v1,v2,v4,v5] (.node [v28,v319,v1,v2,v3,v4,v5] (.node [v28,v0,v1,v2,v4,v5,v211] .nil .nil) .nil) (.node [v329,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v28,v0,v164,v1,v2,v4,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v1017,v0,v1,v2,v3,v4,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v1018,v0,v1,v2,v3,v4,v5] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v1019,v0,v1,v2,v3,v4,v5] (.node [v341,v342,v0,v2,v4,v5] (.node [v1020,v0,v1,v2,v3,v4,v5] (.node [v1021,v0,v1,v2,v3,v4,v5] (.node [v1022,v0,v1,v2,v3,v4,v5] (.node [v1023,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1024,v0,v1,v2,v3,v4,v5] (.node [v1025,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v341,v342,v0,v1,v2,v4,v5] (.node [v341,v290,v0,v2,v3,v4,v5] (.node [v1026,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v341,v342,v0,v2,v3,v4,v5] .nil .nil))) (.node [v341,v0,v1,v2,v3,v4,v5] (.node [v341,v0,v88,v2,v3,v4,v5] (.node [v341,v0,v295,v2,v3,v4,v5] (.node [v341,v13,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v341,v0,v437,v2,v3,v4,v5] .nil .nil)) (.node [v1027,v0,v1,v2,v3,v4,v5] (.node [v341,v0,v2,v3,v4,v5,v211] (.node [v341,v0,v1,v2,v440,v4,v5] .nil .nil) .nil) (.node [v1028,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v343,v0,v1,v2,v404,v4,v5] (.node [v343,v13,v0,v1,v2,v4,v5] (.node [v343,v344,v0,v1,v2,v4,v5] (.node [v343,v289,v0,v1,v3,v4,v5] (.node [v1029,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v343,v344,v0,v1,v4,v5] (.node [v343,v344,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v343,v0,v1,v402,v3,v4,v5] (.node [v343,v0,v88,v1,v3,v4,v5] (.node [v343,v0,v292,v1,v3,v4,v5] .nil .nil) .nil) (.node [v343,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v253,v13,v0,v1,v2,v4,v5] (.node [v1030,v0,v1,v2,v3,v4,v5] (.node [v1031,v0,v1,v2,v3,v4,v5] (.node [v343,v0,v1,v3,v4,v5,v207] .nil .nil) .nil) (.node [v346,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v253,v0,v1,v221,v2,v3,v5] (.node [v253,v0,v106,v1,v2,v3,v5] (.node [v253,v0,v225,v1,v2,v3,v5] .nil .nil) .nil) (.node [v253,v0,v1,v2,v370,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v40,v0,v1,v2,v4,v5] (.node [v199,v13,v0,v1,v2,v4,v5] (.node [v33,v0,v1,v2,v3,v5] (.node [v253,v0,v1,v2,v4,v373,v5] (.node [v253,v0,v1,v2,v3,v5,v115] (.node [v253,v0,v1,v2,v3,v304,v5] .nil .nil) .nil) (.node [v33,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v353,v3,v5] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v4,v5] (.node [v10,v0,v1,v2,v4,v304,v5] (.node [v10,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1032,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v199,v0,v1,v2,v3,v4,v5] (.node [v199,v0,v1,v171,v2,v3,v4] (.node [v199,v0,v111,v1,v2,v3,v4] (.node [v199,v0,v164,v1,v2,v3,v4] .nil .nil) .nil) (.node [v199,v0,v1,v2,v353,v3,v4] .nil .nil)) (.node [v199,v0,v1,v2,v4,v5,v354] (.node [v199,v0,v1,v2,v3,v4,v115] (.node [v199,v0,v1,v2,v3,v4,v302] .nil .nil) .nil) (.node [v40,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v38,v0,v1,v2,v4,v5,v211] (.node [v39,v0,v1,v2,v3,v4,v5] (.node [v1033,v0,v1,v2,v3,v4,v5] (.node [v1034,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v4,v5,v302] .nil .nil) .nil) (.node [v359,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v38,v0,v1,v2,v3,v4,v5] (.node [v39,v0,v1,v2,v4,v5,v207] (.node [v39,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v38,v0,v1,v2,v4,v5] .nil .nil))) (.node [v37,v0,v1,v2,v3,v4,v5] (.node [v37,v0,v1,v2,v370,v3,v4] (.node [v1035,v0,v1,v2,v3,v4,v5] (.node [v1036,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v37,v0,v1,v2,v3,v4] .nil .nil)) (.node [v1037,v0,v1,v2,v3,v4,v5] (.node [v1038,v0,v1,v2,v3,v4,v5] (.node [v1039,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v375,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v253,v0,v1,v2,v3,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v1040,v0,v1,v2,v3,v4,v5] (.node [v289,v290,v0,v2,v3,v4,v5] (.node [v1041,v0,v1,v2,v3,v4,v5] (.node [v1042,v0,v1,v2,v3,v4,v5] (.node [v374,v0,v1,v2,v3,v4,v5] (.node [v374,v13,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1043,v0,v1,v2,v3,v4,v5] (.node [v1044,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v289,v291,v0,v1,v3,v4,v5] (.node [v289,v180,v0,v1,v3,v4,v5] (.node [v289,v237,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v289,v290,v0,v1,v3,v4,v5] .nil .nil))) (.node [v289,v0,v1,v221,v3,v4,v5] (.node [v289,v13,v0,v1,v2,v4,v5] (.node [v289,v56,v0,v1,v3,v4,v5] (.node [v289,v290,v0,v3,v4,v5] .nil .nil) .nil) (.node [v289,v0,v88,v2,v3,v4,v5] .nil .nil)) (.node [v289,v0,v1,v147,v3,v4,v5] (.node [v289,v0,v1,v2,v3,v4,v5] (.node [v289,v0,v1,v171,v3,v4,v5] .nil .nil) .nil) (.node [v289,v0,v1,v3,v404,v4,v5] .nil .nil)))) (.node [v42,v2,v3,v4,v5,v211] (.node [v42,v0,v295,v2,v3,v4,v5] (.node [v42,v294,v1,v2,v3,v4,v5] (.node [v42,v290,v0,v2,v3,v4,v5] (.node [v1045,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v42,v13,v0,v1,v2,v4,v5] .nil .nil)) (.node [v42,v0,v2,v3,v4,v5,v211] (.node [v42,v0,v1,v2,v3,v4,v5] (.node [v42,v0,v88,v2,v3,v4,v5] .nil .nil) .nil) (.node [v42,v1,v2,v3,v4,v5,v211] .nil .nil))) (.node [v1046,v0,v1,v2,v3,v4,v5] (.node [v1047,v0,v1,v2,v3,v4,v5] (.node [v1048,v0,v1,v2,v3,v4,v5] (.node [v1049,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1050,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1051,v0,v1,v2,v3,v4,v5] (.node [v382,v0,v1,v2,v3,v4,v5] (.node [v1052,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1053,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v237,v0,v88,v1,v3,v4,v5] (.node [v344,v0,v1,v2,v3,v4,v58] (.node [v344,v0,v53,v2,v3,v4,v5] (.node [v386,v0,v1,v2,v3,v4,v5] (.node [v386,v13,v0,v1,v2,v4,v5] (.node [v1054,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v344,v13,v0,v1,v2,v4,v5] (.node [v344,v342,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v344,v0,v1,v2,v59,v3,v4] (.node [v344,v0,v1,v2,v91,v3,v5] (.node [v344,v0,v1,v402,v2,v4,v5] .nil .nil) .nil) (.node [v344,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v357,v0,v1,v2,v3,v4,v5] (.node [v344,v0,v1,v3,v404,v4,v5] (.node [v344,v0,v1,v2,v440,v4,v5] (.node [v344,v0,v1,v2,v3,v61,v5] .nil .nil) .nil) (.node [v344,v0,v60,v2,v3,v4,v5] .nil .nil)) (.node [v1055,v0,v1,v2,v3,v4,v5] (.node [v1056,v0,v1,v2,v3,v4,v5] (.node [v348,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v237,v13,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v242,v0,v1,v2,v3,v4,v5] (.node [v237,v0,v1,v3,v4,v311,v5] (.node [v237,v0,v1,v2,v3,v4,v5] (.node [v237,v0,v1,v2,v51,v3,v4] (.node [v237,v0,v1,v221,v2,v3,v5] .nil .nil) .nil) (.node [v237,v0,v1,v2,v3,v4,v50] .nil .nil)) (.node [v45,v0,v1,v3,v4,v130,v5] (.node [v45,v0,v1,v2,v3,v4,v5] (.node [v262,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v45,v0,v1,v3,v4,v5] .nil .nil))) (.node [v180,v0,v1,v171,v2,v3,v4] (.node [v180,v0,v88,v1,v3,v4,v5] (.node [v180,v13,v0,v1,v2,v4,v5] (.node [v1057,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v180,v0,v1,v47,v2,v3,v5] .nil .nil)) (.node [v180,v0,v1,v3,v4,v5,v309] (.node [v180,v0,v1,v2,v3,v49,v5] (.node [v180,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v35,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v1058,v0,v1,v2,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v1059,v0,v1,v2,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v1060,v0,v1,v2,v3,v4,v5] (.node [v291,v292,v1,v3,v4,v5] (.node [v291,v0,v292,v1,v3,v4,v5] (.node [v188,v0,v1,v2,v3,v4,v5] (.node [v189,v0,v1,v2,v3,v4,v5] (.node [v35,v0,v1,v3,v4,v5,v125] .nil .nil) .nil) (.node [v291,v13,v0,v1,v2,v4,v5] (.node [v291,v56,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v291,v0,v1,v3,v4,v5,v207] (.node [v291,v0,v1,v2,v3,v4,v5] (.node [v291,v0,v88,v1,v3,v4,v5] .nil .nil) .nil) (.node [v291,v292,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1061,v0,v1,v2,v3,v4,v5] (.node [v48,v0,v1,v3,v4,v5] (.node [v48,v0,v1,v2,v3,v4,v5] (.node [v395,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v48,v0,v1,v3,v4,v5,v211] .nil .nil)) (.node [v1062,v0,v1,v2,v3,v4,v5] (.node [v1063,v0,v1,v2,v3,v4,v5] (.node [v1064,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1065,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1066,v0,v1,v2,v3,v4,v5] (.node [v1067,v0,v1,v2,v3,v4,v5] (.node [v1068,v0,v1,v2,v3,v4,v5] (.node [v403,v0,v1,v2,v3,v4,v5] (.node [v203,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1069,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1070,v0,v1,v2,v3,v4,v5] (.node [v409,v0,v1,v2,v3,v4,v5] (.node [v409,v13,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1071,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v290,v0,v1,v2,v3,v4,v5] (.node [v290,v13,v0,v1,v2,v4,v5] (.node [v290,v294,v0,v2,v3,v4,v5] (.node [v1072,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v290,v0,v88,v1,v3,v4,v5] .nil .nil)) (.node [v1073,v0,v1,v2,v3,v4,v5] (.node [v290,v0,v2,v3,v440,v4,v5] (.node [v290,v0,v2,v147,v3,v4,v5] .nil .nil) .nil) (.node [v1074,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v342,v0,v77,v1,v3,v4,v5] (.node [v1075,v0,v1,v2,v3,v4,v5] (.node [v56,v1,v3,v4,v5,v207] (.node [v56,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v88,v1,v3,v4,v5] (.node [v56,v0,v292,v1,v3,v4,v5] .nil .nil) .nil) (.node [v56,v1,v2,v3,v4,v5,v207] (.node [v56,v0,v1,v3,v4,v5,v207] .nil .nil) .nil)) (.node [v1076,v0,v1,v2,v3,v4,v5] (.node [v1077,v0,v1,v2,v3,v4,v5] (.node [v1078,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1079,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1080,v0,v1,v2,v3,v4,v5] (.node [v1081,v0,v1,v2,v3,v4,v5] (.node [v414,v0,v1,v2,v3,v4,v5] (.node [v1082,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1083,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v413,v0,v1,v2,v3,v4,v5] (.node [v413,v13,v0,v1,v2,v4,v5] (.node [v1084,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v342,v13,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v342,v0,v1,v82,v3,v4,v5] (.node [v342,v0,v1,v2,v3,v4,v84] (.node [v342,v0,v1,v80,v2,v3,v4] (.node [v342,v0,v1,v81,v2,v3,v5] (.node [v342,v0,v437,v1,v2,v4,v5] .nil .nil) .nil) (.node [v342,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v342,v0,v1,v2,v4,v373,v5] (.node [v342,v0,v1,v2,v404,v4,v5] (.node [v342,v0,v1,v2,v3,v83,v5] .nil .nil) .nil) (.node [v342,v0,v1,v2,v4,v5,v354] .nil .nil))) (.node [v62,v0,v106,v1,v2,v4,v5] (.node [v63,v0,v1,v2,v3,v4,v5] (.node [v63,v0,v111,v1,v2,v4,v5] (.node [v342,v0,v2,v3,v440,v4,v5] .nil .nil) .nil) (.node [v63,v0,v1,v2,v4,v5] .nil .nil)) (.node [v425,v0,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v2,v4,v5] (.node [v62,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1085,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v56,v13,v0,v1,v2,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v294,v0,v2,v3,v4,v5,v211] (.node [v177,v0,v111,v1,v2,v3,v4] (.node [v65,v0,v1,v2,v3,v4,v5] (.node [v230,v0,v1,v2,v3,v5,v115] (.node [v230,v0,v1,v2,v3,v4,v5] (.node [v230,v0,v106,v1,v2,v3,v5] .nil .nil) .nil) (.node [v65,v0,v111,v1,v2,v3,v5] (.node [v230,v0,v2,v3,v4,v130,v5] .nil .nil) .nil)) (.node [v1086,v0,v1,v2,v3,v4,v5] (.node [v1087,v0,v1,v2,v3,v4,v5] (.node [v65,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v177,v13,v0,v1,v2,v4,v5] .nil .nil))) (.node [v1088,v0,v1,v2,v3,v4,v5] (.node [v177,v0,v2,v3,v4,v5,v125] (.node [v177,v0,v1,v2,v3,v4,v115] (.node [v177,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1089,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v294,v0,v88,v2,v3,v4,v5] (.node [v294,v0,v295,v2,v3,v4,v5] (.node [v294,v13,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v294,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1090,v0,v1,v2,v3,v4,v5] (.node [v55,v0,v2,v3,v4,v5] (.node [v376,v0,v1,v2,v3,v4,v5] (.node [v294,v295,v2,v3,v4,v5] (.node [v294,v295,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v55,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v178,v0,v1,v2,v3,v4,v5] (.node [v1091,v0,v1,v2,v3,v4,v5] (.node [v55,v0,v2,v3,v4,v5,v207] .nil .nil) .nil) (.node [v234,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v71,v0,v106,v1,v2,v3,v4] (.node [v1092,v0,v1,v2,v3,v4,v5] (.node [v1093,v0,v1,v2,v3,v4,v5] (.node [v1094,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1095,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v439,v0,v1,v2,v3,v4,v5] (.node [v71,v0,v1,v2,v3,v4,v5] (.node [v71,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1096,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v13,v0,v146,v2,v4,v5] (.node [v13,v301,v0,v1,v2,v4,v5] (.node [v85,v0,v88,v1,v2,v4,v5] (.node [v446,v0,v1,v2,v3,v4,v5] (.node [v446,v13,v0,v1,v2,v4,v5] (.node [v8,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v445,v0,v1,v2,v3,v4,v5] (.node [v445,v13,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v13,v13,v0,v1,v2,v4,v5] (.node [v85,v0,v1,v2,v4,v5] (.node [v85,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v13,v303,v0,v1,v2,v4,v5] .nil .nil))) (.node [v13,v0,v292,v1,v2,v4,v5] (.node [v13,v0,v225,v1,v2,v4,v5] (.node [v13,v0,v319,v1,v2,v4,v5] (.node [v13,v0,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v13,v0,v164,v1,v2,v4,v5] .nil .nil)) (.node [v13,v0,v146,v1,v2,v4,v5] (.node [v13,v0,v88,v1,v2,v4,v5] (.node [v13,v0,v295,v1,v2,v4,v5] .nil .nil) .nil) (.node [v13,v0,v146,v2,v3,v4,v5] .nil .nil)))) (.node [v13,v0,v437,v1,v2,v4,v5] (.node [v13,v0,v93,v1,v2,v4,v5] (.node [v13,v0,v102,v1,v4,v5] (.node [v13,v0,v102,v1,v3,v4,v5] (.node [v13,v0,v102,v1,v2,v4,v5] .nil .nil) .nil) (.node [v13,v0,v93,v1,v2,v3,v5] .nil .nil)) (.node [v13,v0,v107,v1,v2,v4] (.node [v13,v0,v107,v1,v2,v3,v4] (.node [v13,v0,v93,v1,v2,v5] .nil .nil) .nil) (.node [v13,v0,v107,v1,v2,v4,v5] .nil .nil))) (.node [v13,v0,v1,v171,v2,v4,v5] (.node [v13,v0,v1,v402,v2,v4,v5] (.node [v13,v0,v111,v1,v2,v4,v5] (.node [v13,v0,v106,v1,v2,v4,v5] .nil .nil) .nil) (.node [v13,v0,v1,v221,v2,v4,v5] .nil .nil)) (.node [v13,v0,v1,v2,v353,v4,v5] (.node [v13,v0,v1,v2,v370,v4,v5] (.node [v13,v0,v1,v2,v147,v4,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v1097,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v230,v13,v0,v1,v2,v4,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v35,v0,v1,v3,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v339,v0,v1,v2,v3,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v13,v0,v1,v2,v4,v5,v211] (.node [v13,v0,v1,v2,v4,v311,v5] (.node [v13,v0,v1,v2,v404,v4,v5] (.node [v13,v0,v1,v2,v94,v4,v5] (.node [v13,v0,v1,v2,v495,v4,v5] (.node [v13,v0,v1,v2,v3,v105,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v95,v4,v5] (.node [v13,v0,v1,v2,v440,v4,v5] .nil .nil) .nil)) (.node [v13,v0,v1,v2,v4,v304,v5] (.node [v13,v0,v1,v2,v4,v105,v5] (.node [v13,v0,v1,v2,v169,v4,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v4,v130,v5] .nil .nil))) (.node [v13,v0,v1,v2,v4,v5,v125] (.node [v13,v0,v1,v2,v4,v5,v103] (.node [v13,v0,v1,v2,v4,v5] (.node [v13,v0,v1,v2,v4,v373,v5] .nil .nil) .nil) (.node [v13,v0,v1,v2,v4,v5,v302] .nil .nil)) (.node [v13,v0,v1,v2,v4,v5,v115] (.node [v13,v0,v1,v2,v4,v5,v354] (.node [v13,v0,v1,v2,v4,v5,v309] .nil .nil) .nil) (.node [v13,v0,v1,v2,v4,v5,v207] .nil .nil)))) (.node [v89,v0,v1,v2,v4,v5] (.node [v13,v0,v2,v94,v4,v5] (.node [v13,v0,v1,v3,v95,v4,v5] (.node [v13,v0,v1,v2,v105,v5] (.node [v13,v0,v1,v2,v4,v103] .nil .nil) .nil) (.node [v13,v0,v2,v3,v94,v4,v5] (.node [v13,v0,v1,v95,v4,v5] .nil .nil) .nil)) (.node [v89,v0,v295,v1,v2,v4,v5] (.node [v13,v1,v2,v495,v4,v5] (.node [v13,v1,v2,v3,v495,v4,v5] .nil .nil) .nil) (.node [v89,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v161,v0,v164,v1,v2,v4,v5] (.node [v90,v0,v1,v2,v4,v5] (.node [v90,v0,v1,v2,v3,v4,v5] (.node [v90,v0,v292,v1,v2,v4,v5] .nil .nil) .nil) (.node [v299,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v298,v0,v1,v2,v3,v4,v5] (.node [v161,v0,v1,v2,v4,v5] (.node [v161,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v99,v0,v225,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v101,v0,v1,v2,v3,v5] (.node [v303,v0,v1,v2,v3,v4,v5] (.node [v542,v0,v1,v2,v3,v4,v5] (.node [v98,v0,v1,v2,v3,v4,v5] (.node [v297,v0,v1,v2,v3,v4,v5] (.node [v99,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v97,v0,v1,v2,v3,v4,v5] (.node [v300,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v303,v0,v106,v1,v2,v3,v5] (.node [v303,v0,v225,v1,v2,v3,v5] (.node [v1098,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v303,v0,v1,v221,v2,v3,v5] .nil .nil))) (.node [v1099,v0,v1,v2,v3,v4,v5] (.node [v303,v1,v2,v3,v4,v304,v5] (.node [v303,v0,v1,v2,v3,v5,v115] (.node [v303,v0,v1,v2,v3,v304,v5] .nil .nil) .nil) (.node [v303,v1,v2,v3,v304,v5] .nil .nil)) (.node [v101,v0,v164,v1,v2,v3,v5] (.node [v1100,v0,v1,v2,v3,v4,v5] (.node [v1101,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v101,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v301,v0,v111,v1,v2,v3,v4] (.node [v1102,v0,v1,v2,v3,v4,v5] (.node [v1103,v0,v1,v2,v3,v4,v5] (.node [v452,v0,v1,v2,v3,v4,v5] (.node [v453,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1104,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1105,v0,v1,v2,v3,v4,v5] (.node [v1106,v0,v1,v2,v3,v4,v5] (.node [v305,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v301,v0,v164,v1,v2,v3,v4] .nil .nil))) (.node [v301,v1,v2,v3,v4,v5,v302] (.node [v301,v0,v1,v2,v3,v4,v302] (.node [v301,v0,v1,v2,v3,v4,v5] (.node [v301,v0,v1,v171,v2,v3,v4] .nil .nil) .nil) (.node [v301,v0,v1,v2,v3,v4,v115] .nil .nil)) (.node [v1107,v0,v1,v2,v3,v4,v5] (.node [v1108,v0,v1,v2,v3,v4,v5] (.node [v301,v1,v2,v3,v4,v302] .nil .nil) .nil) (.node [v1109,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v99,v0,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v148,v225,v1,v2,v3,v4] (.node [v0,v1110,v1,v2,v3,v4,v5] (.node [v1111,v0,v1,v2,v3,v4,v5] (.node [v1112,v0,v1,v2,v3,v4,v5] (.node [v1113,v0,v1,v2,v3,v4,v5] (.node [v454,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v306,v0,v1,v2,v3,v4,v5] (.node [v1114,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v490,v1,v2,v3,v4,v5] (.node [v0,v432,v1,v2,v3,v4,v5] (.node [v0,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1115,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v491,v1,v2,v3,v4,v5] (.node [v0,v1116,v1,v2,v3,v4,v5] (.node [v0,v492,v1,v2,v3,v4,v5] (.node [v0,v394,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1117,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v163,v1,v2,v3,v4,v5] (.node [v0,v172,v1,v2,v3,v4,v5] (.node [v0,v555,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v489,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v320,v1,v2,v3,v4,v5] (.node [v0,v226,v1,v2,v3,v4,v5] (.node [v0,v551,v1,v2,v3,v4,v5] (.node [v0,v148,v1,v2,v3,v4,v5] (.node [v0,v148,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v227,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1118,v1,v2,v3,v4,v5] (.node [v0,v340,v1,v2,v3,v4,v5] (.node [v0,v1119,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v321,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1120,v1,v2,v3,v4,v5] (.node [v0,v1121,v1,v2,v3,v4,v5] (.node [v0,v1122,v1,v2,v3,v4,v5] (.node [v0,v322,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1123,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1124,v1,v2,v3,v4,v5] (.node [v0,v1125,v1,v2,v3,v4,v5] (.node [v0,v319,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1126,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v295,v1,v2,v3,v4,v5] (.node [v0,v1127,v1,v2,v3,v4,v5] (.node [v0,v225,v1,v2,v149,v4,v5] (.node [v0,v225,v1,v2,v3,v4,v5] (.node [v0,v1128,v1,v2,v3,v4,v5] (.node [v0,v1129,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v225,v1,v2,v3,v373,v5] (.node [v0,v225,v1,v2,v3,v4,v151] .nil .nil) .nil)) (.node [v0,v323,v1,v2,v3,v4,v5] (.node [v0,v257,v1,v2,v3,v4,v5] (.node [v0,v1130,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1131,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v318,v1,v2,v3,v4,v5] (.node [v0,v164,v1,v2,v3,v152,v5] (.node [v0,v164,v1,v2,v3,v4,v354] (.node [v0,v164,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v164,v1,v2,v154,v4,v5] .nil .nil)) (.node [v0,v292,v1,v2,v157,v4,v5] (.node [v0,v292,v1,v2,v3,v4,v5] (.node [v0,v1132,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v292,v1,v3,v404,v4,v5] .nil .nil)))) (.node [v0,v496,v1,v2,v3,v4,v5] (.node [v0,v325,v1,v2,v3,v4,v5] (.node [v0,v494,v1,v2,v3,v4,v5] (.node [v0,v295,v2,v3,v440,v4,v5] (.node [v0,v295,v1,v2,v160,v4,v5] .nil .nil) .nil) (.node [v0,v326,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v493,v1,v2,v3,v4,v5] (.node [v0,v1133,v1,v2,v3,v4,v5] (.node [v0,v175,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1134,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v88,v1,v171,v3,v4,v5] (.node [v0,v1135,v1,v2,v3,v4,v5] (.node [v0,v1136,v1,v2,v3,v4,v5] (.node [v0,v1137,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v88,v1,v221,v3,v4,v5] .nil .nil)) (.node [v0,v88,v1,v147,v3,v4,v5] (.node [v0,v88,v1,v2,v86,v4,v5] (.node [v0,v88,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v88,v1,v3,v404,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v1138,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v455,v0,v1,v2,v3,v4,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v93,v1,v2,v3,v5] (.node [v0,v201,v1,v2,v3,v4,v5] (.node [v0,v1139,v1,v2,v3,v4,v5] (.node [v0,v1140,v1,v2,v3,v4,v5] (.node [v0,v88,v147,v3,v4,v5] (.node [v0,v88,v2,v3,v440,v4,v5] .nil .nil) .nil) (.node [v0,v1141,v1,v2,v3,v4,v5] (.node [v0,v1142,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1143,v1,v2,v3,v4,v5] (.node [v0,v1144,v1,v2,v3,v4,v5] (.node [v0,v1145,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1146,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v102,v1,v2,v3,v4,v5] (.node [v0,v53,v1,v2,v3,v4,v5] (.node [v0,v146,v2,v3,v4,v5] (.node [v0,v146,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v53,v2,v3,v4,v5] .nil .nil)) (.node [v0,v77,v1,v3,v4,v5] (.node [v0,v77,v1,v2,v3,v4,v5] (.node [v0,v102,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v93,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1147,v1,v2,v3,v4,v5] (.node [v0,v437,v1,v2,v3,v4,v5] (.node [v0,v1148,v1,v2,v3,v4,v5] (.node [v0,v107,v1,v2,v3,v4,v5] (.node [v0,v107,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1149,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v437,v2,v440,v4,v5] (.node [v0,v437,v2,v3,v440,v4,v5] (.node [v0,v437,v1,v2,v440,v4,v5] .nil .nil) .nil) (.node [v0,v1150,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1151,v1,v2,v3,v4,v5] (.node [v0,v1152,v1,v2,v3,v4,v5] (.node [v0,v1153,v1,v2,v3,v4,v5] (.node [v0,v1154,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1155,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1156,v1,v2,v3,v4,v5] (.node [v0,v584,v1,v2,v3,v4,v5] (.node [v0,v276,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v106,v1,v221,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v111,v1,v2,v3,v4,v125] (.node [v0,v416,v1,v2,v3,v4,v5] (.node [v0,v106,v2,v3,v4,v130,v5] (.node [v0,v106,v1,v2,v3,v130,v5] (.node [v0,v106,v1,v2,v3,v4,v79] (.node [v0,v106,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v106,v1,v2,v78,v4,v5] (.node [v0,v106,v1,v2,v3,v373,v5] .nil .nil) .nil)) (.node [v0,v430,v1,v2,v3,v4,v5] (.node [v0,v1157,v1,v2,v3,v4,v5] (.node [v0,v106,v2,v3,v130,v5] .nil .nil) .nil) (.node [v0,v256,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v589,v1,v2,v3,v4,v5] (.node [v0,v1158,v1,v2,v3,v4,v5] (.node [v0,v1159,v1,v2,v3,v4,v5] (.node [v0,v1160,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v588,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v111,v1,v2,v3,v169,v4] (.node [v0,v111,v1,v171,v2,v3,v4] (.node [v0,v1161,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v111,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1162,v1,v2,v3,v4,v5] (.node [v0,v111,v2,v3,v4,v125] (.node [v0,v111,v1,v2,v67,v4,v5] (.node [v0,v111,v1,v2,v3,v70,v5] (.node [v0,v111,v1,v2,v3,v4,v354] .nil .nil) .nil) (.node [v0,v111,v2,v3,v4,v5,v125] .nil .nil)) (.node [v0,v415,v1,v2,v3,v4,v5] (.node [v0,v427,v1,v2,v3,v4,v5] (.node [v0,v1163,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1164,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v57,v1,v2,v3,v4,v5] (.node [v0,v592,v1,v2,v3,v4,v5] (.node [v0,v593,v1,v2,v3,v4,v5] (.node [v0,v1165,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v6,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1,v2,v3,v4,v5] (.node [v0,v57,v2,v3,v4,v5,v207] (.node [v0,v57,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1166,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v106,v1,v2,v3,v169,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v932,v2,v3,v4,v5] (.node [v0,v1,v240,v2,v3,v4,v5] (.node [v0,v1,v182,v2,v3,v4,v5] (.node [v0,v1,v183,v2,v3,v4,v5] (.node [v0,v1,v1167,v2,v3,v4,v5] (.node [v0,v1,v1168,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1169,v2,v3,v4,v5] (.node [v0,v1,v184,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v229,v2,v3,v4,v5] (.node [v0,v1,v205,v2,v3,v4,v5] (.node [v0,v1,v235,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1170,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v566,v2,v3,v4,v5] (.node [v0,v1,v80,v2,v3,v4] (.node [v0,v1,v81,v2,v3,v5] (.node [v0,v1,v81,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v80,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v585,v2,v3,v4,v5] (.node [v0,v1,v590,v2,v3,v4,v5] (.node [v0,v1,v271,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1171,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v1172,v2,v3,v4,v5] (.node [v0,v1,v1173,v2,v3,v4,v5] (.node [v0,v1,v378,v2,v3,v4,v5] (.node [v0,v1,v1174,v2,v3,v4,v5] (.node [v0,v1,v1175,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1176,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v377,v2,v3,v4,v5] (.node [v0,v1,v60,v2,v3,v4,v5] (.node [v0,v1,v379,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1177,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v1178,v2,v3,v4,v5] (.node [v0,v1,v402,v3,v404,v4,v5] (.node [v0,v1,v402,v2,v404,v4,v5] (.node [v0,v1,v402,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v402,v404,v4,v5] .nil .nil)) (.node [v0,v1,v1179,v2,v3,v4,v5] (.node [v0,v1,v1180,v2,v3,v4,v5] (.node [v0,v1,v1181,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1182,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v74,v3,v4,v5] (.node [v0,v1,v1183,v2,v3,v4,v5] (.node [v0,v1,v221,v2,v3,v311,v5] (.node [v0,v1,v616,v2,v3,v4,v5] (.node [v0,v1,v273,v2,v3,v4,v5] (.node [v0,v1,v1184,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v221,v2,v3,v4,v5] (.node [v0,v1,v615,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v221,v3,v4,v311,v5] (.node [v0,v1,v221,v2,v3,v5,v115] (.node [v0,v1,v221,v2,v3,v373,v5] .nil .nil) .nil) (.node [v0,v1,v221,v3,v311,v5] .nil .nil))) (.node [v0,v1,v1185,v2,v3,v4,v5] (.node [v0,v1,v47,v2,v3,v5] (.node [v0,v1,v47,v2,v3,v4,v5] (.node [v0,v1,v1186,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1187,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v74,v2,v3,v4,v5] (.node [v0,v1,v1188,v2,v3,v4,v5] (.node [v0,v1,v1189,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v74,v3,v4,v130,v5] .nil .nil)))) (.node [v0,v1,v1190,v2,v3,v4,v5] (.node [v0,v1,v171,v2,v3,v4,v354] (.node [v0,v1,v171,v2,v3,v4,v5] (.node [v0,v1,v1191,v2,v3,v4,v5] (.node [v0,v1,v1192,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v171,v2,v3,v4,v309] .nil .nil)) (.node [v0,v1,v171,v3,v4,v309] (.node [v0,v1,v171,v3,v4,v5,v309] (.node [v0,v1,v171,v2,v3,v4,v115] .nil .nil) .nil) (.node [v0,v1,v1193,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v69,v2,v3,v4,v5] (.node [v0,v1,v1194,v2,v3,v4,v5] (.node [v0,v1,v1195,v2,v3,v4,v5] (.node [v0,v1,v1196,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1197,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1198,v2,v3,v4,v5] (.node [v0,v1,v69,v3,v4,v5,v125] (.node [v0,v1,v69,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1199,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v1200,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v1201,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v88,v2,v147,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v59,v3,v4] (.node [v0,v1,v2,v192,v3,v4,v5] (.node [v0,v1,v2,v1202,v3,v4,v5] (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v43,v3,v4,v5,v211] (.node [v0,v1,v43,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1203,v3,v4,v5] (.node [v0,v1,v2,v1204,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1205,v3,v4,v5] (.node [v0,v1,v2,v187,v3,v4,v5] (.node [v0,v1,v2,v1206,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v617,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v634,v3,v4,v5] (.node [v0,v1,v2,v51,v3,v4] (.node [v0,v1,v2,v1207,v3,v4,v5] (.node [v0,v1,v2,v245,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v51,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v91,v3,v5] (.node [v0,v1,v2,v91,v3,v4,v5] (.node [v0,v1,v2,v247,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v619,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1208,v3,v4,v5] (.node [v0,v1,v2,v915,v3,v4,v5] (.node [v0,v1,v2,v565,v3,v4,v5] (.node [v0,v1,v2,v636,v3,v4,v5] (.node [v0,v1,v2,v59,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1209,v3,v4,v5] (.node [v0,v1,v2,v283,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1210,v3,v4,v5] (.node [v0,v1,v2,v1211,v3,v4,v5] (.node [v0,v1,v2,v1212,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1213,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1214,v3,v4,v5] (.node [v0,v1,v2,v405,v3,v4,v5] (.node [v0,v1,v2,v82,v3,v4,v5] (.node [v0,v1,v2,v1215,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1216,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v75,v3,v4,v5] (.node [v0,v1,v2,v75,v147,v3,v5] (.node [v0,v1,v2,v1217,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v75,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v150,v4,v304,v5] (.node [v0,v1,v2,v370,v3,v4,v5] (.node [v0,v1,v2,v635,v3,v4,v5] (.node [v0,v1,v2,v87,v3,v4] (.node [v0,v1,v2,v87,v147,v3,v4] (.node [v0,v1,v2,v618,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v567,v3,v4,v5] (.node [v0,v1,v2,v87,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v147,v3,v4,v5] (.node [v0,v1,v2,v569,v3,v4,v5] (.node [v0,v1,v2,v570,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1218,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v358,v3,v4,v5] (.node [v0,v1,v2,v370,v4,v373,v5] (.node [v0,v1,v2,v370,v3,v373,v5] (.node [v0,v1,v2,v370,v3,v4,v44] .nil .nil) .nil) (.node [v0,v1,v2,v370,v373,v5] .nil .nil)) (.node [v0,v1,v2,v677,v3,v4,v5] (.node [v0,v1,v2,v685,v3,v4,v5] (.node [v0,v1,v2,v255,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v150,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v349,v3,v4,v5] (.node [v0,v1,v2,v353,v3,v4,v5] (.node [v0,v1,v2,v1219,v3,v4,v5] (.node [v0,v1,v2,v1220,v3,v4,v5] (.node [v0,v1,v2,v150,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1221,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v353,v4,v5,v354] (.node [v0,v1,v2,v353,v3,v41,v5] (.node [v0,v1,v2,v353,v3,v4,v354] .nil .nil) .nil) (.node [v0,v1,v2,v353,v4,v354] .nil .nil))) (.node [v0,v1,v2,v153,v4,v5,v302] (.node [v0,v1,v2,v153,v3,v4,v5] (.node [v0,v1,v2,v699,v3,v4,v5] (.node [v0,v1,v2,v697,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v153,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1222,v3,v4,v5] (.node [v0,v1,v2,v1223,v3,v4,v5] (.node [v0,v1,v2,v1224,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v703,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v568,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1225,v4,v5] (.node [v0,v1,v2,v3,v1226,v4,v5] (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v46,v3,v4,v5] (.node [v0,v1,v2,v64,v4,v5,v207] (.node [v0,v1,v2,v64,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v46,v4,v5,v211] (.node [v0,v1,v2,v46,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1227,v4,v5] (.node [v0,v1,v2,v3,v1228,v4,v5] (.node [v0,v1,v2,v3,v1229,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1230,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1231,v4,v5] (.node [v0,v1,v2,v3,v1232,v4,v5] (.node [v0,v1,v2,v3,v204,v4,v5] (.node [v0,v1,v2,v3,v1233,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1234,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1235,v4,v5] (.node [v0,v1,v2,v3,v1236,v4,v5] (.node [v0,v1,v2,v3,v1237,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1238,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v503,v4,v5] (.node [v0,v1,v2,v3,v1239,v4,v5] (.node [v0,v1,v2,v3,v1240,v4,v5] (.node [v0,v1,v2,v3,v1241,v4,v5] (.node [v0,v1,v2,v3,v1242,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1243,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1244,v4,v5] (.node [v0,v1,v2,v3,v1245,v4,v5] (.node [v0,v1,v2,v3,v1246,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1247,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v505,v4,v5] (.node [v0,v1,v2,v3,v502,v4,v5] (.node [v0,v1,v2,v3,v1248,v4,v5] (.node [v0,v1,v2,v3,v1249,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1250,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v223,v4,v5] (.node [v0,v1,v2,v3,v495,v4,v5] (.node [v0,v1,v2,v3,v504,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v149,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v169,v4,v5] (.node [v0,v1,v2,v3,v94,v4,v5] (.node [v0,v1,v2,v3,v1251,v4,v5] (.node [v0,v1,v2,v3,v160,v4,v5] (.node [v0,v1,v2,v3,v157,v4,v5] (.node [v0,v1,v2,v3,v154,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v898,v4,v5] (.node [v0,v1,v2,v3,v86,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1252,v4,v5] (.node [v0,v1,v2,v3,v899,v4,v5] (.node [v0,v1,v2,v3,v78,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v67,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1253,v4,v5] (.node [v0,v1,v2,v3,v1254,v4,v5] (.node [v0,v1,v2,v3,v1255,v4,v5] (.node [v0,v1,v2,v3,v440,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1256,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v95,v4,v5] (.node [v0,v1,v2,v3,v1257,v4,v5] (.node [v0,v1,v2,v3,v1258,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v404,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v68,v5] (.node [v0,v1,v2,v3,v726,v4,v5] (.node [v0,v1,v2,v3,v169,v115] (.node [v0,v1,v2,v3,v169,v5,v115] (.node [v0,v1,v2,v3,v169,v4,v115] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1259,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v725,v4,v5] (.node [v0,v1,v2,v3,v1260,v4,v5] (.node [v0,v1,v2,v3,v1261,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v68,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v156,v5] (.node [v0,v1,v2,v3,v734,v4,v5] (.node [v0,v1,v2,v3,v1262,v4,v5] (.node [v0,v1,v2,v3,v68,v5,v125] .nil .nil) .nil) (.node [v0,v1,v2,v3,v156,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v159,v5] (.node [v0,v1,v2,v3,v159,v4,v5] (.node [v0,v1,v2,v3,v156,v5,v207] .nil .nil) .nil) (.node [v0,v1,v2,v3,v159,v5,v211] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v167,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v64,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1263,v5] (.node [v0,v1,v2,v3,v4,v1264,v5] (.node [v0,v1,v2,v3,v4,v1265,v5] (.node [v0,v1,v2,v3,v4,v1266,v5] (.node [v0,v1,v2,v3,v4,v1267,v5] (.node [v0,v1,v2,v3,v4,v206,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v280,v5] (.node [v0,v1,v2,v3,v4,v1268,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1269,v5] (.node [v0,v1,v2,v3,v4,v1270,v5] (.node [v0,v1,v2,v3,v4,v1271,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v389,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1272,v5] (.node [v0,v1,v2,v3,v4,v49,v5] (.node [v0,v1,v2,v3,v4,v833,v5] (.node [v0,v1,v2,v3,v4,v61,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1273,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1274,v5] (.node [v0,v1,v2,v3,v4,v1275,v5] (.node [v0,v1,v2,v3,v4,v1276,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v83,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v152,v5] (.node [v0,v1,v2,v3,v4,v545,v5] (.node [v0,v1,v2,v3,v4,v1277,v5] (.node [v0,v1,v2,v3,v4,v1278,v5] (.node [v0,v1,v2,v3,v4,v105,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1279,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1280,v5] (.node [v0,v1,v2,v3,v4,v304,v5] (.node [v0,v1,v2,v3,v4,v544,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v842,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v73] (.node [v0,v1,v2,v3,v4,v614,v5] (.node [v0,v1,v2,v3,v4,v1281,v5] (.node [v0,v1,v2,v3,v4,v1282,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1283,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v113,v5] (.node [v0,v1,v2,v3,v4,v73,v5] (.node [v0,v1,v2,v3,v4,v73,v130] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v70,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v41,v5] (.node [v0,v1,v2,v3,v4,v621,v5] (.node [v0,v1,v2,v3,v4,v1284,v5] (.node [v0,v1,v2,v3,v4,v1285,v5] (.node [v0,v1,v2,v3,v4,v130,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1286,v5] (.node [v0,v1,v2,v3,v4,v1287,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v851,v5] (.node [v0,v1,v2,v3,v4,v1288,v5] (.node [v0,v1,v2,v3,v4,v311,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v850,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v155,v5] (.node [v0,v1,v2,v3,v4,v1289,v5] (.node [v0,v1,v2,v3,v4,v1290,v5] (.node [v0,v1,v2,v3,v4,v373,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v155] .nil .nil)) (.node [v0,v1,v2,v3,v4,v158,v5] (.node [v0,v1,v2,v3,v4,v158] (.node [v0,v1,v2,v3,v4,v155,v207] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v158,v211] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v392] (.node [v0,v1,v2,v3,v4,v5,v1291] (.node [v0,v1,v2,v3,v4,v5,v1292] (.node [v0,v1,v2,v3,v4,v5,v258] (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1293] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1294] (.node [v0,v1,v2,v3,v4,v5,v1295] (.node [v0,v1,v2,v3,v4,v5,v288] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1296] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1297] (.node [v0,v1,v2,v3,v4,v5,v50] (.node [v0,v1,v2,v3,v4,v5,v58] (.node [v0,v1,v2,v3,v4,v5,v1298] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1299] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v84] (.node [v0,v1,v2,v3,v4,v5,v1300] (.node [v0,v1,v2,v3,v4,v5,v1301] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1302] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v586,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1303] (.node [v0,v1,v2,v3,v4,v5,v79] (.node [v0,v1,v2,v3,v4,v5,v151] (.node [v0,v1,v2,v3,v4,v5,v553] (.node [v0,v1,v2,v3,v4,v5,v550] (.node [v0,v1,v2,v3,v4,v5,v1304] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1305] (.node [v0,v1,v2,v3,v4,v5,v302] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v629] (.node [v0,v1,v2,v3,v4,v5,v1306] (.node [v0,v1,v2,v3,v4,v5,v1307] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1308] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v637] (.node [v0,v1,v2,v3,v4,v5,v1309] (.node [v0,v1,v2,v3,v4,v5,v125] (.node [v0,v1,v2,v3,v4,v5,v603] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1310] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v44] (.node [v0,v1,v2,v3,v4,v5,v1311] (.node [v0,v1,v2,v3,v4,v5,v309] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v354] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1312] (.node [v0,v1,v2,v3,v4,v5,v1313] (.node [v0,v1,v2,v3,v4,v5,v1314] (.node [v0,v1,v2,v3,v4,v5,v115] (.node [v0,v1,v2,v3,v4,v5,v1315] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1316] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v211] (.node [v0,v1,v2,v3,v4,v5,v207] (.node [v0,v1,v2,v3,v4,v5,v383] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v571] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1317] (.node [v0,v1,v2,v3,v4,v5,v1318] (.node [v0,v1,v2,v3,v4,v5,v1319] (.node [v0,v1,v2,v3,v4,v5,v1320] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1321] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1322] (.node [v0,v1,v2,v3,v4,v5,v1323] (.node [v0,v1,v2,v3,v4,v5,v1324] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1325] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v154,v4,v5] (.node [v0,v1,v2,v3,v49,v5] (.node [v0,v1,v2,v3,v4,v79] (.node [v0,v1,v2,v3,v4,v103] (.node [v0,v1,v2,v3,v4,v84] (.node [v0,v1,v2,v3,v4,v50] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v151] (.node [v0,v1,v2,v3,v4,v302,v354] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v354,v115] (.node [v0,v1,v2,v3,v4,v44] (.node [v0,v1,v2,v3,v4,v125,v115] .nil .nil) .nil) (.node [v0,v1,v2,v3,v61,v5] .nil .nil))) (.node [v0,v1,v2,v3,v70,v5] (.node [v0,v1,v2,v3,v304,v373,v5] (.node [v0,v1,v2,v3,v105,v5] (.node [v0,v1,v2,v3,v83,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v152,v5] .nil .nil)) (.node [v0,v1,v2,v3,v373,v5,v115] (.node [v0,v1,v2,v3,v41,v5] (.node [v0,v1,v2,v3,v130,v5,v115] .nil .nil) .nil) (.node [v0,v1,v2,v149,v4,v5] .nil .nil)))) (.node [v0,v1,v3,v95,v4,v5] (.node [v0,v1,v2,v67,v4,v5] (.node [v0,v1,v2,v86,v4,v5] (.node [v0,v1,v2,v160,v4,v5] (.node [v0,v1,v2,v157,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v78,v4,v5] .nil .nil)) (.node [v0,v1,v2,v440,v4,v5,v354] (.node [v0,v1,v2,v440,v4,v373,v5] (.node [v0,v1,v2,v440,v404,v4,v5] .nil .nil) .nil) (.node [v0,v1,v82,v3,v4,v5] .nil .nil))) (.node [v319,v1,v2,v3,v495,v4,v5] (.node [v0,v2,v3,v94,v4,v5] (.node [v0,v60,v2,v3,v4,v5] (.node [v0,v1,v3,v404,v4,v5,v207] .nil .nil) .nil) (.node [v0,v2,v3,v440,v4,v5,v211] .nil .nil)) (.node [v292,v1,v2,v3,v4,v5,v207] (.node [v164,v1,v2,v3,v4,v5,v302] (.node [v225,v1,v2,v3,v4,v304,v5] .nil .nil) .nil) (.node [v295,v1,v2,v3,v4,v5,v211] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v58] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v103] tree_6rrrl tree_6rrrr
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
def tree_6r : BinaryTree (List W) := .node [v0,v1,v43,v2,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v13,v0,v1,v2,v3,v4,v103] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v199,v0,v1,v2,v3,v4,v5] (.node [v236,v0,v1,v2,v3,v4,v5] (.node [v195,v0,v1,v2,v3,v4,v5] (.node [v176,v0,v1,v2,v3,v4,v5] (.node [v162,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v179,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v224,v0,v1,v2,v3,v4,v5] (.node [v200,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v228,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v28,v0,v1,v2,v4,v5] (.node [v202,v0,v1,v2,v3,v4,v5] (.node [v252,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v28,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v343,v0,v1,v2,v3,v4,v5] (.node [v341,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v253,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v56,v0,v1,v2,v3,v4,v5] (.node [v237,v0,v1,v2,v3,v4,v5] (.node [v42,v0,v1,v2,v3,v4,v5] (.node [v289,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v344,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v291,v0,v1,v2,v3,v4,v5] (.node [v180,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v290,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v294,v0,v1,v2,v3,v4,v5] (.node [v230,v0,v1,v2,v3,v4,v5] (.node [v342,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v177,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v13,v0,v1,v2,v4,v5] (.node [v13,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v303,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v495,v4,v5] (.node [v0,v106,v1,v2,v3,v4,v5] (.node [v0,v292,v1,v2,v3,v4,v5] (.node [v0,v225,v1,v2,v3,v4,v5] (.node [v0,v319,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v164,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v88,v1,v2,v3,v4,v5] (.node [v0,v295,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v437,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v171,v2,v3,v4,v5] (.node [v0,v1,v402,v2,v3,v4,v5] (.node [v0,v111,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v221,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v370,v3,v4,v5] (.node [v0,v1,v2,v147,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v353,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v302] (.node [v0,v1,v2,v3,v4,v304,v5] (.node [v0,v1,v2,v3,v404,v4,v5] (.node [v0,v1,v2,v3,v440,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v169,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v311,v5] (.node [v0,v1,v2,v3,v4,v130,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v373,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v115] (.node [v0,v1,v2,v3,v4,v5,v309] (.node [v0,v1,v2,v3,v4,v5,v125] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v354] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v211] (.node [v0,v1,v2,v3,v4,v5,v207] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v301,v0,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.or, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [12, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3941133000 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123150

open PEqualNP.Outside.L_meta_123150 in
theorem PEqualNP.Outside.L_meta_123150 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941133000 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941133000 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3941133000 * 2 ^ 32 + 3939019392) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

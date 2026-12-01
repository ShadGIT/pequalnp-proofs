import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123096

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

def v0 : W := 0x3e3f87f1f8fffc28da1581a36b6
def v1 : W := 0xd3c7f98e8f1f1e4e17c632385c5
def v2 : W := 0xe3f8fe0f0fe3e18da3b82c368e8
def v3 : W := 0xfc00fffff003ffd0016b7f4005b
def v4 : W := 0xffff000ffffc03f36c001ecdb00
def v5 : W := 0xfffffff0000003fffefec000000
def v6 : W := 0x3e3f87f1f8fffc2048010181212
def v7 : W := 0xe3f8fe0f0fe3e18121282c04848
def v8 : W := 0xfc00fffff00003d0006a5e40000
def v9 : W := 0x2fc706717f1ce19e16ad4d7859e
def v10 : W := 0xfffffffffffc03f36c6a5ecdb00
def v11 : W := 0x1ff801f0ffe01e5da2d353768b3
def v12 : W := 0x1c0701f0f01fe27ecfd272fb3e8
def v13 : W := 0x2c38067170e31dbd7bac6cf5ec5
def v14 : W := 0xd3c7f98e8f1f1e4205423208141
def v15 : W := 0x303f078180fcffc3b47e1e0ed2d
def v16 : W := 0xc23f780e08fc03f8db7efee36ed
def v17 : W := 0xc1c0780e0703ffdbb67fdf6edb6
def v18 : W := 0xedf87e7f77e0e266cdd3b39b373
def v19 : W := 0xddc779fef71c1da579adad95e5e
def v20 : W := 0xff8fffc0001013fe36ff
def v21 : W := 0xff003fc0001013f4005b
def v22 : W := 0x3fffff00ffffc236d6b618db5b
def v23 : W := 0x3fc0c9395a1324f7
def v24 : W := 0x3fc000101210005b
def v25 : W := 0x3e00c839020320e8
def v26 : W := 0x1c0701f0f01c02724c4252c9300
def v27 : W := 0x31c0c138420304c5
def v28 : W := 0x2c38067170e001b168284cc5a00
def v29 : W := 0x3fc08921581224b6
def v30 : W := 0xc1c0780e070003d3246a5e4c900
def v31 : W := 0xef71c1c0001012d95e5e
def v32 : W := 0xffffc000101218db5b
def v33 : W := 0x3fc0c9395a1324fe
def v34 : W := 0xf77e0e0000101339b373
def v35 : W := 0x2c38f98170e31dbd7bc62cf5ec5
def v36 : W := 0x1c07fe00f01fe27ecfb832fb3e8
def v37 : W := 0xc1c087fe0703ffdbb6159f6edb6
def v38 : W := 0xfff00000000c92fec000000
def v39 : W := 0xffffffc0001013fcdb5b
def v40 : W := 0xffffffc0001012db7efe
def v41 : W := 0xfffe3fc0001013f768fb
def v42 : W := 0xfff1ffc0001013f785df
def v43 : W := 0xffffffc00010133bb7f7
def v44 : W := 0xfff000000000006a4000000
def v45 : W := 0xfff00003fc00016b610005b
def v46 : W := 0x3fffff00ffc00236c6a408db00
def v47 : W := 0x3ff00000ffffc236d01218db5b
def v48 : W := 0xfff00003fc0c93bda1324fe
def v49 : W := 0x3ff000ff003fc2fff95bf4005b
def v50 : W := 0x3ff00000ffc002bfe1480affa4
def v51 : W := 0x23f0001f8fffc28da1581a36b6
def v52 : W := 0x3c0087f1f003fc0000010100012
def v53 : W := 0x23f000008fc0028da1480a36a4
def v54 : W := 0xfffffffc000c92fedecdb00
def v55 : W := 0xc000780e000003d0016a7e40049
def v56 : W := 0x3ff000008fc002ffe9480a36a4
def v57 : W := 0x3f800000fe0000da29000368a0
def v58 : W := 0x1c0001f0f0001e5000435340013
def v59 : W := 0x3c700000f1c000e16840038584
def v60 : W := 0x2c0006717000e19000294d4001a
def v61 : W := 0xc1c07801f8ffffd724eb41a36b6
def v62 : W := 0x3ff00000ffc002ede9480bb7a4
def v63 : W := 0x3ff00000ffc002dfa9480b7ea4
def v64 : W := 0x3ff00000ffffc2fff95a18db5b
def v65 : W := 0xfffffffffffffff36d6b7fcdb5b
def v66 : W := 0x3ff000ffffc00236c001ecdb00
def v67 : W := 0xfc00fff0000003dc92fec000000
def v68 : W := 0x2c38067170e0e1b168294dc5a1a
def v69 : W := 0x3fffff00000002ffefec000000
def v70 : W := 0x3fffff0000000236c6a4000000
def v71 : W := 0x1c0701f0f01c1e724c4353c9313
def v72 : W := 0xfc00fff0000003d0006a4000000
def v73 : W := 0xfffffffffffc03fffefedecdb00
def v74 : W := 0xfffffff00ffc03fffefec08db00
def v75 : W := 0xfffffff0000003f36c6a4000000
def v76 : W := 0xfffffffff00003fffefede40000
def v77 : W := 0xc000070700001a168298d85a1a
def v78 : W := 0x3fffffffffc00236c6a5ecdb00
def v79 : W := 0xc1c0780e070003d3256a7e4c949
def v80 : W := 0xc000070700002624c439389313
def v81 : W := 0xfff00003fc0c93d7a1324f7
def v82 : W := 0xfffffff0f01c03fffefed2c9300
def v83 : W := 0x1c0701f0f01c1e625c479389717
def v84 : W := 0x1c0001fff003fe5001437f4005b
def v85 : W := 0x12078180881f1c0812040020484
def v86 : W := 0xfffffffffffffe6edfd7b3bb7f7
def v87 : W := 0xfc00fffff003fe4001433300053
def v88 : W := 0xffff000ffffc02624c001289300
def v89 : W := 0xe3f8fe0f0fe3e00c839020320e0
def v90 : W := 0x1c0001f0f003fe500143734005b
def v91 : W := 0x1c0701f0f01c1c2058058181616
def v92 : W := 0xc1c0780e0700018521a82c14848
def v93 : W := 0x1c00fff0f003fe50016b734005b
def v94 : W := 0x1c0701ff0fe3e2725d46ec368e8
def v95 : W := 0x1c0701f0f01c1e725c47d3c9716
def v96 : W := 0x1c0701f0f01fe2725d46f2fb3e8
def v97 : W := 0xe3f8fff00000018db2fec000000
def v98 : W := 0x1c07fff00000027edefec000000
def v99 : W := 0x1ff801ff0fe3e25da3d26c368e8
def v100 : W := 0xfc07fff0000003f25c6ec000000
def v101 : W := 0xfff8ffffffe3ffd1216b7f4485b
def v102 : W := 0xffffffff0fe003fffefecc04800
def v103 : W := 0xfffffff00fe003fffefec0368a0
def v104 : W := 0xfff8fff0000003dda2fa4000000
def v105 : W := 0x2c00067ff003fd9001297f4005b
def v106 : W := 0x2238860108e3e008821000220a0
def v107 : W := 0xfffffffffffffdadfbbdadb7efe
def v108 : W := 0xfc00fffff003fd8001292d0005a
def v109 : W := 0xffff000ffffc01a168000c85a00
def v110 : W := 0xd3c7f98e8f1f1c0c138420304c4
def v111 : W := 0x2c0006717003fd9001296d4005b
def v112 : W := 0x2c38067170e0e020c8118183232
def v113 : W := 0xc1c0780e0700024605c23218141
def v114 : W := 0x2c00fff17003fd90016b6d4005b
def v115 : W := 0x2c38067170e0e1a1e8398d87a3a
def v116 : W := 0x2fc7067e8f1f1d9e17ac72385c5
def v117 : W := 0xfffffff170e003fffefeccc5a00
def v118 : W := 0x2c38067e8f1f1db1e938f2385c5
def v119 : W := 0x2c38067170e0e1b1e839cdc7a32
def v120 : W := 0x2c38067170e31db1e938ecf5ec5
def v121 : W := 0xd3c7fff00000024e96fec000000
def v122 : W := 0x2c38fff0000001bdfafec000000
def v123 : W := 0xfc38fff0000003f1e87ac000000
def v124 : W := 0xffc7ffffff1fffd2056b7f4815b
def v125 : W := 0xfffffffe8f1c03fffefed208100
def v126 : W := 0xfffffff00f1c03fffefec038584
def v127 : W := 0xffc7fff0000003de16ee4000000
def v128 : W := 0x323f878188fffc08921400224a4
def v129 : W := 0xfffffffffffffc2cdb95a1b36f6
def v130 : W := 0xeff8fe70000001bdeab8c000000
def v131 : W := 0xdfc7f9f00000027e5ec6c000000
def v132 : W := 0xcfc0f8700000003c4a80c000000
def v133 : W := 0xfffffff180fcfffffefede0ed2d
def v134 : W := 0xfffffff100e0e3fffefecc06828
def v135 : W := 0xfffffff0801c1ffffefed208505
def v136 : W := 0xc1c0000e070003d324001e4c900
def v137 : W := 0x3e3f87f1f8fc002048000081200
def v138 : W := 0x3e3f0001f8fc002048000081200
def v139 : W := 0x323f878188ffffcbb67e1e2edad
def v140 : W := 0xfe3ffff008fc03f8da7ec0a36a4
def v141 : W := 0xfdc0fffe070003d3246a5e4c900
def v142 : W := 0xfe3ffff1f8fc03f0486a4081200
def v143 : W := 0x10070180801c1e4214461208505
def v144 : W := 0x2038060100e0e181a0380c06828
def v145 : W := 0x3e3f87f008fc0028da1480a36a4
def v146 : W := 0xfc00fff1f003ffd0006b4100012
def v147 : W := 0x3c0087f1f003fe5000435340013
def v148 : W := 0x3c0087f1f003fc000101210005b
def v149 : W := 0xfe3ffffff8fffff8db7fffe36ff
def v150 : W := 0xfe3ffffff8fc03f8da7edec1200
def v151 : W := 0x3c0087f1f003fd9000294d4001a
def v152 : W := 0x3c00fff1f003fc00016b610005b
def v153 : W := 0x3c0087fff003fc0001013f4005b
def v154 : W := 0x3e3f7801f8fffc2448eb41a36b6
def v155 : W := 0x3e3f87f1f8fc0028da148081200
def v156 : W := 0xfc00fffff003ffd0006b5f40012
def v157 : W := 0xfffffffffffffffbfe7fdfeffb6
def v158 : W := 0xfc00000ff00003d000001e40000
def v159 : W := 0xd1c7798e871c1e4615c63218545
def v160 : W := 0xc3c7f80e8f1f1c0e178432385c5
def v161 : W := 0xc3c0f80e0f03000c038020300c0
def v162 : W := 0xf3ffff8f8fffffcfb7fe3e3eded
def v163 : W := 0x3e3f87f1f8fffc28da158181212
def v164 : W := 0x3e3f87f1f8fffc20480101a36b6
def v165 : W := 0xc3c7780e8f1f1e4e17c632385c5
def v166 : W := 0xcfc0f87e7f03002c4b81a1b12d2
def v167 : W := 0xc3f8f80f0fe3e00da3902c368e8
def v168 : W := 0xc3f8780f0fe3e18da3b82c368e8
def v169 : W := 0xd000f98e80031e4001423200041
def v170 : W := 0xffc7ffffff1fffde17ef7f785df
def v171 : W := 0xd3c7f98e8f1c024204421208100
def v172 : W := 0xffffffffffff1fff7fee7efdfc5
def v173 : W := 0xd3c7f9817f1ce24e16c70d7859e
def v174 : W := 0xd3c7067e8f1f1e428538f2385c5
def v175 : W := 0xd3c7f98e8f1c1e4214461208505
def v176 : W := 0xd3c7f98e8f1f1e42054232385c5
def v177 : W := 0xfc00fffff00003dc92fede40000
def v178 : W := 0xe3f8fe0f0fe3e18121282c368e8
def v179 : W := 0xe3f8fe0f0fe0018120280c04800
def v180 : W := 0xffffffffffffe3ffeffa7effbe8
def v181 : W := 0xe3f801ff0fe3e1813146ec368e8
def v182 : W := 0xe1f87e0f07e0e185a1b82c16868
def v183 : W := 0xe000fe0f0003e18001282c00048
def v184 : W := 0xfff8ffffffe3ffdda3fb7f768fb
def v185 : W := 0xe3f8fe00ffe01d8da2b913768b3
def v186 : W := 0xe3f8fe0f0fe0e181a0380c06828
def v187 : W := 0xfc00fff008fc03d0006a40a36a4
def v188 : W := 0xfc00000ff003ffdc9395bf4005b
def v189 : W := 0xfc00000ff003ffd001013f4005b
def v190 : W := 0xe3f8fe0f0fe3e189a2380c268a0
def v191 : W := 0xfc0087fff003ffd000011f40012
def v192 : W := 0xffff87fffffffff36c011fcdb12
def v193 : W := 0xffff000ffffffff36d013fcdb5b
def v194 : W := 0xfffff9fffffc03f36c425ecdb00
def v195 : W := 0xfffffffffffc03f36c421ecdb00
def v196 : W := 0xfffffffffffc03f36c281ecdb00
def v197 : W := 0xffff79fffffc03f36c6a5ecdb00
def v198 : W := 0xffff00000ffffff36d01218db5b
def v199 : W := 0xfc00fffffffc03dc92fedecdb00
def v200 : W := 0xffff7e7ffffc03f36c6a5ecdb00
def v201 : W := 0xfffffffffffc03f24c6a5289300
def v202 : W := 0xfffffffffffc02624c421289300
def v203 : W := 0xfffffffffffc01a168280c85a00
def v204 : W := 0xfffffe7ffffc03f36c285ecdb00
def v205 : W := 0xfffffffffffc03f1686a4c85a00
def v206 : W := 0xfffffffffffc03f36c6a5ecdb01
def v207 : W := 0xd3c7f98e8f1f1e4a16461228584
def v208 : W := 0xe3f8fe0f0fe3fd8db3bc2c36ced
def v209 : W := 0xfdc0fffff703ffd521eb7f5485b
def v210 : W := 0xffffffffffffe3f36c6a5ecdb00
def v211 : W := 0xfffffffffffce3f36c6a5ecdb08
def v212 : W := 0xfffffffffffc1ff36c6a5ecdb01
def v213 : W := 0xfffffffffffc03f36c6adecdb00
def v214 : W := 0xffffffffffff1ff36c6a5ecdb00
def v215 : W := 0xfdc0fffff70003d724ea5e4c900
def v216 : W := 0xfdc0fffff003ffd725eb7f4005b
def v217 : W := 0xfc00fffff003ffdc93ffff4005b
def v218 : W := 0xfdc0fffff703ffd3256b7f4c95b
def v219 : W := 0xfff8fffff003ffdda3fb7f4005b
def v220 : W := 0xffc7ffffff1c03de16ee5e48100
def v221 : W := 0xffc7fffff003ffde17ef7f4005b
def v222 : W := 0xfdc0fffff703ffd605eb7f5815b
def v223 : W := 0xffffffffffffffd3256b7f4c95b
def v224 : W := 0xfff8ffffffe003dda2fa5e44800
def v225 : W := 0xe3f8fe0f0fe3e18db3bcac368e8
def v226 : W := 0x3e3f87f1f8fffc2cda9581a36b6
def v227 : W := 0xd3c7f98e8f1ffe4e97d6323a5ed
def v228 : W := 0xfff8ffff0fe3e18da3b82c368e8
def v229 : W := 0xf3ffff8f8ffffd8db3bc2c36cec
def v230 : W := 0xeff8fe7f0fe3e19da3b86c368e8
def v231 : W := 0xd3c7f98e8f1f1e4e97d6b2385c5
def v232 : W := 0xffc7fffe8f1f1e4e17c632385c5
def v233 : W := 0xf3ffff8f8ffffe4e97d6323a5e5
def v234 : W := 0xdfc7f9fe8f1f1e5e17c672385c5
def v235 : W := 0xf3ffff8f8ffffc0c939420324e4
def v236 : W := 0x3e3ffff00000002cdafec000000
def v237 : W := 0x3e3f87fe08fc0028db14bee36ed
def v238 : W := 0xc1c0fff0000003dfb6fec000000
def v239 : W := 0xc1c0780e0703ffd724eb5f6edb6
def v240 : W := 0xfffffff0000001adfabc8000000
def v241 : W := 0xfffffff008fc03fffefec0a36a4
def v242 : W := 0xc23f7801f8fffff8da7fc1a36b6
def v243 : W := 0xfffffffe070003fffefede4c900
def v244 : W := 0xfffffff1f8fc03fffefec081200
def v245 : W := 0xfe3ffff0000003f8da7ec000000
def v246 : W := 0xfdc0fff0000003d724ea4000000
def v247 : W := 0xddc779f0000001a578ac8000000
def v248 : W := 0xd1c7798e871c1c0411842010444
def v249 : W := 0xddc779f0000003f77ceec000000
def v250 : W := 0xe1f87e0f07e0e00481902012060
def v251 : W := 0xfffffff108e3e3fffefec0220a0
def v252 : W := 0xedf87e7000000266ccd28000000
def v253 : W := 0xedf87e70000003f7ecfac000000
def v254 : W := 0xfffffff0881f1ffffefec020484
def v255 : W := 0xfffffff00000026eded68000000
def v256 : W := 0xfffffffffffc03f36c6a5ecdb08
def v257 : W := 0xfe3ffff1f8fffff8da7fc1a36b6
def v258 : W := 0xc92948000000
def v259 : W := 0x0
def v260 : W := 0x31c00010020304c5
def v261 : W := 0x2c38067170e001b1e838ccc5a00
def v262 : W := 0x3e000010020320e8
def v263 : W := 0x1c0701f0f01c02725c46d2c9300
def v264 : W := 0x3ff00000ffc002ffe94808db00
def v265 : W := 0x3ff00000ffc00236c00008db00
def v266 : W := 0x3fc00000101224b6
def v267 : W := 0xc1c0780e070003d724ea5e4c900
def v268 : W := 0xffff00000ffc03f36c00008db00
def v269 : W := 0x3fc00010121324f7
def v270 : W := 0x3fc00010121224ff
def v271 : W := 0x3fc00010121320fb
def v272 : W := 0x3fc00010121304df
def v273 : W := 0x3fc00010121324fe
def v274 : W := 0xf0001c0000011340013
def v275 : W := 0xe3f8fe000fe0018da2b800368a0
def v276 : W := 0x8fc0000000000a36a4
def v277 : W := 0x1f8fffc00000101a36b6
def v278 : W := 0x3e3f87fffffffc28db15b3bb7f7
def v279 : W := 0x1f003fc0000010100012
def v280 : W := 0x3e3f87fff8fffc28db15bfe36ff
def v281 : W := 0x17003fc0001012d4005b
def v282 : W := 0x17000e00000010d4001a
def v283 : W := 0xd3c7f9800f1c024e16c60038584
def v284 : W := 0xf003fc000101334005b
def v285 : W := 0x1f003fc000101210005b
def v286 : W := 0x3e3f87fffffffc28db15adb7efe
def v287 : W := 0xe0000000001003e40049
def v288 : W := 0x1f8fffc00010121a36ff
def v289 : W := 0xc1c07800000003d724ea4000000
def v290 : W := 0x1f8fffc00010121b36fe
def v291 : W := 0x1f8fffc00010121b36f7
def v292 : W := 0xe8f1f1c00010032385c5
def v293 : W := 0x2c380670000001b1e838c000000
def v294 : W := 0xe80031c0001003200041
def v295 : W := 0xd3c7f98fff1ffe4e17c73f785df
def v296 : W := 0xe0003fc0001013f4005b
def v297 : W := 0xe8003fc000101330005b
def v298 : W := 0x2c38067100e0e1b1e838cc06828
def v299 : W := 0xf0fe3e00001002c368e8
def v300 : W := 0xef0031c0001013340053
def v301 : W := 0xe8f1ffc00010133385df
def v302 : W := 0xd3c7f98ffffffe4e17c733bb7f7
def v303 : W := 0xef0001c0001013f4005b
def v304 : W := 0xe8f1ffc000101333a5f7
def v305 : W := 0xf0003fc0001012d0005b
def v306 : W := 0xeff1f1c00010133b97d7
def v307 : W := 0xeff1f1c00010133785d7
def v308 : W := 0xf0003e00001002c00048
def v309 : W := 0xe3f8fe0fffe3fd8da3b93f768fb
def v310 : W := 0x1c0701f0801c1e725c46d208505
def v311 : W := 0x1c0701f0000002725c46c000000
def v312 : W := 0xf7000e00001013f4005b
def v313 : W := 0xe3f8fe0ffffffd8da3b92db7efe
def v314 : W := 0xf0fe3fc0001012d36cfe
def v315 : W := 0xf0fe3fc0001012d368fb
def v316 : W := 0xff000000000001e40000
def v317 : W := 0xf7fe3e00001012d768fa
def v318 : W := 0xf7003e00001012d4005a
def v319 : W := 0xf7fe3e00001012db7afa
def v320 : W := 0xff003fc0001012d0005a
def v321 : W := 0x3ff00000fe0002ffe9480368a0
def v322 : W := 0xfe000003e00c83b820320e8
def v323 : W := 0x1c070000f01c02724c0012c9300
def v324 : W := 0x87f00003fc08921581224b6
def v325 : W := 0xff003fc0001013300053
def v326 : W := 0xf98000031c0c13c620304c5
def v327 : W := 0x2c38000170e001b168000cc5a00
def v328 : W := 0x3ff00000000002ffe948000000
def v329 : W := 0x3ff00000f1c002ffe948038584
def v330 : W := 0xffff87fffffffffbfe159feffb6
def v331 : W := 0xd3c7000e8f1c024204001208100
def v332 : W := 0xfffff98fffff1fff7fc63efdfc5
def v333 : W := 0xfc00fff00003ffd0016b610005b
def v334 : W := 0xe3f8000f0fe0018120000c04800
def v335 : W := 0xfffffe0fffffe3ffefb83effbe8
def v336 : W := 0xfc00fffe000003d0016a7e40049
def v337 : W := 0xfc00fff17000e3d0006b4d4001a
def v338 : W := 0xfc00fff0f0001fd0006b5340013
def v339 : W := 0xfc00ffff0003e3d0016a6c00048
def v340 : W := 0xfc00fffe80031fd0016a7200041
def v341 : W := 0xfc00fffff8ffffd0016b7fe36ff
def v342 : W := 0xfc00ffffffe3ffd0016b7f768fb
def v343 : W := 0xfc00ffffff1fffd0016b7f785df
def v344 : W := 0xfc00ffffffffffd0016b7fcdb5b
def v345 : W := 0xff003fe5001437f4005b
def v346 : W := 0xff003fc0001013f704df
def v347 : W := 0xff003fc0001013f624ff
def v348 : W := 0xff003fd9001297f4005b
def v349 : W := 0xff003fc0001013f720fb
def v350 : W := 0xff0e3fc0001013f4687b
def v351 : W := 0xff01ffc0001013fc165f
def v352 : W := 0xff01ffc0001013f4855f
def v353 : W := 0xff01ffc0001013fc935b
def v354 : W := 0xff0e3fc0001013fc5a5b
def v355 : W := 0xff0e3fc0001013fc327b
def v356 : W := 0xfff1ffc0001013f4815b
def v357 : W := 0xff8fffc00010133a36f7
def v358 : W := 0xff81ffc0001013f604df
def v359 : W := 0xff703fc0001013f5485b
def v360 : W := 0xff703fc0001013f4c95b
def v361 : W := 0xff703fc0001013f5815b
def v362 : W := 0xff8fffc0001012da36fe
def v363 : W := 0xff8e3fc0001013f620fb
def v364 : W := 0xfff03fc0001013f700db
def v365 : W := 0xff8fffc0001013fc125b
def v366 : W := 0xfff1ffc00010133385d7
def v367 : W := 0xfffe3fc0001013f4485b
def v368 : W := 0xfffe3fc0001012d368fa
def v369 : W := 0xffffc000000001ecdb00
def v370 : W := 0xffffffc0001013fbffff
def v371 : W := 0xffffffc0001013f7edff
def v372 : W := 0xffffffc0001013feffff
def v373 : W := 0xffffffc00010121b36f6
def v374 : W := 0x78000000000400ea4000000
def v375 : W := 0x3e3f0001f8fffc20480101a36b6
def v376 : W := 0xffffffc0001013fffff7
def v377 : W := 0xffffffc0001013ffdfdf
def v378 : W := 0xffffffc0001013ffb7ff
def v379 : W := 0xffffffc0001013fffbfb
def v380 : W := 0x1f0000000001046c000000
def v381 : W := 0xe3f8000f0fe3e18121002c368e8
def v382 : W := 0xffffffc0001013fffffe
def v383 : W := 0x670000000008038c000000
def v384 : W := 0xd3c7000e8f1f1e42050032385c5
def v385 : W := 0x7e700000000480fac000000
def v386 : W := 0x79f00000000410eec000000
def v387 : W := 0x87f00000000892148000000
def v388 : W := 0x3e3ffff1f8fffc2cdaffc1a36b6
def v389 : W := 0x3e3ffff1f8fffc2cdbd7a1b36f7
def v390 : W := 0x3e3ffff1f8fffc2cdbbda1b36fe
def v391 : W := 0xf9800000000c12c60000000
def v392 : W := 0xd3c7fffe8f1f1e4e97fef2385c5
def v393 : W := 0xd3c7fffe8f1ffe4e97d7b33a5f7
def v394 : W := 0xfe000000000c82b80000000
def v395 : W := 0xe3f8ffff0fe3e18db3feec368e8
def v396 : W := 0xf9f00000000c12c6c000000
def v397 : W := 0xfe700000000c82b8c000000
def v398 : W := 0xe3f8ffff0fe3fd8db3bdad36cfe
def v399 : W := 0xff800003fc0c93fe20324ed
def v400 : W := 0xfff000000000807ac000000
def v401 : W := 0xfff000000000106ec000000
def v402 : W := 0xfff00000000c92d68000000
def v403 : W := 0xfff00000000c92bc8000000
def v404 : W := 0xfff00000000c12ee4000000
def v405 : W := 0xfff000000008927ec000000
def v406 : W := 0xfff00000000c82fa4000000
def v407 : W := 0x23f000008fc002cda9480a36a4
def v408 : W := 0x1c07000ffffc02724c001ecdb00
def v409 : W := 0x2c38000ffffc01b168001ecdb00
def v410 : W := 0x3c00fff1f003fc00006b4100012
def v411 : W := 0x3e3f000ffffc002048001ecdb00
def v412 : W := 0xc1c0000ffffc03d324001ecdb00
def v413 : W := 0xd3c7780e8f1f1e4605c232385c5
def v414 : W := 0xd3c7000ffffc024204001ecdb00
def v415 : W := 0xd3c7f80e8f1f1e4e078032385c5
def v416 : W := 0xe3f8780f0fe3e18521a82c368e8
def v417 : W := 0xe3f8000ffffc018120001ecdb00
def v418 : W := 0xfff00000000400ea4000000
def v419 : W := 0xffff780ffffc03f76cea5ecdb00
def v420 : W := 0xfc00000ffffc03d000001ecdb00
def v421 : W := 0xffff000ffffc03fffe949ecdb00
def v422 : W := 0xffff067ffffc03f3ec38decdb00
def v423 : W := 0xffff01fffffc03f37c46decdb00
def v424 : W := 0xfffff98ffffc03ff7ec61ecdb00
def v425 : W := 0xffff87fffffc03fbfe149ecdb00
def v426 : W := 0xfffffe0ffffc03ffeeb81ecdb00
def v427 : W := 0xe3f8ffff0fe3e18db3bcac368e8
def v428 : W := 0xe3f8fe7f0fe3e18da3b8ec368e8
def v429 : W := 0xfff000031c0c92fec020484
def v430 : W := 0xfff00000000c92fec0320a0
def v431 : W := 0xd3c7fffe8f1f1e4e97d6b2385c5
def v432 : W := 0xfff00000000c92fec030484
def v433 : W := 0xfff00000000c92fec0224a4
def v434 : W := 0xfff00000025e96fec000000
def v435 : W := 0xfff00000019db2fec000000
def v436 : W := 0xfff00000e00c92fec002028
def v437 : W := 0xfff000001c0c92fec000405
def v438 : W := 0xfff00003e00c92fec0220a0
def v439 : W := 0xfff000031c0c93fee0304c5
def v440 : W := 0xfff00003e00c93fee0320e8
def v441 : W := 0xd3ff000e8ffc02636c00128db00
def v442 : W := 0xc3ff000e0ffc03f36c001ecdb00
def v443 : W := 0xe3ff000f0ffc01a36c000c8db00
def v444 : W := 0xd3c7f9fe8f1f1e4e17c6f2385c5
def v445 : W := 0xfff00003fc0c9395a1324f6
def v446 : W := 0xfff00003fc0c92ffc1224b6
def v447 : W := 0xfff00003fc0c93ffe10005b
def v448 : W := 0xfff00003fc0c93ff61324ff
def v449 : W := 0xfff00003fc0c93ffa1324ff
def v450 : W := 0xfff00003fc0c93ffe1324fe
def v451 : W := 0xfff00003fc0c93ffe1324f7
def v452 : W := 0x7fff00000002edefec000000
def v453 : W := 0xfffff003fc00016b7f4005b
def v454 : W := 0xffff0000000003f36c000000000
def v455 : W := 0x1c0fff00000000fb6fec000000
def v456 : W := 0x38fff00000002dfafec000000
def v457 : W := 0x3fff87f1f8fffc2ffe9581a36b6
def v458 : W := 0xfff00003fc0c93ffe1324ff
def v459 : W := 0xe3f8f80f0fe3e18d23802c368e8
def v460 : W := 0xffffffc0001013ff7eff
def v461 : W := 0x23f000ff8fffc28db15bfe36ff
def v462 : W := 0x3fff87f1fffffc2ede9581bb7b6
def v463 : W := 0x23f000008fc002cda9480b36a4
def v464 : W := 0xc0007800000003d0006a4000000
def v465 : W := 0x23ffff008fc002cdafec0a36a4
def v466 : W := 0x23ffff00000002cdafec000000
def v467 : W := 0x3c7000e8f1f1c0e178432385c5
def v468 : W := 0x2c0006700000019000284000000
def v469 : W := 0xd3fff98e8fff1e6edfd6b2bb7e5
def v470 : W := 0x3f8000fffe3fc0da3913f768fb
def v471 : W := 0x3c7fff00f1c000e96fec038584
def v472 : W := 0x3c7fff00000000e96fec000000
def v473 : W := 0x3f8000f0fe3e00da3902c368e8
def v474 : W := 0x1c0001f00000025000424000000
def v475 : W := 0xe3fffe0f0fffe1adfbbcacb7eec
def v476 : W := 0x3f8fff00fe0000db2fec0368a0
def v477 : W := 0x3f8fff00000000db2fec000000
def v478 : W := 0x3ff0000000000236c000000000
def v479 : W := 0x3ff000008fc002ede9480a36a4
def v480 : W := 0x3ff000008fc002dfa9480a36a4
def v481 : W := 0x3e3f87f000000028da148000000
def v482 : W := 0xfffffff1f8fffffffeffc1a36b6
def v483 : W := 0x3c7000fff1ffc0e17853f785df
def v484 : W := 0x3ff00000ffc002cda9480b36a4
def v485 : W := 0xfc00fff0000003d2046a4000000
def v486 : W := 0xfffffff00ffc03fffefec0b7ea4
def v487 : W := 0xfc00fff0000003d1206a4000000
def v488 : W := 0x3ff00000ffc002ffe9480bb7a4
def v489 : W := 0x3ff00000ffc002ffe9480affa4
def v490 : W := 0xfffffff00ffc03fffefec0bb7a4
def v491 : W := 0x3ff00000ffc002ffe9480b7ea4
def v492 : W := 0x3ff00000ffc002ffe9480bffa4
def v493 : W := 0xfffffffff003ffffffffff4005b
def v494 : W := 0x3ff000ffffffc236d013fcdb5b
def v495 : W := 0x3ff000ffffffc2edf95b3bb7f7
def v496 : W := 0x3ff000ffffffc2dfb95adb7efe
def v497 : W := 0x3fffff00ffc002ffefec08db00
def v498 : W := 0x1000818ff003fc0001013f4005b
def v499 : W := 0xc0000707000002048018181212
def v500 : W := 0xc00fff07003fc10016b614005b
def v501 : W := 0xc00fff00000003cdafec000000
def v502 : W := 0x1000018ff003fe4001433f4005b
def v503 : W := 0x1007018e8f1f1e42154632385c5
def v504 : W := 0xdfc7f9feff1f1e6e5fc7b3b97d7
def v505 : W := 0x2238860108e3e189a2380c268a8
def v506 : W := 0x1007fff00000024e96fec000000
def v507 : W := 0x1007018ff01ffe4215473f4855f
def v508 : W := 0x1007fff0801c1e4e96fed208505
def v509 : W := 0x12078181f8fffc08120501a36b6
def v510 : W := 0x12078180881f1e4a16461228585
def v511 : W := 0x1207fff0881f1c0c92fec020484
def v512 : W := 0x1207818ff81ffc0813053f604df
def v513 : W := 0x1207818e8f1f1c08130432385c5
def v514 : W := 0x1207fff00000000c92fec000000
def v515 : W := 0x1c00000ff003fe5001013f4005b
def v516 : W := 0xe3f8000f0fe0018da2900c368a0
def v517 : W := 0xfc07fffff01ffff24d6b7fc935b
def v518 : W := 0xffff01fffffc1ff36c435fcdb13
def v519 : W := 0x1c00fff0f003fc00016b610005b
def v520 : W := 0x1c00fff000000250006a4000000
def v521 : W := 0x1c00fff00000025c92fec000000
def v522 : W := 0x1c00fffff003fe50016b7f4005b
def v523 : W := 0x2238860f0fe3e00883102c368e8
def v524 : W := 0x1c07000ff01ffe724d013fc935b
def v525 : W := 0x2038060f0fe3e181a1382c368e8
def v526 : W := 0x3e3f87f1f8fffe6ade5793ab7b7
def v527 : W := 0x1c0701f0f01c1e725c47d3c9313
def v528 : W := 0x1c0701f0f01c1e725c4753c9717
def v529 : W := 0x1c0701f0f01c1e725c47d389717
def v530 : W := 0x1c0701f0f01c1e725c4793c9717
def v531 : W := 0x1c0701f0f01c1e725c47d3c9717
def v532 : W := 0xe3f8fe000000018da2b80000000
def v533 : W := 0x1c0701fe8f1f1e725d46f2385c5
def v534 : W := 0x1c0779f0000002765ceec000000
def v535 : W := 0xffffffff0fe3e3fffffeec368e8
def v536 : W := 0x1c07f9f00000027e5ec6c000000
def v537 : W := 0x1c07fff0000002725c6ec000000
def v538 : W := 0x1c07fff00000002cdafec000000
def v539 : W := 0x1e0781f0f81f1c285a0581a1696
def v540 : W := 0x1c07fff0f01c027edefed2c9300
def v541 : W := 0x1ffffff00000027ffefec000000
def v542 : W := 0x1fff000ffffc02736c001ecdb00
def v543 : W := 0x1fff0000fffc02736c0012cdb00
def v544 : W := 0x2000860ff003fc0001013f4005b
def v545 : W := 0x2000060ff003fd8001293f4005b
def v546 : W := 0x2038fff100e0e18db2fecc06828
def v547 : W := 0xeff8fe7f7fe3e1adebb9adb7afa
def v548 : W := 0x2038fff00000018db2fec000000
def v549 : W := 0x2038060ff0e3fd81a1393f4687b
def v550 : W := 0x2238860ff8e3fc0883113f620fb
def v551 : W := 0x22388601f8fffc08821101a36b6
def v552 : W := 0x2238fff108e3e00c92fec0220a0
def v553 : W := 0x2238fff00000000c92fec000000
def v554 : W := 0xfc38fffff0e3fff1696b7fc5a5b
def v555 : W := 0xd3c7000e8f1c024e16841238584
def v556 : W := 0x2c00fff000000190006a4000000
def v557 : W := 0x2c00fff17003fc00016b610005b
def v558 : W := 0x2c00fff00000019c92fec000000
def v559 : W := 0x2c00fffff003fd90016b7f4005b
def v560 : W := 0xffff067ffffce3f36c295fcdb1a
def v561 : W := 0x2c38000ff0e3fdb169013fc5a5b
def v562 : W := 0x3e3f87f1f8fffda9fa3d8da7ebe
def v563 : W := 0x2c38067170e0e1b1e8398dc7a3a
def v564 : W := 0x2c38067170e0e1b1e8394dc7a3a
def v565 : W := 0x2c38067170e0e1b1e839cdc5a1a
def v566 : W := 0x2c38067170e0e1b1e839cd87a3a
def v567 : W := 0x2c00000ff003fd9001013f4005b
def v568 : W := 0xfffffffe8f1f1ffffffef2385c5
def v569 : W := 0xd3c7f9800000024e16c60000000
def v570 : W := 0x2c38067170e0e1b1e839cdc7a3a
def v571 : W := 0x2c387e70000001b5e8fac000000
def v572 : W := 0x2c38067f0fe3e1b1e938ec368e8
def v573 : W := 0x2c38fff170e001bdfafeccc5a00
def v574 : W := 0x2c38fff00000002cdafec000000
def v575 : W := 0x2c38fe70000001bdeab8c000000
def v576 : W := 0x2c38fff0000001b1e87ac000000
def v577 : W := 0x2e38867178e3e028ca1181a32b2
def v578 : W := 0x3c00000ff003fc0001013f4005b
def v579 : W := 0x2fff000ffffc01b36c001ecdb00
def v580 : W := 0x2ffffff0000001bffefec000000
def v581 : W := 0x323f878188fffe4a9656122a5a5
def v582 : W := 0x323f878188fffd89b23c0c26cac
def v583 : W := 0x3c0087f00000000000000000000
def v584 : W := 0x2fff00017ffc01b36c000ccdb00
def v585 : W := 0xfe3ffffff8fffe68db57b3a36f7
def v586 : W := 0x3e3ffff1f8fffc28db7fe1a36ff
def v587 : W := 0xfe3ffffff8fffda8db3dada36fe
def v588 : W := 0x3c00fff000000000006a4000000
def v589 : W := 0xfe3ffffff8fffff0496b7fc125b
def v590 : W := 0x3c00fff1f003fc000129210005a
def v591 : W := 0x3c00fff00000000c92fec000000
def v592 : W := 0x3c00fff1f003fc0001432100053
def v593 : W := 0x3c00fffff003fc00016b7f4005b
def v594 : W := 0x3c00fff1f003fd90016b6d4005b
def v595 : W := 0x3c00fff1f003ffd0016b7f4005b
def v596 : W := 0x3c00fff1f003fe50016b734005b
def v597 : W := 0x3c3ffff0000003fffefec000000
def v598 : W := 0x3c3f87f1f0fffc20d8158183636
def v599 : W := 0x3c3f07f1f8fffc20d81581a36b6
def v600 : W := 0x3c3f87f1f0fffc28da1581a36b6
def v601 : W := 0xffff87fffffffda9fa158da7eb6
def v602 : W := 0xffff87fffffffe6ade1593ab7b6
def v603 : W := 0x3e3f000ff8fffc2049013fc125b
def v604 : W := 0x3fff87f1fffffc2dfa9581b7eb6
def v605 : W := 0x3e3f87f108e3e028da1480220a0
def v606 : W := 0xfffffff1f8fffdadfabd81a36b6
def v607 : W := 0xfffffff1f8fffe6eded781a36b6
def v608 : W := 0x3e3f87f0881f1c28da148020484
def v609 : W := 0xfffffffffffffffffeffdfeffb6
def v610 : W := 0x3e3f87f1f003fc28da158100012
def v611 : W := 0x3e3f87f1f8fffc08921501224b6
def v612 : W := 0x3e3f87f1f8fffc28ca1101a32b2
def v613 : W := 0x3e3f87f1f8fffc20c8118183232
def v614 : W := 0x3e3f87f1f8fffc2058058181616
def v615 : W := 0x3e3f87f1f8fffc285a0501a1696
def v616 : W := 0xc000000ff003ffd001013f4005b
def v617 : W := 0x3e3ffff0000001bdfafec000000
def v618 : W := 0x3e3ffff00000002cdad68000000
def v619 : W := 0x3e3ffff000000028da7ec000000
def v620 : W := 0x3e3f87ff0fe3e028db14ac368e8
def v621 : W := 0x3e3ffff00000002cdabc8000000
def v622 : W := 0x3fff000ffffc00236c001ecdb00
def v623 : W := 0x3e3ffff1f8fc002cdafec081200
def v624 : W := 0x3e3ffff00000027edefec000000
def v625 : W := 0x3fff0001fffc00236c00008db00
def v626 : W := 0x3ffffff00000002ffefec000000
def v627 : W := 0xc1c0000ff703ffd325013f4c95b
def v628 : W := 0xc000fff0000003d0006a4000000
def v629 : W := 0xc000780ff003ffd0016b7f4005b
def v630 : W := 0xc000fff0000003dc92fec000000
def v631 : W := 0xc1c0780e0700000401802010040
def v632 : W := 0x3e3f87fe8f1f1c28db14b2385c5
def v633 : W := 0xc1c0fff0000003d724ea4000000
def v634 : W := 0xc1c079f0000003d734eec000000
def v635 : W := 0xc1c07e70000003d7a4fac000000
def v636 : W := 0xc1c0fff00000024e96fec000000
def v637 : W := 0xc1c0fff00000018db2fec000000
def v638 : W := 0xc1c0fffe070003dfb6fede4c900
def v639 : W := 0xc3c0fff00000000c92fec000000
def v640 : W := 0xc3c7f98e0f1f1e4e17c632385c5
def v641 : W := 0xc3c7f98e0f1f1c0e17c620385c5
def v642 : W := 0xd000000ff003fe4001013f4005b
def v643 : W := 0xc3ff000ffffc03f36c001ecdb00
def v644 : W := 0xc3f8fe0e0fe3e18da3b82c368e8
def v645 : W := 0xcdc07870000003f76ceac000000
def v646 : W := 0xc3fffff0000003fffefec000000
def v647 : W := 0xd000f9800000024000420000000
def v648 : W := 0xffc7fffe8f1f1fde17ee72385c5
def v649 : W := 0xffc7ffffff1ffe4e17c733385d7
def v650 : W := 0xd000fff000000240006a4000000
def v651 : W := 0xd000f98ff003fe4001433f4005b
def v652 : W := 0xd000fff00000024c92fec000000
def v653 : W := 0xd1c7798e8f1f1e4615c632385c5
def v654 : W := 0xd1c7f98e871f1e4e17c632385c5
def v655 : W := 0xd1c7f98e871f1e4615c63218545
def v656 : W := 0xc3f8fe0e0fe3e00da3b820368e8
def v657 : W := 0xdfc7f9fe8f1f1e7e5fc6f2385c5
def v658 : W := 0xd3c7000fff1ffe4205013f4815b
def v659 : W := 0xfffff98fffff1e6e5fc632b97c5
def v660 : W := 0xfffff98fffff1ff36d423ecdb41
def v661 : W := 0xd3c7798e8f1c1e4615c63218545
def v662 : W := 0xd3c7798e8f1c1e4e17c632385c5
def v663 : W := 0xd3c7f981f8fffe4e16c701a36b6
def v664 : W := 0xfffffffe8f1f1e6edfd6b2385c5
def v665 : W := 0xd3c7f980881f1e4e16c60020484
def v666 : W := 0xd3c7f980801c1e4e16c61208505
def v667 : W := 0xd3c7f98e8f1c024e16c61208100
def v668 : W := 0xffffffffffff1ffffffefefdfc5
def v669 : W := 0xd3c7f98e871c1e4e17c63218545
def v670 : W := 0xd3c7f98e8f1c1e4e16c61208505
def v671 : W := 0xd3c7f98e8f1f1c0c13c620304c5
def v672 : W := 0xd3c7f98e8f1f1c0c138432385c5
def v673 : W := 0xd3c7f98e8f1f1c0e178420385c4
def v674 : W := 0xd3c7f98e8f1f1e4215463208545
def v675 : W := 0xd3c7f98e8f1f1e4e07c232381c1
def v676 : W := 0xd3c7f98e8f1f1e4a174632285c5
def v677 : W := 0xd3c7f98e8f1f1e4605c23218141
def v678 : W := 0xd3c7f98e8f1f1e4c13c632304c5
def v679 : W := 0xd3c7f98e8f1f1e4e16c61228584
def v680 : W := 0xdc0079f0000003d0006a4000000
def v681 : W := 0xd3c7f9f00000024e16c6c000000
def v682 : W := 0xd3c7f98e8f1f1e4e17c63208141
def v683 : W := 0xd3c7f98e8f1f1e4e17c620304c4
def v684 : W := 0xd3c7fff00000024e96d68000000
def v685 : W := 0xd3c7fff00000024e16ee4000000
def v686 : W := 0xd3ff000ffffc02636c001ecdb00
def v687 : W := 0xd3c7fffe8f1c024e96fed208100
def v688 : W := 0xd3c7fff0000003dfb6fec000000
def v689 : W := 0xd3fffff00000026ffefec000000
def v690 : W := 0xddc779f0000002765cc6c000000
def v691 : W := 0xdc0779f0000003f25c6ec000000
def v692 : W := 0xdc00fffef003fe50016b734005b
def v693 : W := 0xdc00f9f00000025000424000000
def v694 : W := 0xdc00fffef003ffd0016b7f4005b
def v695 : W := 0xddc079f0000003d724ea4000000
def v696 : W := 0xdc07f9f0000002725c46c000000
def v697 : W := 0xddc7fff0000003fffefec000000
def v698 : W := 0xddc779fef71c03f77ceedecdb00
def v699 : W := 0xdfc7f9f00000026e5ec68000000
def v700 : W := 0xdfc7f9f00000025e16c64000000
def v701 : W := 0xdfff79f0000003fffefec000000
def v702 : W := 0xdfc7fff00000027edefec000000
def v703 : W := 0xdfc7f9feff1c027e5ec6d2c9300
def v704 : W := 0xdfc7f9f0000003ff7eeec000000
def v705 : W := 0xdfc7f9feff1f1c2c5b85a1b16d6
def v706 : W := 0xdfff000efffc03f36c001ecdb00
def v707 : W := 0xdfff000efffc02736c0012cdb00
def v708 : W := 0xe000fe000000018000280000000
def v709 : W := 0xfff8ffff0fe3e3dda3fa6c368e8
def v710 : W := 0xe000000ff003fd8001013f4005b
def v711 : W := 0xdffff9f00000027ffed6c000000
def v712 : W := 0xe000fff00000018c92fec000000
def v713 : W := 0xfff8ffffffe3fd8da3b92d368fa
def v714 : W := 0xe000fff000000180006a4000000
def v715 : W := 0xe000fe0ff003fd8001293f4005b
def v716 : W := 0xe1f87e0f0fe3e185a1b82c368e8
def v717 : W := 0xd3c7f98e8f1f1e4e178432385c4
def v718 : W := 0xfffffe0fffffe1adebb82cb7ae8
def v719 : W := 0xe1f8fe0f07e3e18da3b82c368e8
def v720 : W := 0xfffffe0fffffe3f36d283ecdb48
def v721 : W := 0xe3f87e0f0fe0e185a1b82c16868
def v722 : W := 0xe3f8000fffe3fd8121013f4485b
def v723 : W := 0xe3f87e0f0fe0e18da3b82c368e8
def v724 : W := 0xe3f8fe0100e0e18da2b80c06828
def v725 : W := 0xffffffff0fe3e1adfbbcac368e8
def v726 : W := 0xeff8fe7f0fe3e1bdebb8ec368e8
def v727 : W := 0xe3f8fe01f8fffd8da2b901a36b6
def v728 : W := 0xe3f8fe0108e3e18da2b800220a0
def v729 : W := 0xe3f8fe0f07e0e18da3b82c16868
def v730 : W := 0xe3f8fe0f0fe0018da2b80c04800
def v731 : W := 0xffffffffffffe3fffffefeffbe8
def v732 : W := 0xe3f8fe0f0fe0e18da2b80c06828
def v733 : W := 0xe3f8fe0f0fe3e00c83b820320e8
def v734 : W := 0xe3f8fe0f0fe3e00c83902c368e8
def v735 : W := 0xe3f8fe0f0fe3e00da39020368e0
def v736 : W := 0xe3f8fe0f0fe3e18521a82c14848
def v737 : W := 0xe3f8fe0f0fe3e181a1382c06868
def v738 : W := 0xe3f8fe0f0fe3e18da2b80c268a0
def v739 : W := 0xe3f8fe0f0fe3e18c83b82c320e8
def v740 : W := 0xe3f8fe0f0fe3e189a3382c268e8
def v741 : W := 0xe3f8fe0f0fe3e18d23a82c348c8
def v742 : W := 0xe3f8fe0f0fe3e18da3902c368e0
def v743 : W := 0xec00fe700000019000284000000
def v744 : W := 0xe3f8fff0000003dfb6fec000000
def v745 : W := 0xe3f8fff00000018da2fa4000000
def v746 : W := 0xe3f8fe0f0fe3e18da3b82c04848
def v747 : W := 0xe3f8fe700000018da2b8c000000
def v748 : W := 0xe3f8fff00000018db2bc8000000
def v749 : W := 0xe3ff000ffffc01a36c001ecdb00
def v750 : W := 0xe3f8ffff0fe0018db2fecc04800
def v751 : W := 0xec007e70000003d0006a4000000
def v752 : W := 0xe3fffff0000001affefec000000
def v753 : W := 0xec38fe70000001b1e838c000000
def v754 : W := 0xec00ffff7003ffd0016b7f4005b
def v755 : W := 0xec00ffff7003fd90016b6d4005b
def v756 : W := 0xec387e70000003f1e87ac000000
def v757 : W := 0xedf87e70000001b5e8b8c000000
def v758 : W := 0xedc07e70000003d724ea4000000
def v759 : W := 0xeff8fe70000001adeab88000000
def v760 : W := 0xedf8fff0000003fffefec000000
def v761 : W := 0xedf87e7f77e003f7ecfadecdb00
def v762 : W := 0xeff8fe700000019da2b84000000
def v763 : W := 0xeff8fe70000003ffeefac000000
def v764 : W := 0xf3ff000ffffc03c324001ecdb00
def v765 : W := 0xefff7e70000003fffefec000000
def v766 : W := 0xefff000f7ffc01b36c000ccdb00
def v767 : W := 0xeff8fff0000001bdfafec000000
def v768 : W := 0xefff000f7ffc03f36c001ecdb00
def v769 : W := 0xf3ff000f8ffc03c324001e0c900
def v770 : W := 0xeffffe70000001bffebcc000000
def v771 : W := 0xf3fffff0000003cfb6fec000000
def v772 : W := 0xfc000000000003d000000000000
def v773 : W := 0xfc00fff00000024000420000000
def v774 : W := 0xfc00fff00000018000280000000
def v775 : W := 0xeff8fe7f7fe001bdeab8ccc5a00
def v776 : W := 0xe3f8fe0f0fe3e18da3b820320e0
def v777 : W := 0xfffff98ffffc03f36c421ecdb00
def v778 : W := 0xffff01fffffc03f36c425ecdb00
def v779 : W := 0xffff780ffffc03f36c6a5ecdb00
def v780 : W := 0xffff067ffffc03f36c285ecdb00
def v781 : W := 0xffff87fffffc03f36c001ecdb00
def v782 : W := 0xfc07fffff003fff25d6fff4005b
def v783 : W := 0xfffffe0ffffc03f36c281ecdb00
def v784 : W := 0xfc38fffff003fff1e97bff4005b
def v785 : W := 0xfe3ffffff003fff8db7fff4005b
def v786 : W := 0xfffffffff003fff36d6b7f4005b
def v787 : W := 0xfffffff1f003fffffeffc100012
def v788 : W := 0xfc00fff080031fd0006a4000000
def v789 : W := 0xfc00fff0000003d8927ec000000
def v790 : W := 0xfc00fff0000003d0106ec000000
def v791 : W := 0xfc00fff0000003d0006a5240001
def v792 : W := 0xfc00fff0000003d0807ac000000
def v793 : W := 0xfc00fff0000003d400ea4000000
def v794 : W := 0xfc00fff0000003dc82fa4000000
def v795 : W := 0xfc00fff0000003dc12ee4000000
def v796 : W := 0xfc00fff080001fd0006a5200001
def v797 : W := 0xfc00fff0000003f0486ac000000
def v798 : W := 0xfc00fff1f00003d0006a4000000
def v799 : W := 0xfc00fff10003e3d0006a4000000
def v800 : W := 0xfc00fff0f003ffd0016b734005b
def v801 : W := 0xfc00fff0f00003d0006a5240000
def v802 : W := 0xfc00fff10000e3d0006a4c00008
def v803 : W := 0xfc00fff17003ffd0016b6d4005b
def v804 : W := 0xfc00fff1700003d0006a4c40000
def v805 : W := 0xfc00fff1f003fe4000430100012
def v806 : W := 0xfc00fff1f003fd8000290100012
def v807 : W := 0xfc00fff0000003d0006a4c40008
def v808 : W := 0xfc00fffe800003d0006a5200000
def v809 : W := 0xfc00fff1f003ffd0016b610005b
def v810 : W := 0xfc00fff1f003ffd0006b5340013
def v811 : W := 0xfc00fffe000003d0006a5e40000
def v812 : W := 0xfc00ffff000003d0006a4c00000
def v813 : W := 0xffffffffffffffffffffffcdb5b
def v814 : W := 0xfc00fffff003fc0001012100052
def v815 : W := 0xfc00fffff003fd80016b6d0005b
def v816 : W := 0xfc00fffff003fd8001293f4005b
def v817 : W := 0xfc00fffff003fd9001296d4005a
def v818 : W := 0xfc07fff0000003d2146e4000000
def v819 : W := 0xfc00fffff003ffd001293f4005a
def v820 : W := 0xfc00fffff003ffc0016b3f0005b
def v821 : W := 0xfc00fffff003fe40016b730005b
def v822 : W := 0xfc00fffff003fe4001433f4005b
def v823 : W := 0xfc00fffff003fe5001437340053
def v824 : W := 0xfc00fffff003ffd0016b6d0005a
def v825 : W := 0xfc00fffff003ffd001433f40053
def v826 : W := 0xfc00fffff003ffd0016b7300053
def v827 : W := 0xfc00fffffffc03d0006a5ecdb00
def v828 : W := 0xfc07fffff01c03f25c6edec9300
def v829 : W := 0xfc07fff0000003fedefec000000
def v830 : W := 0xfc07fff0000003f24c6a4000000
def v831 : W := 0xfc07fff0000003f0586ec000000
def v832 : W := 0xfc07fff0f01c03f24c6a52c9300
def v833 : W := 0xfc07fff0801c1fd2146e5208505
def v834 : W := 0xfc38fff0000003f0c87ac000000
def v835 : W := 0xfc38fff0000003d1a07a4000000
def v836 : W := 0xfc38fff0000003f1686a4000000
def v837 : W := 0xfc38fff100e0e3d1a07a4c06828
def v838 : W := 0xfc38fff0000003fdfafec000000
def v839 : W := 0xfc00fff1f003ffd0006b4d4001a
def v840 : W := 0xe1f8fe0f07e3e185a1b82c16868
def v841 : W := 0xfe38fff0000003d8827a4000000
def v842 : W := 0xfdc0fff0000003d520ea4000000
def v843 : W := 0xfc3ffff0000003f3fc7ec000000
def v844 : W := 0xfc38fffff0e003f1e87adec5a00
def v845 : W := 0xfdc0fff0000003d3246a4000000
def v846 : W := 0xfdc0fff0000003d604ea4000000
def v847 : W := 0xfdc0fff0000003dfb6fec000000
def v848 : W := 0xfdff7ff0000003f7fcfec000000
def v849 : W := 0xfdc7fff0000003f77ceec000000
def v850 : W := 0xfdf8fff0000003f7ecfac000000
def v851 : W := 0xfe07fff0881f1fd8126e4020484
def v852 : W := 0xfe07fff0000003d8126e4000000
def v853 : W := 0xfe3ffff0000003f9fa7ec000000
def v854 : W := 0xfe3ffff000000268da568000000
def v855 : W := 0xfe3f000ff8fffff049013fe36ff
def v856 : W := 0xfe38fff108e3e3d8827a40220a0
def v857 : W := 0xfe3ffff0000001a8da3c8000000
def v858 : W := 0xfe3ffff0000003f0486a4000000
def v859 : W := 0xfe3ffff0000003fcdafec000000
def v860 : W := 0xfe3ffff0000003fade7ec000000
def v861 : W := 0xfff8000fffe3ffd121013f768fb
def v862 : W := 0xffc7fff0000003df36ee4000000
def v863 : W := 0xffc7fff0000003d2046a4000000
def v864 : W := 0xffc7000fff1fffd205013f785df
def v865 : W := 0xffc0fff0000003dc02ea4000000
def v866 : W := 0xffc7fff00000024e16c60000000
def v867 : W := 0xffc7fff0000003de96fec000000
def v868 : W := 0xffc7fff00f1c03de16ee4038584
def v869 : W := 0xffc7fff0000003fe5eeec000000
def v870 : W := 0xffc7fffe8f1c03d2046a5208100
def v871 : W := 0xfff8fff00fe003dda2fa40368a0
def v872 : W := 0xfff8fff0000003ddb2fec000000
def v873 : W := 0xfff8fff0000003d1206a4000000
def v874 : W := 0xfff8fff00000018da2b80000000
def v875 : W := 0xfff8fff0000003fdeafac000000
def v876 : W := 0xfff8fff0000003dfa6fa4000000
def v877 : W := 0xfff8ffff0fe003d1206a4c04800
def v878 : W := 0xffff000ffffc01a168001ecdb00
def v879 : W := 0xffff000ff00003f36c001e40000
def v880 : W := 0xffff000e070003f36c001e4c900
def v881 : W := 0xffff000170e003f36c000cc5a00
def v882 : W := 0xffff0000f01c03f36c0012c9300
def v883 : W := 0xffff0001f8fc03f36c000081200
def v884 : W := 0xffff000f0fe003f36c000c04800
def v885 : W := 0xffff000e8f1c03f36c001208100
def v886 : W := 0xffff000ffffc002048000081200
def v887 : W := 0xffff000ff003fff36d013f4005b
def v888 : W := 0xfffffffffffc03fffefecc85a00
def v889 : W := 0xffff000ffffc02624c001ecdb00
def v890 : W := 0xffff000ffffc01b168000cc5a00
def v891 : W := 0xffff000ffffc01a36c000c8db00
def v892 : W := 0xfffffffffffc03fffefed289300
def v893 : W := 0xffff000ffffc03e36c001e8db00
def v894 : W := 0xffff000ffffc02724c0012c9300
def v895 : W := 0xffff000ffffc02636c00128db00
def v896 : W := 0xffff000ffffc03d324001e4c900
def v897 : W := 0xffff000ffffc03f24c001ec9300
def v898 : W := 0xffff000ffffc03f168001ec5a00
def v899 : W := 0xfffff9f0000003ff7ec6c000000
def v900 : W := 0xffff000ffffffff36d013fffbfb
def v901 : W := 0xffff000ffffffda169012db7efe
def v902 : W := 0xffff000ffffc03f36c001289300
def v903 : W := 0xffff000ffffffe624d0133bb7f7
def v904 : W := 0xffff000ffffffff36d013ffdfdf
def v905 : W := 0xffff000ffffffff36d013feffff
def v906 : W := 0xffff79fffffc03f77ceedecdb00
def v907 : W := 0xffff000ffffffff36d013fffffe
def v908 : W := 0xffff000ffffffff36d013fffff7
def v909 : W := 0xffff79f0000003f77ceec000000
def v910 : W := 0xffff7e7ffffc03f7ecfadecdb00
def v911 : W := 0xffff7e70000003f7ecfac000000
def v912 : W := 0xfffffff0000001affebc8000000
def v913 : W := 0xfffffff00000002cda948000000
def v914 : W := 0xfffffe70000003ffeeb8c000000
def v915 : W := 0xfffff9fffffc03ff7ec6decdb00
def v916 : W := 0xfffffe7ffffc03ffeeb8decdb00
def v917 : W := 0xfffffff0000001adfafec000000
def v918 : W := 0xfffffff00000026ffed68000000
def v919 : W := 0xfffffff0000001bdfabcc000000
def v920 : W := 0xfffffff00000026edefec000000
def v921 : W := 0xfffffff0000003dfb6fe4000000
def v922 : W := 0xfffffff00000027eded6c000000
def v923 : W := 0xffff000ffffc03f36c000c85a00
def v924 : W := 0xfffffff0000003fffefec0320a0
def v925 : W := 0xfffffff0000003ff7eee4000000
def v926 : W := 0xfffffff0000003f76cea4000000
def v927 : W := 0xfffffff0000003f37c6ec000000
def v928 : W := 0xfffffff0000003f3ec7ac000000
def v929 : W := 0xfffffff0000003fdfafec000000
def v930 : W := 0xfffffff0000003fbfe7ec000000
def v931 : W := 0xfffffff0000003fedefec000000
def v932 : W := 0xfffffff0000003fffebc8000000
def v933 : W := 0xfffffff0000003ffeefa4000000
def v934 : W := 0xfffffff0000003fffed68000000
def v935 : W := 0xfffffff0000003fffefec030484
def v936 : W := 0xfffffff0000003fffefec0224a4
def v937 : W := 0xfffffff000001ffffefec000405
def v938 : W := 0xfffffff0000003fffefed208101
def v939 : W := 0xfffffff0000003fffefecc40008
def v940 : W := 0xfffffff0000003fffefecc04808
def v941 : W := 0xfffffff0000003fffefecc44800
def v942 : W := 0xfffffff0000003fffefed248100
def v943 : W := 0xfffffff0000003fffefed240001
def v944 : W := 0xfffffff0001c03fffefec008504
def v945 : W := 0xfffffff000031ffffefec020484
def v946 : W := 0xfffffff00000e3fffefec002028
def v947 : W := 0xfffffff00003e3fffefec0220a0
def v948 : W := 0xfffffff0001c03fffefec089300
def v949 : W := 0xfffffff0001c03fffefec081604
def v950 : W := 0xfffffff00fe003fffefec004800
def v951 : W := 0xfffffff0081c03fffefec020484
def v952 : W := 0xfffffff0070003fffefec014800
def v953 : W := 0xfffffff000e003fffefec085a00
def v954 : W := 0xfffffff000e003fffefec083220
def v955 : W := 0xfffffff0070003fffefec00c900
def v956 : W := 0xfffffff0080303fffefec020080
def v957 : W := 0xfffffff0070003fffefec018100
def v958 : W := 0xfffffff00f0003fffefec030080
def v959 : W := 0xfffffff008fc03fffefec081200
def v960 : W := 0xfffffff008e003fffefec0220a0
def v961 : W := 0xfffffff00f1c03fffefec008100
def v962 : W := 0xfffffff00ffc03fffefec0affa4
def v963 : W := 0xfffffff00ffc03f36c6a408db00
def v964 : W := 0xfffffff00ffc01adfabc80b7ea4
def v965 : W := 0xfffffff00ffc026eded680bb7a4
def v966 : W := 0xfffffff00ffc03fffefec03eda4
def v967 : W := 0xfffffff00ffc03fffefec0bfba0
def v968 : W := 0xfffffff00ffc03fffefec0bdf84
def v969 : W := 0xfffffff080001ffffefed200001
def v970 : W := 0xfffffff0700003fffefec0c1200
def v971 : W := 0xfffffff000e003fffefec006820
def v972 : W := 0xfffffff0fffc03fffefed2cdb00
def v973 : W := 0xfffffff088ff1ffffefec0a36a4
def v974 : W := 0xfffffff0881c03fffefec000000
def v975 : W := 0xfffffff0801c1ffffefec000404
def v976 : W := 0xfffffff0801c03fffefed208100
def v977 : W := 0xfffffff0881f1ffffefed228585
def v978 : W := 0xfffffff0f01c03fffefec081200
def v979 : W := 0xfffffff08f1f1ffffefec038584
def v980 : W := 0xfffffff08f1c1ffffefed238585
def v981 : W := 0xfffffff0f00003fffefed240000
def v982 : W := 0xfffffff0f01c1ffffefed2c9705
def v983 : W := 0xfffffff100e0e3fffefec002020
def v984 : W := 0xfffffff10003e3fffefec000000
def v985 : W := 0xfffffff10000e3fffefecc00008
def v986 : W := 0xfffffff100e003fffefecc04800
def v987 : W := 0xfffffff108e003fffefec000000
def v988 : W := 0xfffffff10fe3e3fffefec0368a0
def v989 : W := 0xfffffff108ffe3fffefec0a36a4
def v990 : W := 0xfffffff108e3e3fffefecc268a8
def v991 : W := 0xfffffff10fe0e3fffefecc368a8
def v992 : W := 0xfffffff170e003fffefec081200
def v993 : W := 0xfffffff1700003fffefecc40000
def v994 : W := 0xfffffffe070003fffefecc04800
def v995 : W := 0xfffffff1f8fc03fffefec0a36a4
def v996 : W := 0xfffffff1f00003fffefec000000
def v997 : W := 0xfffffff17ffc03fffefecccdb00
def v998 : W := 0xfffffff170e0e3fffefeccc7a28
def v999 : W := 0xfffffff188fffffffefec0224a4
def v1000 : W := 0xfffffff1f0fc03fffefedecdb00
def v1001 : W := 0xfffffff1f8ffe3fffefec0a32a0
def v1002 : W := 0xfffffff1f8fc03fffefed2c9300
def v1003 : W := 0xfffffff1f8fc03fffefeccc5a00
def v1004 : W := 0xfffffff1f8ff1ffffefec0a1684
def v1005 : W := 0xfffffffe000003fffefede40000
def v1006 : W := 0xfffffff1fffc03fffefec08db00
def v1007 : W := 0xfffffffe8f1c03fffefed238584
def v1008 : W := 0xfffffffe0ffc03fffefedecdb00
def v1009 : W := 0xfffffffe070003fffefed208100
def v1010 : W := 0xfffffffe0f0003fffefec000000
def v1011 : W := 0xfffffffe800003fffefed200000
def v1012 : W := 0xfffffffe8ffc03fffefed28db00
def v1013 : W := 0xfffffffe8f1c1ffffefed208505
def v1014 : W := 0xfffffffe8f1c03fffefede4c900
def v1015 : W := 0xfffffffe8f1f1ffffefed228584
def v1016 : W := 0xfffffffeff1c03fffefed2c9300
def v1017 : W := 0xfffffffef71c03fffefedecdb00
def v1018 : W := 0xfffffff080031ffffefec000000
def v1019 : W := 0xfffffff0000003effefe8000000
def v1020 : W := 0xffffffffff1c03fffefede48100
def v1021 : W := 0xffffffff7fe003fffefeccc5a00
def v1022 : W := 0xffffffff0fe0e3fffefecc06828
def v1023 : W := 0xffffffff0fe003fffefecc368a0
def v1024 : W := 0xffffffff0fe003fffefede4c900
def v1025 : W := 0xffffffff0ffc03fffefecc8db00
def v1026 : W := 0xffffffff0fe3e3fffefecc268a0
def v1027 : W := 0xffffffff77e003fffefedecdb00
def v1028 : W := 0xfffffffff0e003fffefedec5a00
def v1029 : W := 0xffffffff8ffc03fffefede0c900
def v1030 : W := 0xfffffffff01c03fffefedec9300
def v1031 : W := 0xfffffffff8fc03fffefedec1200
def v1032 : W := 0xfffffffff70003fffefede4c900
def v1033 : W := 0xfffffffffffc03f76cea5ecdb00
def v1034 : W := 0xfffffffffffc01adfabc8c85a00
def v1035 : W := 0xffffffffffe003fffefede44800
def v1036 : W := 0xfffffffffffc026eded69289300
def v1037 : W := 0xfffffffffffc03f3ec7adecdb00
def v1038 : W := 0xfffffffffffc03f37c6edecdb00
def v1039 : W := 0xfffffffffffc03fffebc9ecdb00
def v1040 : W := 0xfffffffffffc03ff7eee5ecdb00
def v1041 : W := 0xfffffffffffc03fbfe7edecdb00
def v1042 : W := 0xfffffffffffc03ffeefa5ecdb00
def v1043 : W := 0xfffffffffffc03fffed69ecdb00
def v1044 : W := 0xffff000ffffc03f36c425ecdb01
def v1045 : W := 0xffffffffffff1ffffefedeedf84
def v1046 : W := 0xfffffffffffc03fffefedeffba0
def v1047 : W := 0xfffffffffffc03fffefedeeffa4
def v1048 : W := 0xfffffffffffc03fffefedefdf84
def v1049 : W := 0xfffffffffffce3fffefedecfb28
def v1050 : W := 0xfffffffffffc1ffffefedecdf05
def v1051 : W := 0xffff000ffffc03f36c285ecdb08
def v1052 : W := 0xffff000ffffc03f36c281ecdb08
def v1053 : W := 0xffffffffffffe3fffefedeefba0
def v1054 : W := 0xffff000ffffc03f36c285ecdb00
def v1055 : W := 0xffff000ffffc03f36c425ecdb00
def v1056 : W := 0xffff000ffffc03f36c421ecdb01
def v1057 : W := 0xffff000fffffe3f36d003effbe8
def v1058 : W := 0xffff000fffff1ff36d003efdfc5
def v1059 : W := 0xffff000ffffffff36c011feffb6
def v1060 : W := 0xffff018ffffc1ff36c421ecdb01
def v1061 : W := 0xffff007ffffc03f36c00decdb00
def v1062 : W := 0xffff060ffffce3f36c281ecdb08
def v1063 : W := 0xffff780ffffc03f36d6a7ecdb49
def v1064 : W := 0xffff860fffffe3f36c001ecdb00
def v1065 : W := 0xfc00fffff703ffd0016b7f5485b
def v1066 : W := 0xfc00fffff003ffd2056b7f4005b
def v1067 : W := 0xfc00fffff003ffd1216b7f4005b
def v1068 : W := 0xfc00fffff003ffd1216b7f4485b
def v1069 : W := 0xfc00fffff703ffd0016b7f4c95b
def v1070 : W := 0xfc00fffff003ffd2056b7f4815b
def v1071 : W := 0xfc07fffff01fffd2056b7f4815b
def v1072 : W := 0xfc00ffffff1fffd0016b7f4815b
def v1073 : W := 0xfc00fffff703ffd0016b7f5815b
def v1074 : W := 0xfc00ffffffe3ffd0016b7f4485b
def v1075 : W := 0xfdc0000ff70003d324001e4c900
def v1076 : W := 0xfc38fffff0e3ffd1216b7f4485b
def v1077 : W := 0xfe07fffff81fffd0016b7f4005b
def v1078 : W := 0xfdc0fffff703ffd1216b7f4485b
def v1079 : W := 0xfdc0fffff003ffd3256b7f4005b
def v1080 : W := 0xfdc0fffff703ffd2056b7f4815b
def v1081 : W := 0xffc0ffffff03ffd0016b7f4005b
def v1082 : W := 0xfe38fffff8e3ffd0016b7f4005b
def v1083 : W := 0xffc7000fff1c03d204001e48100
def v1084 : W := 0xffc7fffff003ffd2056b7f4005b
def v1085 : W := 0xffff818fffff1ff36c001ecdb00
def v1086 : W := 0xe3f8fe0f0fe3e18db3bcac36cec
def v1087 : W := 0xfff8000fffe003d120001e44800
def v1088 : W := 0xffc7ffffff1fffd3256b7f4c95b
def v1089 : W := 0xfff8fffff003ffd1216b7f4005b
def v1090 : W := 0xfff8ffffffe3ffd3256b7f4c95b
def v1091 : W := 0xe3f8fe0f0fe3e18db3bc2c36cec
def v1092 : W := 0xe3f8fe0f0fe3fd8da3b82c36ced
def v1093 : W := 0xe3f8fe0f0fe3e19da3b86c368e8
def v1094 : W := 0xe3f8fe0f0fe3e19da3b82c768e8
def v1095 : W := 0xe3f8fe0f0fe3e19da3b86c768e8
def v1096 : W := 0xe3f8fe0f8ffffd8da3b82c36cec
def v1097 : W := 0xe3f8ff8f0fe3fd8db3bc2c36cec
def v1098 : W := 0xe3fffe0f0fffe18db3bc2c36cec
def v1099 : W := 0xeff8fe0f7fe3e19da3b82c768e8
def v1100 : W := 0xd3c7f98e8f1f1e5e17c632785c5
def v1101 : W := 0xf3fffe0f8fffe18da3b82c368e8
def v1102 : W := 0xf3f8ff8f8fe3fd8da3b82c368e8
def v1103 : W := 0xf3ffff8f0fe3e18db3bc2c368e8
def v1104 : W := 0xd3c7f98e8f1f1e4e97d6323a5e5
def v1105 : W := 0xfff8fe0fffe3e18da3b82c368e8
def v1106 : W := 0xd3c7f98e8f1f1e4e97d6b23a5e5
def v1107 : W := 0xd3c7ff8e8f1ffe4e97d6323a5e5
def v1108 : W := 0xd3c7f98e8f1ffe4e17c6323a5ed
def v1109 : W := 0xd3c7f98e8f1f1e5e17c672785c5
def v1110 : W := 0xd3c7f98e8f1f1e5e17c672385c5
def v1111 : W := 0xd3c7f98f8ffffe4e17c6323a5e5
def v1112 : W := 0xdfc7f98eff1f1e5e17c632785c5
def v1113 : W := 0xd3fff98e8fff1e4e97d6323a5e5
def v1114 : W := 0xf3c7ff8f8f1ffe4e17c632385c5
def v1115 : W := 0xeff8fe7f7fe3e02ccb91a1b32f2
def v1116 : W := 0xf3ffff8e8f1f1e4e97d632385c5
def v1117 : W := 0xf3fff98f8fff1e4e17c632385c5
def v1118 : W := 0xffc7f98fff1f1e4e17c632385c5
def v1119 : W := 0x3e3f87f1f8fffc2cda9581b36b6
def v1120 : W := 0x3fff87f1fffffc2cda9581b36b6
def v1121 : W := 0xc1c0780e070003d725ea7e4c949
def v1122 : W := 0xc1c0780e070003d725ea7e5c949
def v1123 : W := 0xfffffff1f8fffc2cda9581a36b6
def v1124 : W := 0xffff87fffffffc28da1581a36b6
def v1125 : W := 0xffffffff000003fffefecc00000
def v1126 : W := 0xfc38fff170e003f1686a4cc5a00
def v1127 : W := 0x19000284c40008
def v1128 : W := 0x8921480224a4
def v1129 : W := 0xc829000320a0
def v1130 : W := 0xc12840030484
def v1131 : W := 0x18120280c04808
def v1132 : W := 0x25204424000000
def v1133 : W := 0x24204421208101
def v1134 : W := 0x19120284000000
def v1135 : W := 0x19120000c44800
def v1136 : W := 0x25204001248100
def v1137 : W := 0x25000425240001
def v1138 : W := 0x801c1c0000001208505
def v1139 : W := 0xfe00000000000368a0
def v1140 : W := 0xf1c000000000038584
def v1141 : W := 0xffc00000000008db00
def v1142 : W := 0x100e0e00000000c06828
def v1143 : W := 0x881f1c0000000020484
def v1144 : W := 0xf01c1c0000010181616
def v1145 : W := 0xf01c0000000012c9300
def v1146 : W := 0x108e3e000000000220a0
def v1147 : W := 0x170e0000000000cc5a00
def v1148 : W := 0xe0700000001003218141
def v1149 : W := 0x1f8fc000000000081200
def v1150 : W := 0xe0700000000001e4c900
def v1151 : W := 0xe0700000001002c14848
def v1152 : W := 0xe0f030000010020300c0
def v1153 : W := 0xe8f1c000000001208100
def v1154 : W := 0xf0fe0000000000c04800
def v1155 : W := 0x170e0e00000010183232
def v1156 : W := 0xf8ffffc0001003e3eded
def v1157 : W := 0xfffffe00001003effbe8
def v1158 : W := 0xfffff1c0001003efdfc5
def v1159 : W := 0xffffffc0000011feffb6
def v1160 : W := 0x6000000e00080380002028
def v1161 : W := 0x18000001c0010460000405
def v1162 : W := 0x1f000001c0000434100013
def v1163 : W := 0x1f000001c0010058100416
def v1164 : W := 0x6700000e0000029410001a
def v1165 : W := 0x780000000000016a6000049
def v1166 : W := 0x6700000e00080118102032
def v1167 : W := 0x78000000000401c22010041
def v1168 : W := 0x78000000000401a82010048
def v1169 : W := 0x818000031c0812040020484
def v1170 : W := 0x87f00003fc0000010100012
def v1171 : W := 0x87f1f8fffc08921581a36b6
def v1172 : W := 0xf8000003000c038020300c0
def v1173 : W := 0xf98000031c0001422000041
def v1174 : W := 0xf98e8f1f1c0c13c632385c5
def v1175 : W := 0xfe000003e00001282000048
def v1176 : W := 0x86000003e008821000220a0
def v1177 : W := 0xfe0f0fe3e00c83b82c368e8
def v1178 : W := 0x1c00000070000032400000c900
def v1179 : W := 0xfff00003fc0c13ef61304df
def v1180 : W := 0xfff00003fc08937fe1224ff
def v1181 : W := 0xfff00003fc0c83fb61320fb
def v1182 : W := 0x38000000000021e8108000000
def v1183 : W := 0x70000001c000214040008504
def v1184 : W := 0x70000000000225c048000000
def v1185 : W := 0x70000001c00224c000089300
def v1186 : W := 0x70000001c002058048081604
def v1187 : W := 0x38000000e0002168000085a00
def v1188 : W := 0x38000000e00020c8108083220
def v1189 : W := 0x38000000e00001a0100006820
def v1190 : W := 0x1c000000000000724800000000
def v1191 : W := 0x23f000000000028da148000000
def v1192 : W := 0x20080000803000802000020080
def v1193 : W := 0x1c000000700000604800018100
def v1194 : W := 0x1c000000700000520800014800
def v1195 : W := 0x238000008e00008821000220a0
def v1196 : W := 0x2070000081c000812040020484
def v1197 : W := 0x23f000008fc002048000081200
def v1198 : W := 0x23f87f008fffc28da1581a36b6
def v1199 : W := 0x3c700000f1c000204000008100
def v1200 : W := 0x3c700000000000e16840000000
def v1201 : W := 0x3c000000f00000c02800030080
def v1202 : W := 0x3f800000fe0000120000004800
def v1203 : W := 0x3f800000000000da2900000000
def v1204 : W := 0x3c7f9800f1f1c0e17c620385c5
def v1205 : W := 0x3f8fe000fe3e00da3b820368e8
def v1206 : W := 0x3ff00000ffc000fb694003eda4
def v1207 : W := 0x3ff00000ffc002fee9000bfba0
def v1208 : W := 0x3ff00000ffc002f7e8400bdf84
def v1209 : W := 0xc00000070000030480000c1200
def v1210 : W := 0xc0000707000001000014140012
def v1211 : W := 0xc000070000000304800c000000
def v1212 : W := 0x10070000801c024204001208100
def v1213 : W := 0x1000818080031c0000000000000
def v1214 : W := 0x1000018080001e4000421200001
def v1215 : W := 0x100701800000024214460000000
def v1216 : W := 0x12070000881c000000000000000
def v1217 : W := 0x1007f980801f1e4e17c632385c5
def v1218 : W := 0x120781800000000812040000000
def v1219 : W := 0x13c701808f1c1e4e16c61238585
def v1220 : W := 0x120787f0881ffc08921581224b6
def v1221 : W := 0x123f818088ff1c28da1480a36a4
def v1222 : W := 0x1207f980881f1c0c13c620304c5
def v1223 : W := 0x1c000000f000025000001240000
def v1224 : W := 0x13c781808f1f1c0e16840038584
def v1225 : W := 0x10070180801c1c0010040000404
def v1226 : W := 0x1c070000f01c002048000081200
def v1227 : W := 0x1c070000000002724c000000000
def v1228 : W := 0x1c0701f00000002058048000000
def v1229 : W := 0x1c070180f01c1e725c4612c9705
def v1230 : W := 0x1c0701f0f0001e725c47d340013
def v1231 : W := 0x200006010000e18000280c00008
def v1232 : W := 0x1c0701f0f01c1e725c0593c9716
def v1233 : W := 0x1c0701f0f01c1e5214475348517
def v1234 : W := 0x1c0701f0f01c1e705847d3c1617
def v1235 : W := 0x1c0787f0f01ffc28da1581a36b6
def v1236 : W := 0x1c0701f1f8fffc20580581a36b6
def v1237 : W := 0x1c0701f0f01c1e725c47c181616
def v1238 : W := 0x1e3f01f0f8fc1c28da1581a36b6
def v1239 : W := 0x1fff01f00000027ffed6c000000
def v1240 : W := 0x2038060000000181a0380000000
def v1241 : W := 0x2038000100e0018120000c04800
def v1242 : W := 0x200086010003e00000000000000
def v1243 : W := 0x2038060100e0e00080100002020
def v1244 : W := 0x2238000108e0000000000000000
def v1245 : W := 0x2038fe0100e3e18da3b82c368e8
def v1246 : W := 0x223886000000000882100000000
def v1247 : W := 0x2c0000017000019000000c40000
def v1248 : W := 0x223f860108ffe028da1480a36a4
def v1249 : W := 0x2238fe0108e3e00c83b820320e8
def v1250 : W := 0x223887f108e3fc08921581224b6
def v1251 : W := 0x23f886010fe3e00da29000368a0
def v1252 : W := 0x23f806010fe0e18da2b80c368a8
def v1253 : W := 0x2c0006717000e00000010100012
def v1254 : W := 0x2c380000000001b168000000000
def v1255 : W := 0x2c38000170e0002048000081200
def v1256 : W := 0x2c38067170e0e191a0394d4683a
def v1257 : W := 0x2c3806717000e1b1e839cd4001a
def v1258 : W := 0x2c38067000000020c8108000000
def v1259 : W := 0x2c3887f170e3fc28da1581a36b6
def v1260 : W := 0x2c38067170e0e1b0c839cdc323a
def v1261 : W := 0x2c38067170e0e1b1e839c183232
def v1262 : W := 0x2c38067170e0e1b1e8118dc7a32
def v1263 : W := 0x2c380671f8fffc20c81181a36b6
def v1264 : W := 0x2e3f067178fce028da1581a36b6
def v1265 : W := 0x3c000001f000000000000000000
def v1266 : W := 0x2fff0670000001bffebcc000000
def v1267 : W := 0x3c0007f1f000ffd0006b5f4001b
def v1268 : W := 0x2c38060170e0e1b1e8380cc7a28
def v1269 : W := 0x1c0001f0f0001c0000010100012
def v1270 : W := 0x3c0087f1f003fc08921581224b6
def v1271 : W := 0x3c0087f1f8fffc00000101a36b6
def v1272 : W := 0x3e0787f1f81ffc0812050120496
def v1273 : W := 0x3c3f0001f0fc03f36c001ecdb00
def v1274 : W := 0x3c3887f1f0e3fc20c8118183232
def v1275 : W := 0x3c0787f1f01ffc2058058181616
def v1276 : W := 0x3c3f07f1f0fcfc20d8158183636
def v1277 : W := 0x3c3f07f0000003f3fc7ec000000
def v1278 : W := 0x3e3f00000000002048000000000
def v1279 : W := 0x3e3887f1f8e3fc08821101220b2
def v1280 : W := 0x3e3f0001f8fc0028da1480a36a4
def v1281 : W := 0x3e3f87f0f01c1c28da158181616
def v1282 : W := 0x3e3f8181f8ff1c285a0400a1684
def v1283 : W := 0x3e3f0001f8fc02724c0012c9300
def v1284 : W := 0x3e3f0671f8fce020c8118183232
def v1285 : W := 0x3e3f01f1f8fc1c2058058181616
def v1286 : W := 0x3e3f8601f8ffe028ca1000a32a0
def v1287 : W := 0x3e3f87f0000001b9fa3cc000000
def v1288 : W := 0x3e3f87f00003fc28da1581224b6
def v1289 : W := 0x3e3f87f00000027ade56c000000
def v1290 : W := 0x3e3f87f1f8fffdb8da3dcde36be
def v1291 : W := 0x3e3f87f170e0e028da158183232
def v1292 : W := 0x3e3f87f1f8fffe7ade57c1a36b6
def v1293 : W := 0x3e3f87f1f8fffdb9fa3dc1a36b6
def v1294 : W := 0x3e3f87f1f8fffdb9fa158de7eb6
def v1295 : W := 0x3e3f87f1f8fffe7ade1593eb7b6
def v1296 : W := 0x3e3f87f1f8fffe78da57d3e36b7
def v1297 : W := 0x3e3f87fffffffc28da159feffb6
def v1298 : W := 0x3e3f0001f8fc01b168000cc5a00
def v1299 : W := 0xc000f80e0003000001002000040
def v1300 : W := 0x3fff87f00000002ffe948000000
def v1301 : W := 0x3fff87f1fffffc2bfe1581affb6
def v1302 : W := 0xc000780e0000024001423200041
def v1303 : W := 0xc000000e000003d000001e40000
def v1304 : W := 0xc000780e0000018001282c00048
def v1305 : W := 0xc1c078000000018520a80000000
def v1306 : W := 0xc1c0000e0700018120000c04800
def v1307 : W := 0xc1c00000000003d324000000000
def v1308 : W := 0xc000fffe0003ffd0016b7f4005b
def v1309 : W := 0xc1c0000e0700024204001208100
def v1310 : W := 0xc1c078000000024604c20000000
def v1311 : W := 0xc1c0780e000003d725ea7e40049
def v1312 : W := 0xc3c0000e0f00000000000000000
def v1313 : W := 0xc1c0780e070003c725ea3e1c949
def v1314 : W := 0xc1c0780e070003d605ea7e58149
def v1315 : W := 0xc1c0780e070003d521ea7e54849
def v1316 : W := 0xc1c0780f0fe3e18521a82c368e8
def v1317 : W := 0xc1c0780e070003d725ea6c14848
def v1318 : W := 0xc1c0780e070003d725c23e5c941
def v1319 : W := 0xc1c0780e070003d725a83e5c948
def v1320 : W := 0xc1c0780e8f1f1e4605c232385c5
def v1321 : W := 0xc1c0780e070003d725ea7218141
def v1322 : W := 0xc1c0fe0e0703e18da3b82c368e8
def v1323 : W := 0xc1c0f98e07031e4e17c632385c5
def v1324 : W := 0xc3c0f80f0fe3e00c03802c368e8
def v1325 : W := 0xc3c0f8000000000c02800000000
def v1326 : W := 0xc3c0f80e0f03024e07c232381c1
def v1327 : W := 0xc3c0f80e0f03018d23a82c348c8
def v1328 : W := 0xc3c0f80e8f1f1c0c038032385c5
def v1329 : W := 0xc3f8f80e0fe3000da39020368e0
def v1330 : W := 0xc3c7780e0f1c024e17c632385c5
def v1331 : W := 0xc3c0fe0e0f03e00c83b820320e8
def v1332 : W := 0xc3c0f98e0f031c0c13c620304c5
def v1333 : W := 0xc3f8780e0fe0018da3b82c368e8
def v1334 : W := 0xc3c7f80e0f1f000e178420385c4
def v1335 : W := 0xd000000e8000024000001200000
def v1336 : W := 0xc3ff7800000003fffefec000000
def v1337 : W := 0xd000fffe8003fe40016b730005b
def v1338 : W := 0xd000f98e80031fd0016a7e40049
def v1339 : W := 0xd000f98e80031e4c13c632304c5
def v1340 : W := 0xd000f98e8f1f1e40014232385c5
def v1341 : W := 0xd3c0f98e8f031e4c03c232300c1
def v1342 : W := 0xd1c0f98e87031e4605c23218141
def v1343 : W := 0xd007f98e801f1e4215463208545
def v1344 : W := 0xd207f98e881f1e48134632204c5
def v1345 : W := 0xd3c700000000024204000000000
def v1346 : W := 0xd3c7818e8f1f1e4a16041228584
def v1347 : W := 0xd3c7000e8f1c03d324001e4c900
def v1348 : W := 0xd3c7018e8f1c1e4214461208505
def v1349 : W := 0xd3c7780e8f1c024605c23218141
def v1350 : W := 0xd3c7f80e8f1f024e078032381c0
def v1351 : W := 0xd3c7f980000003df36ee4000000
def v1352 : W := 0xd3c7f98000031e4e17c620304c5
def v1353 : W := 0xd3c7f98e0700024e17c63218141
def v1354 : W := 0xd3c7f98e80031e4e17c63200041
def v1355 : W := 0xd3c7f98e0f03024e17c620300c0
def v1356 : W := 0xd3c7f98e8f1f1fdf37c63e7cdc5
def v1357 : W := 0xd3c7f98e8f1f1fde17ee7e785cd
def v1358 : W := 0xd3c7f98e8f1f1fcf37ee3e3cdcd
def v1359 : W := 0xd3c7f98f8ffffe4e17c63e3eded
def v1360 : W := 0xd3c7f98e8f1f1fdf37ee72385c5
def v1361 : W := 0xd3c7f98fffff1e4e17c63efdfc5
def v1362 : W := 0xd3c7ff8e8f1ffe4e97fe323a5ed
def v1363 : W := 0xd3c7fffe8f1ffe4e17ef73385df
def v1364 : W := 0xd3fff98e8f1f1e6fffd6b2385c5
def v1365 : W := 0xd3fff9800000026ffed68000000
def v1366 : W := 0xd3fff98e8fff1e4fb7d6323ede5
def v1367 : W := 0xdc00f9fef0031e5001437340053
def v1368 : W := 0xdc0079fef0001fd0016b7f4005b
def v1369 : W := 0xd3fff98e8fff1e6f7fc632bdfc5
def v1370 : W := 0xddc7000ef71c03f36c001ecdb00
def v1371 : W := 0xdfc7f98eff1f1e7e5fc632f97c5
def v1372 : W := 0xdfc7000eff1c02724c0012c9300
def v1373 : W := 0xe238fe0f08e3e18883382c220e8
def v1374 : W := 0xe000000f0000018000000c00000
def v1375 : W := 0xdfc7f9feff1f1e5e17c773785d7
def v1376 : W := 0xe000ffff0003fd80016b6d0005b
def v1377 : W := 0xe000fe0f0003e3d0016a7e40049
def v1378 : W := 0xe000fe0f0003e18c83b82c320e8
def v1379 : W := 0xe000fe0f0fe3e18001282c368e8
def v1380 : W := 0xe1c0fe0f0703e18521a82c14848
def v1381 : W := 0xe038fe0f00e3e181a1382c06868
def v1382 : W := 0xe3f800000000018120000000000
def v1383 : W := 0xe3c0fe0f0f03e18c03a82c300c8
def v1384 : W := 0xe3f8860f0fe3e189a2100c268a0
def v1385 : W := 0xe3f8000f0fe003d324001e4c900
def v1386 : W := 0xe3f8780f0fe0018521a82c14848
def v1387 : W := 0xe3f8060f0fe0e181a0380c06828
def v1388 : W := 0xe3f8f80f0fe3018d23802c348c0
def v1389 : W := 0xe3f8fe0f0fe3e3dda3fa7e768e9
def v1390 : W := 0xe3f8fe0f0003e18da3b82c00048
def v1391 : W := 0xe3f8fe000003e18da3b820320e8
def v1392 : W := 0xe3f8fe00000003dfa6fa4000000
def v1393 : W := 0xe3f8fe0e0700018da3b82c14848
def v1394 : W := 0xe3f8fe0e0f03018da3b820300c0
def v1395 : W := 0xe3f8fe0f0fe3e3cfa7fa3e3e9e9
def v1396 : W := 0xe3f8ffff0fe3fd8da3fb6d368fb
def v1397 : W := 0xe3f8fe0f8ffffd8da3b83e3eded
def v1398 : W := 0xe3f8fe0f0fe3e3dfa7fa6c368e8
def v1399 : W := 0xe3f8fe0f0fe3e3dfa7b83e7e9e8
def v1400 : W := 0xe3f8fe0fffffe18da3b83effbe8
def v1401 : W := 0xe3f8ff8f0fe3fd8db3fe2c36ced
def v1402 : W := 0xe3fffe00000001affebc8000000
def v1403 : W := 0xe3fffe0f0fffe18fb7bc2c3edec
def v1404 : W := 0xe3fffe0f0fe3e1afffbcac368e8
def v1405 : W := 0xec00fe7f7003e19001296d4005a
def v1406 : W := 0xec007e7f7000e3d0016b7f4005b
def v1407 : W := 0xe3fffe0f0fffe1afefb82cbfbe8
def v1408 : W := 0xedf8000f77e003f36c001ecdb00
def v1409 : W := 0xeff8fe0f7fe3e1bdebb82cf7ae8
def v1410 : W := 0xeff8000f7fe001b168000cc5a00
def v1411 : W := 0xf000ff8f8003ffc0016a3e00049
def v1412 : W := 0xeff8fe7f7fe3e19da3b96d768fa
def v1413 : W := 0xf3f8ff8f8fe3ffcda3fa3e368e9
def v1414 : W := 0xf3c7ff8f8f1fffce17ee3e385cd
def v1415 : W := 0xf3ffff80000003cfb6fe0000000
def v1416 : W := 0xf3fffe0f8fffe3cfa7b83e3e9e8
def v1417 : W := 0xf3fff98f8fff1fcf37c63e3cdc5
def v1418 : W := 0xf3ffff8f0fe3e3cfb7fe2c368e8
def v1419 : W := 0xf3ffff8e8f1f1fcfb7fe32385c5
def v1420 : W := 0xfc00fe0ff003e3d001283e40048
def v1421 : W := 0xfc00780ff00003d0016a7e40049
def v1422 : W := 0xfc00067ff000e3d000295f4001a
def v1423 : W := 0xfc0001fff0001fd000435f40013
def v1424 : W := 0xfc00f98ff0031fd001423e40041
def v1425 : W := 0xfc00fffff003ffdc83fb7f720fb
def v1426 : W := 0xfc00fffff003ffdc13ef7f704df
def v1427 : W := 0xfc07000ff01c03f24c001ec9300
def v1428 : W := 0xfc07fffff01ffff0596fffc165f
def v1429 : W := 0xfc07fffff01fffd2156f7f4855f
def v1430 : W := 0xfc38000ff0e003f168001ec5a00
def v1431 : W := 0xfc38fffff0e3fff0c97bffc327b
def v1432 : W := 0xfc38fffff0e3ffd1a17b7f4687b
def v1433 : W := 0xfe3f000ff8fc03f048001ec1200
def v1434 : W := 0xfe38fffff8e3ffd8837b7f620fb
def v1435 : W := 0xfe07fffff81fffd8136f7f604df
def v1436 : W := 0xfe3f87fff8fffff8da159fe36b6
def v1437 : W := 0xffc0ffffff03ffdc03eb7f700db
def v1438 : W := 0xffc7f98fff1f1fde17c63e785c5
def v1439 : W := 0xfff8fe0fffe3e3dda3b83e768e8
def v1440 : W := 0xffff0000000003fffe948000000
def v1441 : W := 0xffff000ffffc03fbfe149eeffa4
def v1442 : W := 0xfc00fffff003ffd8937fff624ff
def v1443 : W := 0xffff780ffffc03f76dc23eddb41
def v1444 : W := 0xffff000ffffc03ffee901effba0
def v1445 : W := 0xffff01f0000003f37c46c000000
def v1446 : W := 0xffff018ffffc1ff37c461ecdf05
def v1447 : W := 0xffff067ffffce3f3ec119fcfb32
def v1448 : W := 0xffff0670000003f3ec38c000000
def v1449 : W := 0xffff060ffffce3f3ec381ecfb28
def v1450 : W := 0xffff01fffffc1ff37c059fcdf16
def v1451 : W := 0xffff7800000003f76cea4000000
def v1452 : W := 0xffff780ffffc03f76da83eddb48
def v1453 : W := 0xfffff80fffff03ff6f803efdbc0
def v1454 : W := 0xffff87f0000003fbfe148000000
def v1455 : W := 0xffff860fffffe3fbee101eefba0
def v1456 : W := 0xffff818fffff1ffb7e041eedf84
def v1457 : W := 0xffff87f1f8fffffbfe1581a36b6
def v1458 : W := 0xfffff98e8f1f1fff7fc632385c5
def v1459 : W := 0xfffff980000003ff7ec60000000
def v1460 : W := 0xfffffe0f0fe3e3ffefb82c368e8
def v1461 : W := 0xfffffe00000003ffeeb80000000
def v1462 : W := 0xffffff8ffffffffffffe3efffed
def v1463 : W := 0xfffffff00003e3fffffee0320e8
def v1464 : W := 0xfffffff000031ffffffee0304c5
def v1465 : W := 0xfffffff00003ffffffffe10005b
def v1466 : W := 0xfffffff00003fffffeffc1224b6
def v1467 : W := 0xfffffff170e0e3fffeffc183232
def v1468 : W := 0xfffffff0f01c1ffffeffc181616
def v1469 : W := 0xfffffff0f0001ffffeffd340013
def v1470 : W := 0xfffffff17000e3fffeffcd4001a
def v1471 : W := 0xfffffffe000003fffffefe40049
def v1472 : W := 0xfffffffe070003fffffef218141
def v1473 : W := 0xfffffffe070003fffffeec14848
def v1474 : W := 0xfffffffe0f0303fffffee0300c0
def v1475 : W := 0xffffffffffffffdfb7ff7f7edff
def v1476 : W := 0xffffffff0003e3fffffeec00048
def v1477 : W := 0xffffffff8ffffffffffefe3eded
def v1478 : W := 0xffffffffffe3ffffffffff768fb
def v1479 : W := 0xffffffffff1fffffffffff785df
def v1480 : W := 0xfffffffff8ffffffffffffe36ff
def v1481 : W := 0xffffffffffffffffffffedb7efe
def v1482 : W := 0xffffffffffffffff7fef7ffdfdf
def v1483 : W := 0xfffffffffffffffbff7fffeffff
def v1484 : W := 0xffffffffffffffefffffbfbffff
def v1485 : W := 0xfffffffffffffffedffffffb7ff
def v1486 : W := 0xfffffffffffffffdfbfffff7eff
def v1487 : W := 0xffffffffffffffffffbdbfffffe
def v1488 : W := 0xffffffffffffffffeffb7fffbfb
def v1489 : W := 0xffffffffffffffffffd7bfffff7
def v1490 : W := 0xfffffffffffffffffffff3bb7f7
def v1491 : W := 0xfffffffe80031ffffffef200041
def v1492 : W := 0xffff000ffffc03ff7e841efdf84

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 108, Nat.testBit (3941132800 * 2 ^ 32 + 3941115904) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v6,v1,v7,v8] (.node [v9,v0,v2,v10] (.node [v11,v0,v1,v10] (.node [v12,v0,v1,v3] .nil .nil) (.node [v13,v0,v2,v3] .nil .nil)) (.node [v6,v14,v2,v8] (.node [v15,v0,v3,v10] .nil .nil) .nil)) (.node [v16,v1,v2,v10] (.node [v17,v1,v2,v3] (.node [v0,v14,v7,v8] .nil .nil) .nil) (.node [v2,v18,v3,v10] (.node [v1,v19,v3,v10] .nil .nil) .nil)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4lll : BinaryTree (List W) := (.node [v20,v16,v1,v2,v4] (.node [v21,v22,v0,v1,v2] (.node [v23,v0,v1,v2,v3] (.node [v24,v22,v0,v1,v2] (.node [v25,v26,v0,v1,v3] (.node [v27,v28,v0,v2,v3] .nil .nil) .nil) (.node [v29,v30,v1,v2,v3] .nil .nil)) (.node [v31,v1,v19,v3,v4] (.node [v32,v22,v0,v1,v2] (.node [v33,v0,v1,v2,v3] .nil .nil) .nil) (.node [v34,v2,v18,v3,v4] .nil .nil))) (.node [v21,v15,v0,v3,v4] (.node [v21,v35,v0,v2,v3] (.node [v21,v11,v0,v1,v4] (.node [v21,v36,v0,v1,v3] .nil .nil) .nil) (.node [v21,v9,v0,v2,v4] .nil .nil)) (.node [v21,v1,v19,v3,v4] (.node [v21,v16,v1,v2,v4] (.node [v21,v37,v1,v2,v3] .nil .nil) .nil) (.node [v21,v2,v18,v3,v4] .nil .nil)))) (.node [v38,v35,v0,v2,v3] (.node [v39,v22,v0,v1,v2] (.node [v40,v1,v19,v3,v4] (.node [v41,v11,v0,v1,v4] (.node [v42,v9,v0,v2,v4] .nil .nil) .nil) (.node [v43,v2,v18,v3,v4] .nil .nil)) (.node [v38,v36,v0,v1,v3] (.node [v38,v22,v0,v1,v2] (.node [v44,v22,v0,v1,v2] .nil .nil) .nil) (.node [v38,v11,v0,v1,v4] .nil .nil))) (.node [v38,v1,v19,v3,v4] (.node [v38,v37,v1,v2,v3] (.node [v38,v15,v0,v3,v4] (.node [v38,v9,v0,v2,v4] .nil .nil) .nil) (.node [v38,v16,v1,v2,v4] .nil .nil)) (.node [v45,v46,v0,v1,v2] (.node [v45,v47,v0,v1,v2] (.node [v38,v2,v18,v3,v4] .nil .nil) .nil) (.node [v48,v1,v19,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := (.node [v49,v0,v1,v2,v4] (.node [v50,v0,v1,v2,v10] (.node [v51,v52,v1,v2,v10] (.node [v53,v0,v1,v2,v10] (.node [v53,v52,v1,v2,v10] (.node [v54,v0,v1,v2,v3] .nil .nil) .nil) (.node [v53,v55,v1,v2,v10] .nil .nil)) (.node [v56,v0,v1,v2,v10] (.node [v57,v58,v0,v1,v10] (.node [v59,v60,v0,v2,v10] .nil .nil) .nil) (.node [v56,v61,v1,v2,v4] .nil .nil))) (.node [v47,v0,v1,v2,v8] (.node [v62,v0,v1,v2,v10] (.node [v63,v1,v19,v4,v5] (.node [v63,v0,v1,v2,v10] .nil .nil) .nil) (.node [v62,v2,v18,v4,v5] .nil .nil)) (.node [v64,v0,v1,v2,v4] (.node [v47,v0,v1,v2,v65] (.node [v47,v0,v1,v2,v3] .nil .nil) .nil) (.node [v49,v66,v0,v1,v2] .nil .nil)))) (.node [v22,v0,v1,v2,v67] (.node [v22,v68,v0,v2,v5] (.node [v69,v22,v0,v1,v2] (.node [v70,v22,v0,v1,v2] (.node [v49,v0,v1,v2,v10] .nil .nil) .nil) (.node [v22,v71,v0,v1,v5] .nil .nil)) (.node [v22,v0,v1,v7,v5] (.node [v22,v0,v14,v2,v5] (.node [v22,v6,v1,v2,v5] .nil .nil) .nil) (.node [v22,v0,v1,v2,v72] .nil .nil))) (.node [v22,v0,v1,v2,v73] (.node [v22,v0,v1,v2,v74] (.node [v22,v0,v1,v2,v5] (.node [v22,v0,v1,v2,v75] .nil .nil) .nil) (.node [v22,v0,v1,v2,v76] .nil .nil)) (.node [v77,v19,v3,v4,v5] (.node [v78,v0,v1,v2,v3] (.node [v22,v79,v1,v2,v5] .nil .nil) .nil) (.node [v80,v18,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v81,v2,v18,v3,v5] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrl : BinaryTree (List W) := (.node [v36,v0,v1,v3,v82] (.node [v83,v18,v3,v4,v5] (.node [v84,v0,v1,v2,v10] (.node [v85,v2,v3,v10,v86] (.node [v85,v2,v87,v88,v5] (.node [v85,v89,v87,v4,v5] .nil .nil) .nil) (.node [v90,v0,v1,v2,v10] .nil .nil)) (.node [v91,v92,v1,v3,v10] (.node [v93,v0,v1,v2,v10] (.node [v93,v36,v0,v1,v5] .nil .nil) .nil) (.node [v83,v0,v1,v3,v10] .nil .nil))) (.node [v94,v0,v1,v3,v4] (.node [v95,v0,v1,v3,v10] (.node [v71,v0,v1,v3,v10] (.node [v71,v0,v1,v8,v65] .nil .nil) .nil) (.node [v96,v0,v1,v3,v4] .nil .nil)) (.node [v36,v0,v1,v72,v3] (.node [v36,v0,v1,v97,v3] (.node [v36,v98,v0,v1,v3] .nil .nil) .nil) (.node [v36,v0,v1,v3,v5] .nil .nil)))) (.node [v99,v0,v1,v3,v4] (.node [v11,v0,v1,v100,v4] (.node [v36,v0,v1,v101,v5] (.node [v36,v0,v1,v3,v73] (.node [v36,v0,v1,v3,v102] .nil .nil) .nil) (.node [v11,v0,v1,v72,v4] .nil .nil)) (.node [v11,v0,v1,v4,v103] (.node [v11,v0,v1,v4,v5] (.node [v11,v0,v1,v104,v4] .nil .nil) .nil) (.node [v11,v0,v1,v4,v73] .nil .nil))) (.node [v105,v0,v1,v2,v10] (.node [v106,v1,v3,v10,v107] (.node [v106,v1,v108,v109,v5] (.node [v106,v110,v108,v4,v5] .nil .nil) .nil) (.node [v111,v0,v1,v2,v10] .nil .nil)) (.node [v112,v113,v2,v3,v10] (.node [v114,v0,v1,v2,v10] (.node [v114,v35,v0,v2,v5] .nil .nil) .nil) (.node [v115,v0,v2,v3,v10] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := (.node [v116,v0,v2,v3,v4] (.node [v35,v0,v2,v3,v117] (.node [v118,v0,v2,v3,v4] (.node [v119,v0,v2,v3,v10] (.node [v68,v0,v2,v3,v10] (.node [v68,v0,v2,v8,v65] .nil .nil) .nil) (.node [v120,v0,v2,v3,v4] .nil .nil)) (.node [v35,v0,v2,v72,v3] (.node [v35,v0,v121,v2,v3] (.node [v35,v122,v0,v2,v3] .nil .nil) .nil) (.node [v35,v0,v2,v3,v5] .nil .nil))) (.node [v9,v0,v2,v123,v4] (.node [v35,v0,v2,v124,v5] (.node [v35,v0,v2,v3,v73] (.node [v35,v0,v2,v3,v125] .nil .nil) .nil) (.node [v9,v0,v2,v72,v4] .nil .nil)) (.node [v9,v0,v2,v4,v126] (.node [v9,v0,v2,v4,v5] (.node [v9,v0,v2,v127,v4] .nil .nil) .nil) (.node [v9,v0,v2,v4,v73] .nil .nil)))) (.node [v128,v3,v4,v5,v129] (.node [v15,v0,v3,v4,v5] (.node [v15,v0,v130,v3,v4] (.node [v15,v0,v131,v3,v4] (.node [v15,v0,v132,v3,v4] .nil .nil) .nil) (.node [v15,v0,v72,v3,v4] .nil .nil)) (.node [v15,v0,v3,v4,v133] (.node [v15,v0,v3,v4,v134] (.node [v15,v0,v3,v4,v135] .nil .nil) .nil) (.node [v15,v0,v3,v4,v73] .nil .nil))) (.node [v52,v136,v1,v2,v10] (.node [v52,v137,v1,v2,v10] (.node [v52,v138,v1,v2,v10] (.node [v139,v0,v3,v4,v5] .nil .nil) .nil) (.node [v52,v0,v1,v2,v10] .nil .nil)) (.node [v52,v1,v2,v140,v4] (.node [v52,v1,v2,v141,v4] (.node [v52,v30,v1,v2,v10] .nil .nil) .nil) (.node [v52,v1,v2,v142,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v115,v19,v3,v4,v5] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v143,v144,v0,v3,v10] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rll : BinaryTree (List W) := (.node [v6,v1,v2,v3,v10] (.node [v145,v1,v2,v146,v4] (.node [v147,v0,v1,v2,v10] (.node [v148,v0,v1,v2,v10] (.node [v52,v1,v2,v149,v10] (.node [v52,v1,v2,v150,v4] .nil .nil) .nil) (.node [v151,v0,v1,v2,v10] .nil .nil)) (.node [v152,v37,v1,v2,v5] (.node [v152,v0,v1,v2,v10] (.node [v153,v0,v1,v2,v10] .nil .nil) .nil) (.node [v154,v1,v2,v3,v4] .nil .nil))) (.node [v6,v14,v2,v3,v73] (.node [v155,v1,v2,v156,v4] (.node [v155,v1,v2,v146,v4] (.node [v137,v1,v2,v3,v157] .nil .nil) .nil) (.node [v6,v14,v2,v158,v5] .nil .nil)) (.node [v6,v1,v2,v8,v4] (.node [v6,v1,v7,v3,v73] (.node [v6,v1,v7,v158,v5] .nil .nil) .nil) (.node [v6,v1,v2,v8,v65] .nil .nil)))) (.node [v0,v159,v2,v3,v10] (.node [v0,v160,v2,v3,v10] (.node [v0,v161,v162,v3,v10] (.node [v163,v1,v2,v8,v4] (.node [v164,v1,v2,v3,v10] .nil .nil) .nil) (.node [v0,v165,v2,v3,v10] .nil .nil)) (.node [v0,v166,v3,v4,v5] (.node [v0,v167,v1,v3,v10] (.node [v0,v168,v1,v3,v10] .nil .nil) .nil) (.node [v0,v169,v2,v170,v10] .nil .nil))) (.node [v0,v110,v2,v3,v10] (.node [v0,v171,v2,v3,v172] (.node [v0,v173,v2,v3,v4] (.node [v0,v174,v2,v3,v4] .nil .nil) .nil) (.node [v0,v175,v2,v3,v10] .nil .nil)) (.node [v0,v14,v2,v3,v10] (.node [v0,v14,v2,v8,v65] (.node [v0,v14,v7,v3,v73] .nil .nil) .nil) (.node [v0,v176,v2,v3,v10] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := (.node [v0,v1,v2,v177,v65] (.node [v0,v1,v178,v3,v10] (.node [v0,v1,v179,v3,v180] (.node [v0,v1,v181,v3,v4] (.node [v0,v1,v182,v3,v10] (.node [v0,v1,v183,v184,v10] .nil .nil) .nil) (.node [v0,v1,v185,v3,v4] .nil .nil)) (.node [v0,v1,v7,v8,v65] (.node [v0,v1,v89,v3,v10] (.node [v0,v1,v186,v3,v10] .nil .nil) .nil) (.node [v0,v1,v7,v3,v10] .nil .nil))) (.node [v0,v1,v2,v187,v4] (.node [v0,v1,v2,v188,v4] (.node [v0,v1,v2,v189,v10] (.node [v0,v1,v190,v3,v10] .nil .nil) .nil) (.node [v0,v1,v2,v191,v10] .nil .nil)) (.node [v0,v1,v2,v8,v192] (.node [v0,v1,v2,v8,v193] (.node [v0,v1,v2,v146,v10] .nil .nil) .nil) (.node [v0,v1,v2,v8,v65] .nil .nil)))) (.node [v0,v1,v2,v3,v194] (.node [v0,v1,v2,v156,v10] (.node [v0,v1,v2,v87,v195] (.node [v0,v1,v2,v108,v10] (.node [v0,v1,v2,v108,v196] .nil .nil) .nil) (.node [v0,v1,v2,v87,v10] .nil .nil)) (.node [v0,v1,v2,v3,v197] (.node [v0,v1,v2,v3,v198] (.node [v0,v1,v2,v3,v199] .nil .nil) .nil) (.node [v0,v1,v2,v3,v200] .nil .nil))) (.node [v0,v1,v2,v3,v201] (.node [v0,v1,v2,v3,v202] (.node [v0,v1,v2,v3,v203] (.node [v0,v1,v2,v3,v204] .nil .nil) .nil) (.node [v0,v1,v2,v3,v205] .nil .nil)) (.node [v0,v1,v2,v3,v10] (.node [v0,v1,v2,v3,v195] (.node [v0,v1,v2,v3,v196] .nil .nil) .nil) (.node [v0,v1,v2,v3,v206] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v0,v207,v2,v3,v10] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrl : BinaryTree (List W) := (.node [v0,v1,v208,v3,v10] (.node [v0,v1,v2,v209,v10] (.node [v0,v1,v2,v3,v210] (.node [v0,v1,v2,v3,v211] (.node [v0,v1,v2,v3,v212] (.node [v0,v1,v2,v3,v213] .nil .nil) .nil) (.node [v0,v1,v2,v3,v214] .nil .nil)) (.node [v0,v1,v2,v215,v65] (.node [v0,v1,v2,v216,v10] (.node [v0,v1,v2,v217,v10] .nil .nil) .nil) (.node [v0,v1,v2,v218,v10] .nil .nil))) (.node [v0,v1,v2,v219,v10] (.node [v0,v1,v2,v220,v65] (.node [v0,v1,v2,v221,v10] (.node [v0,v1,v2,v222,v10] .nil .nil) .nil) (.node [v0,v1,v2,v124,v10] .nil .nil)) (.node [v0,v1,v2,v73,v223] (.node [v0,v1,v2,v101,v10] (.node [v0,v1,v2,v224,v65] .nil .nil) .nil) (.node [v0,v1,v225,v3,v10] .nil .nil)))) (.node [v226,v1,v2,v3,v10] (.node [v0,v227,v2,v3,v10] (.node [v0,v1,v3,v228,v10] (.node [v0,v1,v229,v3,v10] (.node [v0,v1,v230,v3,v10] .nil .nil) .nil) (.node [v0,v231,v2,v3,v10] .nil .nil)) (.node [v0,v2,v3,v232,v10] (.node [v0,v2,v233,v3,v10] (.node [v0,v234,v2,v3,v10] .nil .nil) .nil) (.node [v0,v235,v3,v4,v5] .nil .nil))) (.node [v79,v1,v2,v8,v65] (.node [v61,v1,v2,v146,v4] (.node [v236,v37,v1,v2,v3] (.node [v237,v1,v2,v3,v4] .nil .nil) .nil) (.node [v61,v1,v2,v3,v4] .nil .nil)) (.node [v37,v238,v1,v2,v3] (.node [v239,v1,v2,v3,v4] (.node [v79,v1,v2,v3,v10] .nil .nil) .nil) (.node [v37,v1,v2,v72,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := (.node [v1,v19,v3,v4,v240] (.node [v16,v1,v2,v4,v241] (.node [v242,v1,v2,v3,v4] (.node [v37,v1,v2,v3,v73] (.node [v37,v1,v2,v3,v243] (.node [v37,v1,v2,v3,v244] .nil .nil) .nil) (.node [v37,v1,v2,v218,v5] .nil .nil)) (.node [v16,v1,v2,v245,v4] (.node [v16,v1,v2,v246,v4] (.node [v16,v1,v2,v72,v4] .nil .nil) .nil) (.node [v16,v1,v2,v4,v5] .nil .nil))) (.node [v1,v247,v19,v3,v4] (.node [v159,v19,v3,v4,v5] (.node [v248,v19,v3,v4,v5] (.node [v16,v1,v2,v4,v73] .nil .nil) .nil) (.node [v110,v19,v3,v4,v5] .nil .nil)) (.node [v1,v19,v108,v4,v5] (.node [v1,v19,v72,v3,v4] (.node [v1,v249,v19,v3,v4] .nil .nil) .nil) (.node [v1,v19,v3,v109,v5] .nil .nil)))) (.node [v2,v18,v72,v3,v4] (.node [v250,v18,v3,v4,v5] (.node [v1,v19,v3,v4,v73] (.node [v1,v19,v3,v4,v251] (.node [v1,v19,v3,v4,v5] .nil .nil) .nil) (.node [v19,v233,v3,v4,v5] .nil .nil)) (.node [v2,v252,v18,v3,v4] (.node [v89,v18,v3,v4,v5] (.node [v182,v18,v3,v4,v5] .nil .nil) .nil) (.node [v2,v253,v18,v3,v4] .nil .nil))) (.node [v2,v18,v3,v4,v254] (.node [v2,v18,v3,v4,v255] (.node [v2,v18,v3,v88,v5] (.node [v2,v18,v87,v4,v5] .nil .nil) .nil) (.node [v2,v18,v3,v4,v5] .nil .nil)) (.node [v229,v3,v4,v254,v86] (.node [v18,v229,v3,v4,v5] (.node [v2,v18,v3,v4,v73] .nil .nil) .nil) (.node [v233,v3,v4,v251,v107] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v37,v1,v2,v3,v5] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v1,v2,v3,v256] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v52,v1,v2,v257,v10] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5llllll : BinaryTree (List W) := (.node [v24,v0,v1,v2,v3,v4] (.node [v25,v0,v1,v2,v3,v10] (.node [v258,v0,v1,v2,v3,v73] (.node [v258,v0,v1,v2,v189,v4] (.node [v259,v0,v1,v2,v3,v10] .nil .nil) (.node [v258,v0,v1,v2,v3,v10] .nil .nil)) (.node [v27,v0,v1,v2,v3,v10] (.node [v260,v261,v0,v2,v3,v4] .nil .nil) (.node [v262,v263,v0,v1,v3,v4] .nil .nil))) (.node [v24,v264,v0,v1,v2,v4] (.node [v24,v45,v265,v0,v1,v2] (.node [v266,v267,v1,v2,v3,v4] .nil .nil) (.node [v24,v265,v0,v1,v2,v3] .nil .nil)) (.node [v24,v0,v1,v2,v3,v268] (.node [v24,v0,v1,v2,v8,v4] .nil .nil) .nil))) (.node [v269,v81,v0,v1,v2,v3] (.node [v270,v0,v1,v2,v3,v4] (.node [v24,v0,v1,v2,v3,v10] (.node [v24,v0,v1,v2,v3,v193] .nil .nil) (.node [v24,v0,v1,v2,v3,v65] .nil .nil)) (.node [v271,v0,v1,v2,v3,v4] (.node [v272,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v29,v0,v1,v2,v3,v10] (.node [v273,v48,v0,v1,v2,v3] (.node [v269,v0,v1,v2,v3,v4] .nil .nil) (.node [v273,v0,v1,v2,v3,v4] .nil .nil)) (.node [v274,v0,v1,v275,v3,v4] (.node [v276,v0,v1,v2,v72,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllll : everyKey (rowOK 4 tree_4) tree_5llllll = true := by decide +kernel
def tree_5lllllr : BinaryTree (List W) := (.node [v277,v278,v1,v2,v3,v4] (.node [v279,v280,v1,v2,v3,v4] (.node [v281,v0,v1,v2,v3,v4] (.node [v282,v0,v283,v2,v3,v4] (.node [v284,v0,v1,v2,v3,v4] .nil .nil) (.node [v281,v114,v0,v1,v2,v4] .nil .nil)) (.node [v279,v0,v1,v2,v146,v4] (.node [v279,v0,v1,v2,v72,v4] .nil .nil) .nil)) (.node [v277,v0,v1,v2,v3,v10] (.node [v285,v0,v1,v2,v3,v4] (.node [v285,v152,v0,v1,v2,v4] .nil .nil) (.node [v277,v0,v1,v2,v146,v4] .nil .nil)) (.node [v277,v286,v1,v2,v3,v4] (.node [v277,v280,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v287,v145,v1,v2,v3,v4] (.node [v288,v0,v1,v2,v3,v4] (.node [v277,v61,v1,v2,v3,v4] (.node [v277,v289,v1,v2,v3,v4] .nil .nil) (.node [v277,v267,v1,v2,v3,v4] .nil .nil)) (.node [v290,v0,v1,v2,v3,v4] (.node [v291,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v292,v293,v0,v2,v3,v4] (.node [v294,v0,v295,v2,v3,v4] (.node [v296,v0,v1,v2,v3,v4] .nil .nil) (.node [v297,v0,v1,v2,v3,v4] .nil .nil)) (.node [v292,v261,v0,v2,v3,v4] (.node [v292,v298,v0,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllr : everyKey (rowOK 4 tree_4) tree_5lllllr = true := by decide +kernel
def tree_5lllll : BinaryTree (List W) := .node [v284,v93,v0,v1,v2,v4] tree_5llllll tree_5lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by
  change (_ && everyKey _ tree_5llllll && everyKey _ tree_5lllllr) = true
  rw [ok_tree_5llllll, ok_tree_5lllllr]
  decide +kernel
def tree_5llllrl : BinaryTree (List W) := (.node [v299,v263,v0,v1,v3,v4] (.node [v300,v0,v1,v2,v3,v4] (.node [v301,v0,v1,v2,v3,v4] (.node [v292,v0,v295,v2,v3,v4] (.node [v292,v0,v1,v2,v3,v10] .nil .nil) (.node [v292,v0,v302,v2,v3,v4] .nil .nil)) (.node [v303,v0,v1,v2,v3,v4] (.node [v304,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v305,v0,v1,v2,v3,v4] (.node [v306,v0,v1,v2,v3,v4] (.node [v307,v0,v1,v2,v3,v4] .nil .nil) (.node [v308,v0,v1,v309,v3,v4] .nil .nil)) (.node [v299,v310,v0,v1,v3,v4] (.node [v299,v311,v0,v1,v3,v4] .nil .nil) .nil))) (.node [v312,v0,v1,v2,v3,v4] (.node [v299,v0,v1,v313,v3,v4] (.node [v299,v0,v1,v2,v3,v10] (.node [v299,v94,v0,v1,v3,v4] .nil .nil) (.node [v299,v0,v1,v309,v3,v4] .nil .nil)) (.node [v314,v0,v1,v2,v3,v4] (.node [v315,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v316,v0,v1,v2,v3,v193] (.node [v317,v0,v1,v2,v3,v4] (.node [v318,v0,v1,v2,v3,v4] .nil .nil) (.node [v319,v0,v1,v2,v3,v4] .nil .nil)) (.node [v320,v0,v1,v2,v3,v4] (.node [v320,v0,v1,v2,v108,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrl : everyKey (rowOK 4 tree_4) tree_5llllrl = true := by decide +kernel
def tree_5llllrr : BinaryTree (List W) := (.node [v21,v321,v0,v1,v2,v4] (.node [v21,v81,v0,v1,v2,v3] (.node [v21,v322,v323,v0,v1,v3] (.node [v21,v324,v136,v1,v2,v3] (.node [v325,v0,v1,v2,v3,v4] .nil .nil) (.node [v21,v326,v327,v0,v2,v3] .nil .nil)) (.node [v21,v48,v0,v1,v2,v3] (.node [v21,v45,v265,v0,v1,v2] .nil .nil) .nil)) (.node [v21,v328,v0,v1,v2,v4] (.node [v21,v59,v60,v0,v2,v4] (.node [v21,v53,v55,v1,v2,v4] .nil .nil) (.node [v21,v57,v58,v0,v1,v4] .nil .nil)) (.node [v21,v329,v0,v1,v2,v4] (.node [v21,v56,v0,v1,v2,v4] .nil .nil) .nil))) (.node [v21,v143,v144,v0,v3,v4] (.node [v21,v49,v0,v1,v2,v4] (.node [v21,v62,v0,v1,v2,v4] (.node [v21,v63,v0,v1,v2,v4] .nil .nil) (.node [v21,v264,v0,v1,v2,v4] .nil .nil)) (.node [v21,v66,v0,v1,v2,v3] (.node [v21,v66,v0,v1,v2,v72] .nil .nil) .nil)) (.node [v21,v83,v0,v1,v3,v4] (.node [v21,v93,v0,v1,v2,v4] (.node [v21,v85,v2,v3,v4,v86] .nil .nil) (.node [v21,v91,v92,v1,v3,v4] .nil .nil)) (.node [v21,v106,v1,v3,v4,v107] (.node [v21,v71,v0,v1,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrr : everyKey (rowOK 4 tree_4) tree_5llllrr = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := .node [v325,v0,v1,v2,v87,v4] tree_5llllrl tree_5llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by
  change (_ && everyKey _ tree_5llllrl && everyKey _ tree_5llllrr) = true
  rw [ok_tree_5llllrl, ok_tree_5llllrr]
  decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v292,v118,v0,v2,v3,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrll : BinaryTree (List W) := (.node [v21,v0,v1,v182,v3,v4] (.node [v21,v0,v161,v162,v3,v4] (.node [v21,v52,v1,v2,v149,v4] (.node [v21,v115,v0,v2,v3,v4] (.node [v21,v112,v113,v2,v3,v4] .nil .nil) (.node [v21,v68,v0,v2,v3,v4] .nil .nil)) (.node [v21,v138,v1,v2,v3,v330] (.node [v21,v152,v0,v1,v2,v4] .nil .nil) (.node [v21,v6,v1,v2,v3,v4] .nil .nil))) (.node [v21,v0,v110,v2,v3,v4] (.node [v21,v0,v159,v2,v3,v4] (.node [v21,v0,v169,v2,v170,v4] .nil .nil) (.node [v21,v0,v331,v2,v3,v332] .nil .nil)) (.node [v21,v0,v1,v183,v184,v4] (.node [v21,v0,v14,v2,v3,v4] .nil .nil) .nil))) (.node [v21,v0,v1,v2,v333,v4] (.node [v21,v0,v1,v2,v158,v65] (.node [v21,v0,v1,v89,v3,v4] (.node [v21,v0,v1,v334,v3,v335] .nil .nil) (.node [v21,v0,v1,v7,v3,v4] .nil .nil)) (.node [v21,v0,v1,v2,v72,v10] (.node [v21,v0,v1,v2,v72,v4] .nil .nil) .nil)) (.node [v21,v0,v1,v2,v336,v4] (.node [v21,v0,v1,v2,v337,v4] (.node [v21,v0,v1,v2,v338,v4] .nil .nil) (.node [v21,v0,v1,v2,v146,v4] .nil .nil)) (.node [v21,v0,v1,v2,v339,v4] (.node [v21,v0,v1,v2,v340,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrll : everyKey (rowOK 4 tree_4) tree_5lllrll = true := by decide +kernel
def tree_5lllrlr : BinaryTree (List W) := (.node [v21,v0,v1,v229,v3,v4] (.node [v21,v0,v1,v2,v341,v4] (.node [v21,v0,v1,v2,v3,v88] (.node [v21,v0,v1,v2,v87,v4] (.node [v21,v0,v1,v2,v108,v4] .nil .nil) (.node [v21,v0,v1,v2,v3,v109] .nil .nil)) (.node [v21,v0,v1,v2,v3,v10] (.node [v21,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v21,v0,v1,v2,v218,v4] (.node [v21,v0,v1,v2,v342,v4] (.node [v21,v0,v1,v2,v343,v4] .nil .nil) (.node [v21,v0,v1,v2,v344,v4] .nil .nil)) (.node [v21,v0,v1,v2,v101,v4] (.node [v21,v0,v1,v2,v124,v4] .nil .nil) .nil))) (.node [v345,v0,v1,v2,v3,v4] (.node [v346,v0,v1,v2,v3,v4] (.node [v21,v79,v1,v2,v3,v4] (.node [v21,v0,v2,v233,v3,v4] .nil .nil) (.node [v347,v0,v1,v2,v3,v4] .nil .nil)) (.node [v348,v0,v1,v2,v3,v4] (.node [v349,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v350,v0,v1,v2,v3,v4] (.node [v351,v0,v1,v2,v3,v4] (.node [v352,v0,v1,v2,v3,v4] .nil .nil) (.node [v353,v0,v1,v2,v3,v4] .nil .nil)) (.node [v354,v0,v1,v2,v3,v4] (.node [v355,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlr : everyKey (rowOK 4 tree_4) tree_5lllrlr = true := by decide +kernel
def tree_5lllrl : BinaryTree (List W) := .node [v21,v0,v1,v2,v8,v4] tree_5lllrll tree_5lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by
  change (_ && everyKey _ tree_5lllrll && everyKey _ tree_5lllrlr) = true
  rw [ok_tree_5lllrll, ok_tree_5lllrlr]
  decide +kernel
def tree_5lllrrl : BinaryTree (List W) := (.node [v356,v0,v1,v2,v124,v4] (.node [v357,v0,v1,v2,v3,v4] (.node [v358,v0,v1,v2,v3,v4] (.node [v359,v0,v1,v2,v3,v4] (.node [v360,v0,v1,v2,v218,v4] .nil .nil) (.node [v361,v0,v1,v2,v3,v4] .nil .nil)) (.node [v362,v0,v1,v2,v3,v4] (.node [v363,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v364,v0,v1,v2,v3,v4] (.node [v20,v52,v1,v2,v149,v4] (.node [v365,v0,v1,v2,v3,v4] .nil .nil) (.node [v20,v0,v1,v2,v3,v4] .nil .nil)) (.node [v356,v0,v1,v2,v3,v4] (.node [v366,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v41,v0,v1,v2,v3,v4] (.node [v367,v0,v1,v2,v3,v4] (.node [v42,v0,v1,v2,v3,v4] (.node [v42,v0,v169,v2,v170,v4] .nil .nil) (.node [v368,v0,v1,v2,v3,v4] .nil .nil)) (.node [v41,v0,v1,v183,v184,v4] (.node [v367,v0,v1,v2,v101,v4] .nil .nil) .nil)) (.node [v369,v0,v1,v2,v3,v193] (.node [v369,v54,v0,v1,v2,v3] (.node [v369,v38,v0,v1,v2,v3] .nil .nil) (.node [v369,v0,v1,v2,v67,v3] .nil .nil)) (.node [v369,v0,v1,v2,v3,v10] (.node [v369,v0,v1,v2,v3,v75] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrl : everyKey (rowOK 4 tree_4) tree_5lllrrl = true := by decide +kernel
def tree_5lllrrr : BinaryTree (List W) := (.node [v43,v0,v1,v2,v87,v4] (.node [v40,v0,v1,v2,v3,v109] (.node [v40,v115,v0,v2,v3,v4] (.node [v40,v63,v0,v1,v2,v4] (.node [v40,v48,v0,v1,v2,v3] .nil .nil) (.node [v40,v106,v1,v3,v4,v107] .nil .nil)) (.node [v40,v0,v1,v2,v108,v4] (.node [v40,v0,v110,v2,v3,v4] .nil .nil) .nil)) (.node [v43,v85,v2,v3,v4,v86] (.node [v43,v81,v0,v1,v2,v3] (.node [v40,v0,v1,v2,v3,v4] .nil .nil) (.node [v43,v62,v0,v1,v2,v4] .nil .nil)) (.node [v43,v0,v1,v89,v3,v4] (.node [v43,v83,v0,v1,v3,v4] .nil .nil) .nil))) (.node [v39,v6,v1,v2,v3,v4] (.node [v370,v0,v1,v2,v3,v4] (.node [v43,v0,v1,v2,v3,v4] (.node [v43,v0,v1,v2,v3,v88] .nil .nil) (.node [v371,v0,v1,v2,v3,v4] .nil .nil)) (.node [v39,v68,v0,v2,v3,v4] (.node [v39,v71,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v39,v0,v1,v2,v3,v4] (.node [v39,v0,v1,v7,v3,v4] (.node [v39,v0,v14,v2,v3,v4] .nil .nil) (.node [v39,v0,v1,v2,v158,v65] .nil .nil)) (.node [v372,v0,v1,v2,v3,v4] (.node [v39,v79,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrr : everyKey (rowOK 4 tree_4) tree_5lllrrr = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := .node [v373,v0,v1,v2,v3,v4] tree_5lllrrl tree_5lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by
  change (_ && everyKey _ tree_5lllrrl && everyKey _ tree_5lllrrr) = true
  rw [ok_tree_5lllrrl, ok_tree_5lllrrr]
  decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v360,v0,v1,v2,v3,v4] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v21,v114,v0,v1,v2,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrlll : BinaryTree (List W) := (.node [v324,v236,v136,v1,v2,v3] (.node [v374,v375,v1,v2,v3,v4] (.node [v376,v0,v1,v2,v3,v4] (.node [v377,v0,v1,v2,v3,v4] (.node [v378,v0,v1,v2,v3,v4] .nil .nil) (.node [v379,v0,v1,v2,v3,v4] .nil .nil)) (.node [v380,v0,v1,v381,v3,v4] (.node [v382,v0,v1,v2,v3,v4] .nil .nil) (.node [v383,v0,v384,v2,v3,v4] .nil .nil))) (.node [v324,v38,v136,v1,v2,v3] (.node [v385,v0,v1,v2,v3,v4] (.node [v386,v0,v1,v2,v3,v4] .nil .nil) (.node [v387,v388,v1,v2,v3,v4] .nil .nil)) (.node [v324,v0,v1,v2,v3,v10] (.node [v324,v152,v136,v1,v2,v5] .nil .nil) .nil))) (.node [v324,v136,v1,v2,v218,v5] (.node [v324,v136,v1,v2,v3,v5] (.node [v324,v389,v1,v2,v3,v5] (.node [v324,v390,v1,v2,v3,v5] .nil .nil) (.node [v324,v136,v1,v2,v72,v3] .nil .nil)) (.node [v324,v136,v1,v2,v3,v73] (.node [v324,v136,v1,v2,v3,v243] .nil .nil) .nil)) (.node [v326,v327,v0,v121,v2,v3] (.node [v391,v0,v392,v2,v3,v4] (.node [v324,v37,v1,v2,v3,v5] .nil .nil) (.node [v326,v38,v327,v0,v2,v3] .nil .nil)) (.node [v326,v327,v0,v2,v3,v5] (.node [v326,v327,v0,v2,v72,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlll : everyKey (rowOK 4 tree_4) tree_5llrlll = true := by decide +kernel
def tree_5llrllr : BinaryTree (List W) := (.node [v322,v0,v1,v2,v3,v10] (.node [v322,v38,v323,v0,v1,v3] (.node [v326,v0,v393,v2,v3,v5] (.node [v326,v35,v0,v2,v3,v5] (.node [v326,v327,v0,v2,v3,v73] .nil .nil) (.node [v326,v0,v1,v2,v3,v10] .nil .nil)) (.node [v394,v0,v1,v395,v3,v4] (.node [v396,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v322,v323,v0,v1,v3,v82] (.node [v322,v323,v0,v1,v72,v3] (.node [v322,v323,v0,v1,v97,v3] .nil .nil) (.node [v322,v323,v0,v1,v3,v5] .nil .nil)) (.node [v322,v36,v0,v1,v3,v5] (.node [v322,v323,v0,v1,v3,v73] .nil .nil) .nil))) (.node [v44,v52,v0,v1,v2,v4] (.node [v44,v45,v265,v0,v1,v2] (.node [v397,v0,v1,v2,v3,v4] (.node [v322,v0,v1,v398,v3,v5] .nil .nil) (.node [v399,v0,v1,v2,v3,v73] .nil .nil)) (.node [v44,v66,v0,v1,v2,v3] (.node [v44,v53,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v44,v0,v1,v2,v217,v4] (.node [v44,v0,v1,v2,v3,v4] (.node [v44,v0,v1,v2,v189,v4] .nil .nil) (.node [v44,v0,v1,v2,v3,v10] .nil .nil)) (.node [v400,v0,v1,v2,v3,v4] (.node [v401,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllr : everyKey (rowOK 4 tree_4) tree_5llrllr = true := by decide +kernel
def tree_5llrll : BinaryTree (List W) := .node [v326,v327,v0,v2,v3,v117] tree_5llrlll tree_5llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by
  change (_ && everyKey _ tree_5llrlll && everyKey _ tree_5llrllr) = true
  rw [ok_tree_5llrlll, ok_tree_5llrllr]
  decide +kernel
def tree_5llrlrl : BinaryTree (List W) := (.node [v38,v59,v60,v0,v2,v4] (.node [v402,v0,v1,v2,v3,v4] (.node [v403,v48,v0,v1,v2,v3] (.node [v404,v0,v1,v2,v3,v4] (.node [v405,v0,v1,v2,v3,v4] .nil .nil) (.node [v406,v0,v1,v2,v3,v4] .nil .nil)) (.node [v402,v81,v0,v1,v2,v3] (.node [v403,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v38,v54,v0,v1,v2,v3] (.node [v38,v48,v0,v1,v2,v3] (.node [v38,v45,v265,v0,v1,v2] .nil .nil) (.node [v38,v81,v0,v1,v2,v3] .nil .nil)) (.node [v38,v407,v0,v1,v2,v4] (.node [v38,v53,v55,v1,v2,v4] .nil .nil) .nil))) (.node [v38,v85,v2,v3,v4,v86] (.node [v38,v62,v0,v1,v2,v4] (.node [v38,v56,v0,v1,v2,v4] (.node [v38,v57,v58,v0,v1,v4] .nil .nil) (.node [v38,v63,v0,v1,v2,v4] .nil .nil)) (.node [v38,v143,v144,v0,v3,v4] (.node [v38,v66,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v38,v83,v0,v1,v3,v4] (.node [v38,v408,v0,v1,v2,v3] (.node [v38,v93,v0,v1,v2,v4] .nil .nil) (.node [v38,v91,v92,v1,v3,v4] .nil .nil)) (.node [v38,v106,v1,v3,v4,v107] (.node [v38,v71,v0,v1,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrl : everyKey (rowOK 4 tree_4) tree_5llrlrl = true := by decide +kernel
def tree_5llrlrr : BinaryTree (List W) := (.node [v38,v0,v169,v2,v170,v4] (.node [v38,v152,v0,v1,v2,v4] (.node [v38,v68,v0,v2,v3,v4] (.node [v38,v112,v113,v2,v3,v4] (.node [v38,v409,v0,v1,v2,v3] .nil .nil) (.node [v38,v115,v0,v2,v3,v4] .nil .nil)) (.node [v38,v410,v0,v1,v2,v4] (.node [v38,v52,v1,v2,v149,v4] .nil .nil) .nil)) (.node [v38,v164,v1,v2,v3,v4] (.node [v38,v411,v0,v1,v2,v3] (.node [v38,v138,v1,v2,v3,v330] .nil .nil) (.node [v38,v6,v1,v2,v3,v4] .nil .nil)) (.node [v38,v0,v161,v162,v3,v4] (.node [v38,v0,v412,v1,v2,v3] .nil .nil) .nil))) (.node [v38,v0,v14,v2,v3,v4] (.node [v38,v0,v413,v2,v3,v4] (.node [v38,v0,v331,v2,v3,v332] (.node [v38,v0,v159,v2,v3,v4] .nil .nil) (.node [v38,v0,v414,v1,v2,v3] .nil .nil)) (.node [v38,v0,v110,v2,v3,v4] (.node [v38,v0,v415,v2,v3,v4] .nil .nil) .nil)) (.node [v38,v0,v1,v334,v3,v335] (.node [v38,v0,v1,v183,v184,v4] (.node [v38,v0,v176,v2,v3,v4] .nil .nil) (.node [v38,v0,v1,v182,v3,v4] .nil .nil)) (.node [v38,v0,v1,v416,v3,v4] (.node [v38,v0,v1,v417,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrr : everyKey (rowOK 4 tree_4) tree_5llrlrr = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := .node [v38,v114,v0,v1,v2,v4] tree_5llrlrl tree_5llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by
  change (_ && everyKey _ tree_5llrlrl && everyKey _ tree_5llrlrr) = true
  rw [ok_tree_5llrlrl, ok_tree_5llrlrr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v418,v0,v1,v2,v3,v4] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrll : BinaryTree (List W) := (.node [v38,v0,v1,v2,v3,v419] (.node [v38,v0,v1,v2,v87,v4] (.node [v38,v0,v1,v2,v158,v65] (.node [v38,v0,v1,v7,v3,v4] (.node [v38,v0,v1,v89,v3,v4] .nil .nil) (.node [v38,v0,v1,v178,v3,v4] .nil .nil)) (.node [v38,v0,v1,v2,v146,v4] (.node [v38,v0,v1,v2,v420,v3] .nil .nil) (.node [v38,v0,v1,v2,v108,v4] .nil .nil))) (.node [v38,v0,v1,v2,v3,v421] (.node [v38,v0,v1,v2,v3,v88] (.node [v38,v0,v1,v2,v3,v109] .nil .nil) (.node [v38,v0,v1,v2,v3,v4] .nil .nil)) (.node [v38,v0,v1,v2,v3,v422] (.node [v38,v0,v1,v2,v3,v423] .nil .nil) .nil))) (.node [v38,v0,v1,v2,v124,v4] (.node [v38,v0,v1,v2,v3,v10] (.node [v38,v0,v1,v2,v3,v424] (.node [v38,v0,v1,v2,v3,v425] .nil .nil) (.node [v38,v0,v1,v2,v3,v426] .nil .nil)) (.node [v38,v0,v1,v2,v218,v4] (.node [v38,v0,v1,v2,v3,v73] .nil .nil) .nil)) (.node [v38,v0,v1,v427,v3,v4] (.node [v38,v0,v1,v225,v3,v4] (.node [v38,v0,v1,v2,v101,v4] .nil .nil) (.node [v38,v0,v1,v428,v3,v4] .nil .nil)) (.node [v38,v0,v231,v2,v3,v4] (.node [v38,v0,v1,v229,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrll : everyKey (rowOK 4 tree_4) tree_5llrrll = true := by decide +kernel
def tree_5llrrlr : BinaryTree (List W) := (.node [v429,v0,v1,v2,v3,v4] (.node [v430,v0,v1,v2,v3,v4] (.node [v38,v79,v1,v2,v3,v4] (.node [v38,v0,v2,v233,v3,v4] (.node [v38,v0,v431,v2,v3,v4] .nil .nil) (.node [v38,v226,v1,v2,v3,v4] .nil .nil)) (.node [v432,v0,v1,v2,v3,v4] (.node [v433,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v434,v0,v1,v2,v3,v4] (.node [v435,v0,v1,v2,v3,v4] (.node [v435,v0,v1,v2,v3,v88] .nil .nil) (.node [v434,v0,v1,v2,v3,v109] .nil .nil)) (.node [v436,v0,v1,v2,v3,v4] (.node [v437,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v45,v265,v0,v1,v2,v74] (.node [v45,v265,v0,v1,v2,v72] (.node [v438,v0,v1,v2,v3,v4] (.node [v439,v0,v1,v2,v3,v73] .nil .nil) (.node [v440,v0,v1,v2,v3,v73] .nil .nil)) (.node [v45,v265,v0,v1,v2,v5] (.node [v45,v265,v0,v1,v2,v67] .nil .nil) .nil)) (.node [v45,v0,v1,v441,v2,v5] (.node [v45,v22,v0,v1,v2,v5] (.node [v45,v265,v0,v1,v2,v73] .nil .nil) (.node [v45,v0,v442,v1,v2,v5] .nil .nil)) (.node [v45,v0,v1,v2,v189,v4] (.node [v45,v0,v1,v2,v443,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrlr : everyKey (rowOK 4 tree_4) tree_5llrrlr = true := by decide +kernel
def tree_5llrrl : BinaryTree (List W) := .node [v38,v0,v444,v2,v3,v4] tree_5llrrll tree_5llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by
  change (_ && everyKey _ tree_5llrrll && everyKey _ tree_5llrrlr) = true
  rw [ok_tree_5llrrll, ok_tree_5llrrlr]
  decide +kernel
def tree_5llrrrl : BinaryTree (List W) := (.node [v81,v62,v0,v1,v2,v5] (.node [v48,v115,v0,v2,v3,v5] (.node [v445,v0,v1,v2,v3,v5] (.node [v45,v0,v1,v2,v3,v10] (.node [v45,v0,v1,v2,v3,v193] .nil .nil) (.node [v446,v0,v1,v2,v3,v73] .nil .nil)) (.node [v48,v106,v1,v3,v5,v107] (.node [v48,v63,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v48,v0,v1,v2,v3,v240] (.node [v48,v0,v1,v2,v72,v3] (.node [v48,v0,v110,v2,v3,v5] .nil .nil) (.node [v48,v0,v1,v2,v108,v5] .nil .nil)) (.node [v48,v0,v1,v2,v3,v73] (.node [v48,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v81,v0,v1,v2,v3,v5] (.node [v81,v0,v1,v2,v72,v3] (.node [v81,v83,v0,v1,v3,v5] (.node [v81,v85,v2,v3,v5,v86] .nil .nil) (.node [v81,v0,v1,v89,v3,v5] .nil .nil)) (.node [v81,v0,v1,v2,v3,v255] (.node [v81,v0,v1,v2,v87,v5] .nil .nil) .nil)) (.node [v447,v0,v1,v2,v3,v73] (.node [v448,v0,v1,v2,v3,v5] (.node [v81,v0,v1,v2,v3,v73] .nil .nil) (.node [v449,v0,v1,v2,v3,v5] .nil .nil)) (.node [v450,v0,v1,v2,v3,v5] (.node [v451,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrl : everyKey (rowOK 4 tree_4) tree_5llrrrl = true := by decide +kernel
def tree_5llrrrr : BinaryTree (List W) := (.node [v53,v0,v1,v2,v72,v4] (.node [v452,v0,v1,v2,v3,v4] (.node [v54,v0,v1,v2,v3,v4] (.node [v54,v0,v1,v2,v3] (.node [v453,v0,v1,v2,v72,v4] .nil .nil) (.node [v54,v0,v1,v2,v3,v454] .nil .nil)) (.node [v54,v0,v1,v2,v3,v73] (.node [v54,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v53,v52,v1,v2,v72,v4] (.node [v455,v0,v1,v2,v3,v4] (.node [v456,v0,v1,v2,v3,v4] .nil .nil) (.node [v53,v66,v0,v1,v2,v72] .nil .nil)) (.node [v53,v0,v1,v7,v4,v5] (.node [v53,v0,v14,v2,v4,v5] .nil .nil) .nil))) (.node [v53,v0,v1,v2,v140,v4] (.node [v53,v0,v1,v2,v100,v4] (.node [v53,v0,v1,v2,v8,v4] (.node [v53,v0,v1,v2,v72,v10] .nil .nil) (.node [v53,v0,v1,v2,v3,v10] .nil .nil)) (.node [v53,v0,v1,v2,v245,v4] (.node [v53,v0,v1,v2,v123,v4] .nil .nil) .nil)) (.node [v53,v0,v1,v2,v10] (.node [v53,v0,v1,v2,v4,v10] (.node [v53,v0,v1,v2,v4,v75] .nil .nil) (.node [v53,v0,v1,v2,v5,v10] .nil .nil)) (.node [v53,v457,v1,v2,v4,v5] (.node [v53,v0,v1,v2,v73,v65] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrr : everyKey (rowOK 4 tree_4) tree_5llrrrr = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := .node [v458,v0,v1,v2,v3,v5] tree_5llrrrl tree_5llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by
  change (_ && everyKey _ tree_5llrrrl && everyKey _ tree_5llrrrr) = true
  rw [ok_tree_5llrrrl, ok_tree_5llrrrr]
  decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v45,v0,v1,v2,v8,v4] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v38,v0,v1,v459,v3,v4] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v460,v0,v1,v2,v3,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrllll : BinaryTree (List W) := (.node [v461,v0,v1,v2,v3,v4] (.node [v53,v16,v1,v2,v4,v5] (.node [v53,v55,v1,v2,v4,v5] (.node [v53,v55,v1,v2,v72,v4] (.node [v53,v462,v1,v2,v4,v5] .nil .nil) (.node [v53,v55,v1,v2,v246,v4] .nil .nil)) (.node [v53,v55,v1,v2,v4,v73] (.node [v53,v55,v1,v2,v4,v241] .nil .nil) (.node [v53,v79,v1,v2,v4,v5] .nil .nil))) (.node [v51,v0,v1,v2,v3,v10] (.node [v463,v0,v1,v2,v4,v5] (.node [v407,v0,v1,v2,v4,v5] .nil .nil) (.node [v51,v52,v1,v2,v72,v4] .nil .nil)) (.node [v51,v289,v1,v2,v3,v4] (.node [v51,v464,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v59,v60,v0,v2,v4,v73] (.node [v59,v60,v0,v2,v123,v4] (.node [v465,v0,v1,v2,v3,v4] (.node [v466,v0,v1,v2,v3,v4] .nil .nil) (.node [v59,v60,v0,v2,v72,v4] .nil .nil)) (.node [v59,v60,v0,v2,v4,v126] (.node [v59,v60,v0,v2,v4,v5] .nil .nil) .nil)) (.node [v467,v468,v0,v2,v3,v4] (.node [v59,v0,v1,v2,v3,v10] (.node [v59,v9,v0,v2,v4,v5] .nil .nil) (.node [v59,v0,v469,v2,v4,v5] .nil .nil)) (.node [v467,v0,v1,v2,v3,v10] (.node [v467,v293,v0,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllll : everyKey (rowOK 4 tree_4) tree_5lrllll = true := by decide +kernel
def tree_5lrlllr : BinaryTree (List W) := (.node [v470,v0,v1,v2,v3,v4] (.node [v57,v58,v0,v1,v4,v73] (.node [v57,v58,v0,v1,v100,v4] (.node [v471,v0,v1,v2,v3,v4] (.node [v472,v0,v1,v2,v3,v4] .nil .nil) (.node [v57,v58,v0,v1,v72,v4] .nil .nil)) (.node [v57,v58,v0,v1,v4,v103] (.node [v57,v58,v0,v1,v4,v5] .nil .nil) .nil)) (.node [v473,v474,v0,v1,v3,v4] (.node [v57,v0,v1,v2,v3,v10] (.node [v57,v11,v0,v1,v4,v5] .nil .nil) (.node [v57,v0,v1,v475,v4,v5] .nil .nil)) (.node [v473,v0,v1,v2,v3,v10] (.node [v473,v311,v0,v1,v3,v4] .nil .nil) .nil))) (.node [v328,v0,v1,v2,v4,v241] (.node [v328,v49,v0,v1,v2,v4] (.node [v476,v0,v1,v2,v3,v4] (.node [v477,v0,v1,v2,v3,v4] .nil .nil) (.node [v478,v0,v1,v2,v3,v73] .nil .nil)) (.node [v328,v0,v1,v2,v3,v10] (.node [v328,v0,v1,v2,v189,v4] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v72,v4] (.node [v479,v0,v1,v2,v4,v5] (.node [v480,v0,v1,v2,v4,v5] .nil .nil) (.node [v56,v481,v1,v2,v4,v482] .nil .nil)) (.node [v56,v0,v1,v2,v4,v241] (.node [v56,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllr : everyKey (rowOK 4 tree_4) tree_5lrlllr = true := by decide +kernel
def tree_5lrlll : BinaryTree (List W) := .node [v483,v0,v1,v2,v3,v4] tree_5lrllll tree_5lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by
  change (_ && everyKey _ tree_5lrllll && everyKey _ tree_5lrlllr) = true
  rw [ok_tree_5lrllll, ok_tree_5lrlllr]
  decide +kernel
def tree_5lrllrl : BinaryTree (List W) := (.node [v63,v0,v1,v2,v72,v4] (.node [v265,v0,v1,v2,v3,v73] (.node [v265,v0,v1,v2,v177,v3] (.node [v265,v0,v1,v2,v333,v5] (.node [v265,v22,v0,v1,v2,v5] .nil .nil) (.node [v265,v0,v1,v2,v8,v3] .nil .nil)) (.node [v265,v0,v1,v2,v3,v10] (.node [v265,v0,v1,v2,v3,v76] .nil .nil) .nil)) (.node [v63,v106,v1,v4,v5,v107] (.node [v50,v0,v1,v2,v72,v4] (.node [v265,v0,v1,v2,v73,v65] .nil .nil) (.node [v484,v0,v1,v2,v4,v5] .nil .nil)) (.node [v63,v0,v110,v2,v4,v5] (.node [v63,v115,v0,v2,v4,v5] .nil .nil) .nil))) (.node [v62,v85,v2,v4,v5,v86] (.node [v63,v0,v1,v2,v4,v5] (.node [v63,v0,v1,v2,v109,v5] (.node [v63,v0,v1,v2,v485,v4] .nil .nil) (.node [v63,v0,v1,v2,v4,v240] .nil .nil)) (.node [v63,v0,v1,v2,v4,v73] (.node [v63,v0,v1,v2,v4,v486] .nil .nil) .nil)) (.node [v62,v0,v1,v2,v487,v4] (.node [v62,v0,v1,v89,v4,v5] (.node [v62,v83,v0,v1,v4,v5] .nil .nil) (.node [v62,v0,v1,v2,v72,v4] .nil .nil)) (.node [v62,v0,v1,v2,v4,v255] (.node [v62,v0,v1,v2,v88,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrl : everyKey (rowOK 4 tree_4) tree_5lrllrl = true := by decide +kernel
def tree_5lrllrr : BinaryTree (List W) := (.node [v66,v52,v0,v1,v2,v72] (.node [v488,v0,v1,v2,v4,v5] (.node [v489,v0,v1,v2,v4,v5] (.node [v62,v0,v1,v2,v4,v73] (.node [v62,v0,v1,v2,v4,v490] .nil .nil) (.node [v264,v0,v1,v2,v73,v65] .nil .nil)) (.node [v491,v0,v1,v2,v4,v5] (.node [v489,v0,v1,v2,v4,v73] .nil .nil) .nil)) (.node [v49,v0,v1,v2,v4] (.node [v49,v0,v1,v2,v72,v4] (.node [v492,v0,v1,v2,v4,v5] .nil .nil) (.node [v49,v0,v1,v2,v3,v4] .nil .nil)) (.node [v49,v0,v1,v2,v4,v493] (.node [v49,v0,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v494,v0,v1,v2,v3,v4] (.node [v66,v0,v1,v2,v3,v5] (.node [v66,v0,v1,v2,v72,v493] (.node [v66,v0,v1,v2,v72,v3] .nil .nil) (.node [v66,v0,v1,v2,v67,v3] .nil .nil)) (.node [v66,v0,v1,v2,v3,v73] (.node [v66,v0,v1,v2,v3,v10] .nil .nil) .nil)) (.node [v69,v0,v1,v2,v3,v4] (.node [v495,v0,v1,v2,v3,v4] (.node [v496,v0,v1,v2,v3,v4] .nil .nil) (.node [v69,v0,v1,v2,v158,v65] .nil .nil)) (.node [v22,v0,v1,v2,v158,v5] (.node [v497,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrr : everyKey (rowOK 4 tree_4) tree_5lrllrr = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := .node [v62,v0,v1,v2,v4,v5] tree_5lrllrl tree_5lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by
  change (_ && everyKey _ tree_5lrllrl && everyKey _ tree_5lrllrr) = true
  rw [ok_tree_5lrllrl, ok_tree_5lrllrr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v56,v0,v1,v2,v4,v73] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrll : BinaryTree (List W) := (.node [v143,v144,v0,v3,v4,v73] (.node [v498,v0,v1,v2,v3,v4] (.node [v499,v0,v161,v3,v4,v5] (.node [v22,v0,v1,v2,v5] (.node [v22,v0,v1,v2,v4,v5] .nil .nil) (.node [v22,v0,v1,v2,v5,v65] .nil .nil)) (.node [v500,v0,v1,v2,v4,v5] (.node [v501,v0,v1,v2,v3,v4] .nil .nil) (.node [v502,v0,v1,v2,v3,v4] .nil .nil))) (.node [v143,v144,v0,v3,v4,v5] (.node [v143,v144,v0,v130,v3,v4] (.node [v143,v144,v0,v131,v3,v4] .nil .nil) (.node [v143,v144,v0,v72,v3,v4] .nil .nil)) (.node [v143,v144,v0,v3,v4,v134] (.node [v143,v144,v0,v3,v4,v135] .nil .nil) .nil))) (.node [v503,v293,v0,v2,v3,v4] (.node [v143,v0,v504,v3,v4,v5] (.node [v143,v15,v0,v3,v4,v5] (.node [v143,v505,v0,v3,v4,v5] .nil .nil) (.node [v143,v0,v1,v2,v3,v10] .nil .nil)) (.node [v143,v0,v233,v3,v4,v5] (.node [v143,v0,v89,v3,v4,v5] .nil .nil) .nil)) (.node [v85,v83,v3,v4,v5,v86] (.node [v506,v0,v1,v2,v3,v4] (.node [v507,v0,v1,v2,v3,v4] .nil .nil) (.node [v508,v0,v1,v2,v3,v4] .nil .nil)) (.node [v85,v0,v89,v3,v4,v5] (.node [v85,v0,v1,v2,v3,v10] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrll : everyKey (rowOK 4 tree_4) tree_5lrlrll = true := by decide +kernel
def tree_5lrlrlr : BinaryTree (List W) := (.node [v509,v289,v1,v2,v3,v4] (.node [v85,v2,v3,v4,v255,v86] (.node [v85,v2,v72,v3,v4,v86] (.node [v85,v2,v253,v3,v4,v86] (.node [v85,v89,v3,v4,v5,v86] .nil .nil) (.node [v85,v2,v18,v3,v4,v5] .nil .nil)) (.node [v85,v2,v3,v88,v5,v86] (.node [v85,v2,v87,v4,v5,v86] .nil .nil) .nil)) (.node [v85,v2,v3,v4,v73,v86] (.node [v85,v2,v3,v4,v5,v86] (.node [v85,v2,v3,v4,v5,v129] .nil .nil) (.node [v85,v2,v3,v4,v254,v86] .nil .nil)) (.node [v510,v144,v0,v3,v4,v5] (.node [v85,v229,v3,v4,v5,v86] .nil .nil) .nil))) (.node [v58,v11,v0,v1,v4,v5] (.node [v511,v0,v1,v2,v3,v4] (.node [v512,v0,v1,v2,v3,v4] (.node [v513,v293,v0,v2,v3,v4] .nil .nil) (.node [v514,v0,v1,v2,v3,v4] .nil .nil)) (.node [v474,v0,v1,v2,v3,v10] (.node [v515,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v58,v0,v1,v2,v73,v65] (.node [v58,v0,v1,v7,v4,v5] (.node [v58,v0,v1,v516,v4,v5] .nil .nil) (.node [v58,v0,v1,v2,v3,v10] .nil .nil)) (.node [v58,v0,v1,v101,v4,v5] (.node [v58,v0,v1,v517,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlr : everyKey (rowOK 4 tree_4) tree_5lrlrlr = true := by decide +kernel
def tree_5lrlrl : BinaryTree (List W) := .node [v85,v182,v3,v4,v5,v86] tree_5lrlrll tree_5lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by
  change (_ && everyKey _ tree_5lrlrll && everyKey _ tree_5lrlrlr) = true
  rw [ok_tree_5lrlrll, ok_tree_5lrlrlr]
  decide +kernel
def tree_5lrlrrl : BinaryTree (List W) := (.node [v323,v0,v1,v3,v518,v5] (.node [v93,v0,v1,v2,v72,v4] (.node [v519,v0,v1,v2,v4,v5] (.node [v520,v0,v1,v2,v3,v4] (.node [v520,v93,v0,v1,v2,v4] .nil .nil) (.node [v521,v0,v1,v2,v3,v4] .nil .nil)) (.node [v93,v0,v1,v334,v335,v5] (.node [v93,v98,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v522,v0,v1,v2,v4,v5] (.node [v93,v0,v1,v2,v4,v102] (.node [v93,v0,v1,v2,v4,v5] .nil .nil) (.node [v93,v0,v1,v2,v4,v73] .nil .nil)) (.node [v323,v0,v1,v2,v3,v10] (.node [v323,v36,v0,v1,v3,v5] .nil .nil) .nil))) (.node [v311,v0,v1,v2,v3,v10] (.node [v311,v523,v0,v1,v3,v4] (.node [v311,v94,v0,v1,v3,v4] (.node [v524,v0,v1,v2,v3,v4] .nil .nil) (.node [v311,v525,v0,v1,v3,v4] .nil .nil)) (.node [v311,v0,v1,v2,v146,v4] (.node [v311,v0,v1,v381,v3,v4] .nil .nil) .nil)) (.node [v91,v526,v1,v3,v4,v5] (.node [v91,v0,v110,v3,v4,v5] (.node [v26,v0,v1,v2,v3,v10] .nil .nil) (.node [v91,v0,v1,v2,v3,v10] .nil .nil)) (.node [v91,v92,v1,v3,v4,v5] (.node [v91,v92,v1,v72,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrl : everyKey (rowOK 4 tree_4) tree_5lrlrrl = true := by decide +kernel
def tree_5lrlrrr : BinaryTree (List W) := (.node [v71,v0,v1,v3,v4,v5] (.node [v83,v0,v1,v3,v4,v73] (.node [v83,v0,v1,v3,v88,v5] (.node [v83,v0,v1,v72,v3,v4] (.node [v91,v1,v19,v3,v4,v5] .nil .nil) (.node [v83,v0,v1,v87,v4,v5] .nil .nil)) (.node [v83,v0,v1,v3,v4,v5] (.node [v83,v0,v1,v3,v4,v255] .nil .nil) .nil)) (.node [v71,v0,v1,v158,v5,v65] (.node [v71,v6,v1,v3,v4,v5] (.node [v71,v68,v0,v3,v4,v5] .nil .nil) (.node [v71,v0,v14,v3,v4,v5] .nil .nil)) (.node [v71,v0,v1,v3,v4,v75] (.node [v71,v0,v1,v72,v3,v4] .nil .nil) .nil))) (.node [v527,v0,v1,v3,v4,v5] (.node [v528,v0,v1,v3,v4,v5] (.node [v71,v0,v1,v3,v73,v65] (.node [v71,v0,v1,v3,v4,v73] .nil .nil) (.node [v71,v79,v1,v3,v4,v5] .nil .nil)) (.node [v529,v0,v1,v3,v4,v5] (.node [v530,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v531,v0,v1,v3,v4,v5] (.node [v95,v0,v1,v3,v4,v5] (.node [v527,v0,v1,v3,v4,v73] .nil .nil) (.node [v95,v0,v1,v3,v4,v73] .nil .nil)) (.node [v94,v0,v1,v532,v3,v4] (.node [v533,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrr : everyKey (rowOK 4 tree_4) tree_5lrlrrr = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := .node [v91,v92,v1,v3,v4,v73] tree_5lrlrrl tree_5lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by
  change (_ && everyKey _ tree_5lrlrrl && everyKey _ tree_5lrlrrr) = true
  rw [ok_tree_5lrlrrl, ok_tree_5lrlrrr]
  decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v84,v0,v1,v2,v72,v4] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v22,v0,v1,v2,v3,v5] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrlll : BinaryTree (List W) := (.node [v98,v0,v1,v2,v101,v4] (.node [v36,v0,v1,v3,v4,v5] (.node [v534,v0,v1,v2,v3,v4] (.node [v94,v0,v1,v3,v4,v5] (.node [v94,v0,v1,v3,v4] .nil .nil) (.node [v94,v0,v1,v3,v4,v535] .nil .nil)) (.node [v36,v0,v1,v334,v3,v5] (.node [v536,v0,v1,v2,v3,v4] .nil .nil) (.node [v36,v0,v1,v2,v3,v5] .nil .nil))) (.node [v537,v0,v1,v2,v3,v4] (.node [v36,v0,v1,v3,v5] (.node [v36,v0,v1,v3,v335,v5] .nil .nil) (.node [v538,v0,v1,v2,v3,v4] .nil .nil)) (.node [v98,v0,v1,v2,v3,v4] (.node [v98,v0,v1,v334,v3,v335] .nil .nil) .nil))) (.node [v11,v0,v1,v4,v5] (.node [v11,v0,v1,v2,v4,v5] (.node [v539,v92,v1,v3,v4,v5] (.node [v540,v0,v1,v2,v3,v4] .nil .nil) (.node [v11,v0,v1,v183,v4,v5] .nil .nil)) (.node [v11,v0,v1,v184,v4,v5] (.node [v11,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v541,v0,v1,v2,v3,v4] (.node [v542,v0,v1,v2,v72,v3] (.node [v543,v0,v1,v2,v3,v73] .nil .nil) (.node [v542,v0,v1,v2,v3,v5] .nil .nil)) (.node [v544,v0,v1,v2,v3,v4] (.node [v545,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlll : everyKey (rowOK 4 tree_4) tree_5lrrlll = true := by decide +kernel
def tree_5lrrllr : BinaryTree (List W) := (.node [v106,v1,v19,v3,v4,v5] (.node [v546,v0,v1,v2,v3,v4] (.node [v144,v0,v229,v3,v4,v5] (.node [v144,v0,v1,v2,v3,v10] (.node [v144,v0,v110,v3,v4,v5] .nil .nil) (.node [v144,v0,v547,v3,v4,v5] .nil .nil)) (.node [v548,v0,v1,v2,v3,v4] (.node [v549,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v106,v159,v3,v4,v5,v107] (.node [v106,v0,v110,v3,v4,v5] (.node [v106,v115,v3,v4,v5,v107] .nil .nil) (.node [v106,v0,v1,v2,v3,v10] .nil .nil)) (.node [v106,v1,v249,v3,v4,v107] (.node [v106,v110,v3,v4,v5,v107] .nil .nil) .nil))) (.node [v106,v1,v3,v4,v251,v107] (.node [v106,v1,v3,v4,v240,v107] (.node [v106,v1,v108,v4,v5,v107] (.node [v106,v1,v72,v3,v4,v107] .nil .nil) (.node [v106,v1,v3,v109,v5,v107] .nil .nil)) (.node [v106,v1,v3,v4,v5,v107] (.node [v106,v1,v3,v4,v5,v129] .nil .nil) .nil)) (.node [v550,v0,v1,v2,v3,v4] (.node [v106,v233,v3,v4,v5,v107] (.node [v106,v1,v3,v4,v73,v107] .nil .nil) (.node [v551,v289,v1,v2,v3,v4] .nil .nil)) (.node [v552,v0,v1,v2,v3,v4] (.node [v553,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllr : everyKey (rowOK 4 tree_4) tree_5lrrllr = true := by decide +kernel
def tree_5lrrll : BinaryTree (List W) := .node [v144,v15,v0,v3,v4,v5] tree_5lrrlll tree_5lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by
  change (_ && everyKey _ tree_5lrrlll && everyKey _ tree_5lrrllr) = true
  rw [ok_tree_5lrrlll, ok_tree_5lrrllr]
  decide +kernel
def tree_5lrrlrl : BinaryTree (List W) := (.node [v114,v122,v0,v1,v2,v4] (.node [v60,v0,v2,v554,v4,v5] (.node [v60,v0,v14,v2,v4,v5] (.node [v60,v9,v0,v2,v4,v5] (.node [v468,v0,v1,v2,v3,v10] .nil .nil) (.node [v60,v0,v555,v2,v4,v5] .nil .nil)) (.node [v60,v0,v1,v2,v73,v65] (.node [v60,v0,v1,v2,v3,v10] .nil .nil) .nil)) (.node [v556,v0,v1,v2,v3,v4] (.node [v105,v0,v1,v2,v72,v4] (.node [v60,v0,v2,v124,v4,v5] .nil .nil) (.node [v556,v114,v0,v1,v2,v4] .nil .nil)) (.node [v557,v0,v1,v2,v4,v5] (.node [v558,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v327,v35,v0,v2,v3,v5] (.node [v114,v0,v1,v2,v4,v125] (.node [v114,v0,v1,v2,v72,v4] (.node [v114,v0,v331,v2,v332,v5] .nil .nil) (.node [v114,v0,v1,v2,v4,v5] .nil .nil)) (.node [v559,v0,v1,v2,v4,v5] (.node [v114,v0,v1,v2,v4,v73] .nil .nil) .nil)) (.node [v293,v118,v0,v2,v3,v4] (.node [v327,v0,v2,v3,v560,v5] (.node [v327,v0,v1,v2,v3,v10] .nil .nil) (.node [v561,v0,v1,v2,v3,v4] .nil .nil)) (.node [v293,v0,v1,v2,v146,v4] (.node [v293,v0,v384,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrl : everyKey (rowOK 4 tree_4) tree_5lrrlrl = true := by decide +kernel
def tree_5lrrlrr : BinaryTree (List W) := (.node [v115,v0,v2,v3,v4,v73] (.node [v112,v113,v2,v3,v4,v73] (.node [v112,v562,v2,v3,v4,v5] (.node [v112,v0,v1,v2,v3,v10] (.node [v28,v0,v1,v2,v3,v10] .nil .nil) (.node [v112,v0,v89,v3,v4,v5] .nil .nil)) (.node [v112,v113,v2,v3,v4,v5] (.node [v112,v113,v2,v72,v3,v4] .nil .nil) .nil)) (.node [v115,v0,v2,v3,v109,v5] (.node [v115,v0,v2,v72,v3,v4] (.node [v112,v2,v18,v3,v4,v5] .nil .nil) (.node [v115,v0,v2,v108,v4,v5] .nil .nil)) (.node [v115,v0,v2,v3,v4,v5] (.node [v115,v0,v2,v3,v4,v240] .nil .nil) .nil))) (.node [v68,v0,v2,v3,v4,v73] (.node [v68,v0,v2,v72,v3,v4] (.node [v68,v0,v7,v3,v4,v5] (.node [v68,v6,v2,v3,v4,v5] .nil .nil) (.node [v68,v0,v2,v158,v5,v65] .nil .nil)) (.node [v68,v0,v2,v3,v4,v5] (.node [v68,v0,v2,v3,v4,v75] .nil .nil) .nil)) (.node [v563,v0,v2,v3,v4,v5] (.node [v68,v79,v2,v3,v4,v5] (.node [v68,v0,v2,v3,v73,v65] .nil .nil) (.node [v564,v0,v2,v3,v4,v5] .nil .nil)) (.node [v565,v0,v2,v3,v4,v5] (.node [v566,v0,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrr : everyKey (rowOK 4 tree_4) tree_5lrrlrr = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := .node [v293,v0,v1,v2,v3,v10] tree_5lrrlrl tree_5lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by
  change (_ && everyKey _ tree_5lrrlrl && everyKey _ tree_5lrrlrr) = true
  rw [ok_tree_5lrrlrl, ok_tree_5lrrlrr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v567,v0,v1,v2,v3,v4] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrll : BinaryTree (List W) := (.node [v35,v0,v2,v3,v5] (.node [v118,v0,v2,v3,v4,v568] (.node [v118,v0,v569,v2,v3,v4] (.node [v119,v0,v2,v3,v4,v73] (.node [v119,v0,v2,v3,v4,v5] .nil .nil) (.node [v570,v0,v2,v3,v4,v5] .nil .nil)) (.node [v118,v0,v2,v3,v4] (.node [v118,v0,v1,v2,v3,v4] .nil .nil) (.node [v118,v0,v2,v3,v4,v5] .nil .nil))) (.node [v35,v0,v1,v2,v3,v5] (.node [v571,v0,v1,v2,v3,v4] (.node [v572,v0,v1,v2,v3,v4] .nil .nil) (.node [v35,v0,v331,v2,v3,v5] .nil .nil)) (.node [v35,v0,v2,v3,v332,v5] (.node [v35,v0,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v573,v0,v1,v2,v3,v4] (.node [v122,v0,v331,v2,v3,v332] (.node [v574,v0,v1,v2,v3,v4] (.node [v575,v0,v1,v2,v3,v4] .nil .nil) (.node [v576,v0,v1,v2,v3,v4] .nil .nil)) (.node [v122,v0,v1,v2,v124,v4] (.node [v122,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v9,v0,v2,v3,v4,v5] (.node [v9,v0,v169,v2,v4,v5] (.node [v577,v113,v2,v3,v4,v5] .nil .nil) (.node [v9,v0,v1,v2,v4,v5] .nil .nil)) (.node [v9,v0,v2,v4,v5] (.node [v9,v0,v2,v170,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrll : everyKey (rowOK 4 tree_4) tree_5lrrrll = true := by decide +kernel
def tree_5lrrrlr : BinaryTree (List W) := (.node [v578,v0,v1,v2,v3,v4] (.node [v15,v0,v162,v3,v4,v5] (.node [v15,v0,v161,v3,v4,v5] (.node [v579,v0,v1,v2,v3,v5] (.node [v579,v0,v1,v2,v72,v3] .nil .nil) (.node [v580,v0,v1,v2,v3,v4] .nil .nil)) (.node [v15,v0,v2,v3,v4,v5] (.node [v15,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v128,v2,v3,v4,v5,v86] (.node [v128,v0,v161,v3,v4,v5] (.node [v15,v0,v3,v4,v5] .nil .nil) (.node [v128,v1,v3,v4,v5,v107] .nil .nil)) (.node [v581,v0,v1,v3,v4,v5] (.node [v582,v0,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v52,v0,v1,v2,v72,v10] (.node [v52,v0,v14,v2,v4,v5] (.node [v583,v1,v2,v3,v257,v4] (.node [v583,v0,v1,v2,v3,v10] .nil .nil) (.node [v52,v138,v1,v2,v72,v4] .nil .nil)) (.node [v52,v0,v1,v2,v72,v4] (.node [v52,v0,v1,v7,v4,v5] .nil .nil) .nil)) (.node [v52,v0,v1,v2,v123,v4] (.node [v52,v0,v1,v2,v3,v10] (.node [v52,v0,v1,v2,v8,v4] .nil .nil) (.node [v52,v0,v1,v2,v100,v4] .nil .nil)) (.node [v52,v0,v1,v2,v4,v75] (.node [v52,v0,v1,v2,v245,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrlr : everyKey (rowOK 4 tree_4) tree_5lrrrlr = true := by decide +kernel
def tree_5lrrrl : BinaryTree (List W) := .node [v584,v0,v1,v2,v3,v73] tree_5lrrrll tree_5lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by
  change (_ && everyKey _ tree_5lrrrll && everyKey _ tree_5lrrrlr) = true
  rw [ok_tree_5lrrrll, ok_tree_5lrrrlr]
  decide +kernel
def tree_5lrrrrl : BinaryTree (List W) := (.node [v52,v1,v2,v585,v4,v5] (.node [v52,v16,v1,v2,v4,v5] (.node [v52,v586,v1,v2,v4,v5] (.node [v52,v0,v1,v2,v10] (.node [v52,v0,v1,v2,v5,v10] .nil .nil) (.node [v52,v0,v1,v2,v73,v65] .nil .nil)) (.node [v52,v79,v1,v2,v4,v5] (.node [v52,v136,v1,v2,v72,v4] .nil .nil) .nil)) (.node [v52,v1,v2,v245,v149,v4] (.node [v52,v1,v2,v72,v149,v4] (.node [v52,v1,v2,v72,v257,v4] .nil .nil) (.node [v52,v1,v2,v218,v4,v5] .nil .nil)) (.node [v52,v1,v2,v587,v4,v5] (.node [v52,v1,v2,v257,v4,v5] .nil .nil) .nil))) (.node [v588,v152,v0,v1,v2,v4] (.node [v151,v0,v1,v2,v72,v4] (.node [v52,v1,v2,v149,v4,v5] (.node [v52,v1,v2,v589,v4,v5] .nil .nil) (.node [v52,v1,v2,v149,v4,v73] .nil .nil)) (.node [v153,v0,v1,v2,v72,v4] (.node [v147,v0,v1,v2,v72,v4] .nil .nil) .nil)) (.node [v590,v0,v1,v2,v4,v5] (.node [v591,v0,v1,v2,v3,v4] (.node [v588,v0,v1,v2,v3,v4] .nil .nil) (.node [v410,v0,v1,v2,v4,v5] .nil .nil)) (.node [v152,v0,v236,v1,v2,v4] (.node [v592,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrrl = true := by decide +kernel
def tree_5lrrrrr : BinaryTree (List W) := (.node [v138,v238,v1,v2,v3,v330] (.node [v593,v0,v1,v2,v4,v5] (.node [v594,v0,v1,v2,v4,v5] (.node [v152,v0,v1,v2,v4,v243] (.node [v152,v0,v1,v2,v4,v5] .nil .nil) (.node [v152,v0,v1,v2,v4,v73] .nil .nil)) (.node [v595,v0,v1,v2,v4,v5] (.node [v596,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v597,v0,v1,v2,v3,v4] (.node [v598,v1,v2,v3,v4,v5] (.node [v599,v1,v2,v3,v4,v5] .nil .nil) (.node [v600,v1,v2,v3,v4,v5] .nil .nil)) (.node [v138,v37,v1,v2,v3,v5] (.node [v138,v0,v1,v2,v3,v10] .nil .nil) .nil))) (.node [v138,v1,v2,v3,v330,v73] (.node [v138,v1,v2,v3,v192,v5] (.node [v138,v1,v2,v3,v601,v5] (.node [v138,v1,v2,v72,v3,v330] .nil .nil) (.node [v138,v1,v2,v3,v602,v5] .nil .nil)) (.node [v138,v1,v2,v3,v330,v244] (.node [v138,v1,v2,v3,v330,v5] .nil .nil) .nil)) (.node [v481,v0,v1,v2,v3,v10] (.node [v603,v0,v1,v2,v3,v4] (.node [v375,v289,v1,v2,v3,v4] .nil .nil) (.node [v481,v0,v1,v2,v146,v4] .nil .nil)) (.node [v481,v61,v1,v2,v3,v4] (.node [v481,v388,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrrr = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := .node [v152,v0,v1,v2,v72,v4] tree_5lrrrrl tree_5lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by
  change (_ && everyKey _ tree_5lrrrrl && everyKey _ tree_5lrrrrr) = true
  rw [ok_tree_5lrrrrl, ok_tree_5lrrrrr]
  decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v52,v0,v1,v2,v4,v10] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v565,v0,v2,v3,v4,v73] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v94,v0,v1,v2,v3,v4] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v53,v604,v1,v2,v4,v5] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rlllll : BinaryTree (List W) := (.node [v6,v1,v7,v3,v4,v5] (.node [v605,v1,v2,v3,v4,v482] (.node [v481,v1,v2,v3,v4,v482] (.node [v481,v1,v2,v3,v4,v606] (.node [v481,v1,v2,v3,v257,v4] .nil .nil) (.node [v481,v1,v2,v3,v4,v607] .nil .nil)) (.node [v145,v1,v2,v3,v4,v482] (.node [v145,v0,v1,v2,v72,v4] .nil .nil) (.node [v608,v1,v2,v3,v4,v482] .nil .nil))) (.node [v155,v1,v2,v3,v4,v609] (.node [v137,v0,v1,v2,v3,v10] (.node [v610,v0,v1,v2,v72,v4] .nil .nil) (.node [v155,v1,v2,v3,v4,v482] .nil .nil)) (.node [v6,v14,v2,v3,v4,v5] (.node [v611,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v164,v1,v2,v3,v4,v5] (.node [v6,v1,v2,v3,v4,v5] (.node [v6,v1,v2,v72,v3,v4] (.node [v6,v1,v2,v158,v5,v65] .nil .nil) (.node [v6,v1,v2,v3,v4,v75] .nil .nil)) (.node [v6,v1,v2,v3,v73,v65] (.node [v6,v1,v2,v3,v4,v73] .nil .nil) .nil)) (.node [v612,v1,v2,v3,v4,v5] (.node [v613,v1,v2,v3,v4,v5] (.node [v614,v1,v2,v3,v4,v5] .nil .nil) (.node [v615,v1,v2,v3,v4,v5] .nil .nil)) (.node [v163,v1,v2,v3,v4,v73] (.node [v163,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllll : everyKey (rowOK 4 tree_4) tree_5rlllll = true := by decide +kernel
def tree_5rllllr : BinaryTree (List W) := (.node [v0,v616,v1,v2,v3,v4] (.node [v0,v617,v1,v2,v3,v4] (.node [v0,v618,v1,v2,v3,v4] (.node [v0,v619,v1,v2,v3,v4] (.node [v0,v620,v1,v2,v3,v4] .nil .nil) (.node [v0,v621,v1,v2,v3,v4] .nil .nil)) (.node [v0,v236,v1,v2,v218,v4] (.node [v0,v236,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v622,v1,v2,v72,v3] (.node [v0,v623,v1,v2,v3,v4] (.node [v0,v624,v1,v2,v3,v4] .nil .nil) (.node [v0,v625,v1,v2,v3,v73] .nil .nil)) (.node [v0,v626,v1,v2,v3,v4] (.node [v0,v622,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v0,v627,v1,v2,v3,v4] (.node [v0,v628,v1,v2,v3,v4] (.node [v0,v55,v1,v2,v3,v10] (.node [v0,v464,v1,v2,v3,v10] .nil .nil) (.node [v0,v629,v1,v2,v72,v4] .nil .nil)) (.node [v0,v136,v1,v2,v3,v10] (.node [v0,v630,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v92,v1,v2,v3,v10] (.node [v0,v61,v1,v2,v3,v4] (.node [v0,v289,v1,v2,v3,v10] .nil .nil) (.node [v0,v631,v162,v3,v4,v5] .nil .nil)) (.node [v0,v113,v1,v2,v3,v10] (.node [v0,v92,v233,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllr : everyKey (rowOK 4 tree_4) tree_5rllllr = true := by decide +kernel
def tree_5rllll : BinaryTree (List W) := .node [v0,v632,v1,v2,v3,v4] tree_5rlllll tree_5rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by
  change (_ && everyKey _ tree_5rlllll && everyKey _ tree_5rllllr) = true
  rw [ok_tree_5rlllll, ok_tree_5rllllr]
  decide +kernel
def tree_5rlllrl : BinaryTree (List W) := (.node [v0,v161,v162,v72,v3,v4] (.node [v0,v633,v1,v2,v3,v4] (.node [v0,v37,v1,v2,v3,v5] (.node [v0,v634,v1,v2,v3,v4] (.node [v0,v30,v1,v2,v3,v10] .nil .nil) (.node [v0,v635,v1,v2,v3,v4] .nil .nil)) (.node [v0,v636,v1,v2,v3,v4] (.node [v0,v637,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v161,v1,v2,v3,v10] (.node [v0,v638,v1,v2,v3,v4] (.node [v0,v238,v1,v2,v3,v4] .nil .nil) (.node [v0,v16,v1,v2,v4,v5] .nil .nil)) (.node [v0,v161,v233,v3,v4,v5] (.node [v0,v161,v229,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v160,v2,v3,v4,v5] (.node [v0,v165,v2,v72,v3,v4] (.node [v0,v161,v162,v3,v4,v73] (.node [v0,v161,v162,v3,v4,v5] .nil .nil) (.node [v0,v639,v1,v2,v3,v4] .nil .nil)) (.node [v0,v160,v2,v72,v3,v4] (.node [v0,v165,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v168,v1,v3,v4,v5] (.node [v0,v640,v2,v3,v4,v5] (.node [v0,v641,v2,v3,v4,v5] .nil .nil) (.node [v0,v168,v1,v72,v3,v4] .nil .nil)) (.node [v0,v167,v1,v3,v4,v5] (.node [v0,v167,v1,v72,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrl : everyKey (rowOK 4 tree_4) tree_5rlllrl = true := by decide +kernel
def tree_5rlllrr : BinaryTree (List W) := (.node [v0,v169,v2,v124,v4,v5] (.node [v0,v642,v1,v2,v3,v4] (.node [v0,v643,v1,v2,v3,v5] (.node [v0,v442,v1,v2,v3,v73] (.node [v0,v644,v1,v3,v4,v5] .nil .nil) (.node [v0,v643,v1,v2,v72,v3] .nil .nil)) (.node [v0,v645,v1,v2,v3,v4] (.node [v0,v646,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v169,v2,v72,v170,v4] (.node [v0,v647,v2,v3,v648,v4] (.node [v0,v647,v1,v2,v3,v10] .nil .nil) (.node [v0,v169,v1,v2,v3,v10] .nil .nil)) (.node [v0,v169,v2,v649,v4,v5] (.node [v0,v169,v2,v127,v170,v4] .nil .nil) .nil))) (.node [v0,v159,v2,v72,v3,v4] (.node [v0,v650,v1,v2,v3,v4] (.node [v0,v169,v2,v170,v4,v73] (.node [v0,v169,v2,v170,v4,v5] .nil .nil) (.node [v0,v651,v1,v2,v72,v4] .nil .nil)) (.node [v0,v159,v249,v2,v3,v4] (.node [v0,v652,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v653,v2,v3,v4,v5] (.node [v0,v159,v2,v3,v4,v251] (.node [v0,v159,v2,v3,v4,v5] .nil .nil) (.node [v0,v159,v2,v3,v4,v73] .nil .nil)) (.node [v0,v654,v2,v3,v4,v5] (.node [v0,v655,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrr : everyKey (rowOK 4 tree_4) tree_5rlllrr = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := .node [v0,v656,v1,v3,v4,v5] tree_5rlllrl tree_5rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by
  change (_ && everyKey _ tree_5rlllrl && everyKey _ tree_5rlllrr) = true
  rw [ok_tree_5rlllrl, ok_tree_5rlllrr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v0,v113,v229,v3,v4,v5] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrll : BinaryTree (List W) := (.node [v0,v569,v657,v2,v3,v4] (.node [v0,v658,v1,v2,v3,v4] (.node [v0,v331,v2,v3,v332,v5] (.node [v0,v331,v2,v3,v659,v5] (.node [v0,v331,v2,v72,v3,v332] .nil .nil) (.node [v0,v331,v2,v3,v660,v5] .nil .nil)) (.node [v0,v331,v2,v3,v332,v73] (.node [v0,v331,v2,v3,v332,v125] .nil .nil) (.node [v0,v331,v2,v124,v332,v5] .nil .nil))) (.node [v0,v415,v2,v3,v4,v5] (.node [v0,v661,v2,v3,v4,v5] (.node [v0,v413,v2,v3,v4,v5] .nil .nil) (.node [v0,v662,v2,v3,v4,v5] .nil .nil)) (.node [v0,v569,v392,v2,v3,v4] (.node [v0,v569,v1,v2,v3,v10] .nil .nil) .nil))) (.node [v0,v663,v1,v2,v3,v4] (.node [v0,v283,v2,v3,v4,v568] (.node [v0,v569,v2,v3,v4,v664] (.node [v0,v569,v2,v3,v648,v4] .nil .nil) (.node [v0,v569,v2,v3,v4,v568] .nil .nil)) (.node [v0,v665,v2,v3,v4,v568] (.node [v0,v666,v2,v3,v4,v568] .nil .nil) .nil)) (.node [v0,v667,v2,v3,v4,v668] (.node [v0,v171,v1,v2,v3,v10] (.node [v0,v669,v2,v3,v4,v5] .nil .nil) (.node [v0,v667,v2,v3,v4,v568] .nil .nil)) (.node [v0,v670,v2,v3,v4,v73] (.node [v0,v670,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrll : everyKey (rowOK 4 tree_4) tree_5rllrll = true := by decide +kernel
def tree_5rllrlr : BinaryTree (List W) := (.node [v0,v14,v2,v3,v4,v75] (.node [v0,v110,v162,v3,v4,v5] (.node [v0,v110,v2,v3,v4,v5] (.node [v0,v110,v2,v3,v109,v5] (.node [v0,v110,v2,v108,v4,v5] .nil .nil) (.node [v0,v110,v2,v3,v4,v240] .nil .nil)) (.node [v0,v110,v229,v3,v4,v5] (.node [v0,v110,v2,v3,v4,v73] .nil .nil) .nil)) (.node [v0,v14,v7,v3,v4,v5] (.node [v0,v671,v2,v3,v4,v5] (.node [v0,v672,v2,v3,v4,v5] .nil .nil) (.node [v0,v673,v2,v3,v4,v5] .nil .nil)) (.node [v0,v14,v2,v72,v3,v4] (.node [v0,v14,v2,v158,v5,v65] .nil .nil) .nil))) (.node [v0,v674,v2,v3,v4,v5] (.node [v0,v14,v2,v124,v4,v5] (.node [v0,v14,v2,v3,v4,v73] (.node [v0,v14,v2,v3,v4,v5] .nil .nil) (.node [v0,v14,v2,v3,v73,v65] .nil .nil)) (.node [v0,v176,v2,v3,v4,v5] (.node [v0,v14,v2,v170,v4,v5] .nil .nil) .nil)) (.node [v0,v675,v2,v3,v4,v5] (.node [v0,v676,v2,v3,v4,v5] (.node [v0,v677,v2,v3,v4,v5] .nil .nil) (.node [v0,v678,v2,v3,v4,v5] .nil .nil)) (.node [v0,v679,v2,v3,v4,v73] (.node [v0,v679,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlr : everyKey (rowOK 4 tree_4) tree_5rllrlr = true := by decide +kernel
def tree_5rllrl : BinaryTree (List W) := .node [v0,v110,v2,v72,v3,v4] tree_5rllrll tree_5rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by
  change (_ && everyKey _ tree_5rllrll && everyKey _ tree_5rllrlr) = true
  rw [ok_tree_5rllrll, ok_tree_5rllrlr]
  decide +kernel
def tree_5rllrrl : BinaryTree (List W) := (.node [v0,v1,v680,v2,v3,v4] (.node [v0,v1,v121,v2,v3,v4] (.node [v0,v1,v681,v2,v3,v4] (.node [v0,v682,v2,v3,v4,v5] (.node [v0,v683,v2,v3,v4,v5] .nil .nil) (.node [v0,v682,v2,v3,v4,v73] .nil .nil)) (.node [v0,v1,v684,v2,v3,v4] (.node [v0,v1,v685,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v686,v2,v72,v3] (.node [v0,v1,v687,v2,v3,v4] (.node [v0,v1,v688,v2,v3,v4] .nil .nil) (.node [v0,v1,v441,v2,v3,v73] .nil .nil)) (.node [v0,v1,v689,v2,v3,v4] (.node [v0,v1,v686,v2,v3,v5] .nil .nil) .nil))) (.node [v0,v1,v690,v2,v3,v4] (.node [v0,v1,v691,v2,v3,v4] (.node [v0,v1,v692,v2,v4,v5] (.node [v0,v1,v693,v2,v3,v4] .nil .nil) (.node [v0,v1,v694,v2,v4,v5] .nil .nil)) (.node [v0,v1,v695,v2,v3,v4] (.node [v0,v1,v696,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v697,v2,v3,v4] (.node [v0,v1,v698,v2,v3,v4] (.node [v0,v1,v249,v2,v3,v4] .nil .nil) (.node [v0,v1,v19,v3,v4,v5] .nil .nil)) (.node [v0,v1,v699,v2,v3,v4] (.node [v0,v1,v700,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrl : everyKey (rowOK 4 tree_4) tree_5rllrrl = true := by decide +kernel
def tree_5rllrrr : BinaryTree (List W) := (.node [v0,v1,v183,v104,v184,v4] (.node [v0,v1,v701,v2,v3,v4] (.node [v0,v1,v702,v2,v3,v4] (.node [v0,v1,v703,v2,v3,v4] (.node [v0,v1,v704,v2,v3,v4] .nil .nil) (.node [v0,v1,v705,v3,v4,v5] .nil .nil)) (.node [v0,v1,v706,v2,v3,v5] (.node [v0,v1,v707,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v708,v3,v709,v4] (.node [v0,v1,v710,v2,v3,v4] (.node [v0,v1,v711,v2,v3,v4] .nil .nil) (.node [v0,v1,v708,v2,v3,v10] .nil .nil)) (.node [v0,v1,v183,v72,v184,v4] (.node [v0,v1,v183,v2,v3,v10] .nil .nil) .nil))) (.node [v0,v1,v712,v2,v3,v4] (.node [v0,v1,v183,v184,v4,v73] (.node [v0,v1,v183,v101,v4,v5] (.node [v0,v1,v183,v713,v4,v5] .nil .nil) (.node [v0,v1,v183,v184,v4,v5] .nil .nil)) (.node [v0,v1,v714,v2,v3,v4] (.node [v0,v1,v715,v2,v72,v4] .nil .nil) .nil)) (.node [v0,v1,v182,v3,v4,v254] (.node [v0,v1,v182,v72,v3,v4] (.node [v0,v1,v182,v253,v3,v4] .nil .nil) (.node [v0,v1,v182,v3,v4,v5] .nil .nil)) (.node [v0,v1,v716,v3,v4,v5] (.node [v0,v1,v182,v3,v4,v73] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrr : everyKey (rowOK 4 tree_4) tree_5rllrrr = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := .node [v0,v1,v131,v2,v3,v4] tree_5rllrrl tree_5rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by
  change (_ && everyKey _ tree_5rllrrl && everyKey _ tree_5rllrrr) = true
  rw [ok_tree_5rllrrl, ok_tree_5rllrrr]
  decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v717,v2,v3,v4,v5] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v331,v1,v2,v3,v10] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrlll : BinaryTree (List W) := (.node [v0,v1,v532,v2,v3,v10] (.node [v0,v1,v334,v3,v335,v73] (.node [v0,v1,v334,v3,v718,v5] (.node [v0,v1,v334,v2,v3,v10] (.node [v0,v1,v719,v3,v4,v5] .nil .nil) (.node [v0,v1,v334,v72,v3,v335] .nil .nil)) (.node [v0,v1,v334,v3,v335,v5] (.node [v0,v1,v334,v3,v720,v5] .nil .nil) (.node [v0,v1,v334,v3,v335,v102] .nil .nil))) (.node [v0,v1,v721,v3,v4,v5] (.node [v0,v1,v722,v2,v3,v4] (.node [v0,v1,v334,v101,v335,v5] .nil .nil) (.node [v0,v1,v416,v3,v4,v5] .nil .nil)) (.node [v0,v1,v459,v3,v4,v5] (.node [v0,v1,v723,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v724,v3,v4,v535] (.node [v0,v1,v532,v3,v4,v725] (.node [v0,v1,v532,v726,v3,v4] (.node [v0,v1,v532,v395,v3,v4] .nil .nil) (.node [v0,v1,v532,v3,v709,v4] .nil .nil)) (.node [v0,v1,v275,v3,v4,v535] (.node [v0,v1,v532,v3,v4,v535] .nil .nil) .nil)) (.node [v0,v1,v179,v2,v3,v10] (.node [v0,v1,v727,v2,v3,v4] (.node [v0,v1,v728,v3,v4,v535] .nil .nil) (.node [v0,v1,v729,v3,v4,v5] .nil .nil)) (.node [v0,v1,v730,v3,v4,v731] (.node [v0,v1,v730,v3,v4,v535] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlll : everyKey (rowOK 4 tree_4) tree_5rlrlll = true := by decide +kernel
def tree_5rlrllr : BinaryTree (List W) := (.node [v0,v1,v7,v3,v4,v5] (.node [v0,v1,v89,v3,v4,v73] (.node [v0,v1,v89,v3,v88,v5] (.node [v0,v1,v89,v72,v3,v4] (.node [v0,v1,v732,v3,v4,v73] .nil .nil) (.node [v0,v1,v89,v87,v4,v5] .nil .nil)) (.node [v0,v1,v89,v3,v4,v5] (.node [v0,v1,v89,v3,v4,v255] .nil .nil) .nil)) (.node [v0,v1,v7,v158,v5,v65] (.node [v0,v1,v733,v3,v4,v5] (.node [v0,v1,v734,v3,v4,v5] .nil .nil) (.node [v0,v1,v735,v3,v4,v5] .nil .nil)) (.node [v0,v1,v7,v3,v4,v75] (.node [v0,v1,v7,v72,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v736,v3,v4,v5] (.node [v0,v1,v7,v184,v4,v5] (.node [v0,v1,v7,v3,v73,v65] (.node [v0,v1,v7,v3,v4,v73] .nil .nil) (.node [v0,v1,v7,v101,v4,v5] .nil .nil)) (.node [v0,v1,v737,v3,v4,v5] (.node [v0,v1,v178,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v738,v3,v4,v5] (.node [v0,v1,v739,v3,v4,v5] (.node [v0,v1,v740,v3,v4,v5] .nil .nil) (.node [v0,v1,v741,v3,v4,v5] .nil .nil)) (.node [v0,v1,v742,v3,v4,v5] (.node [v0,v1,v738,v3,v4,v73] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllr : everyKey (rowOK 4 tree_4) tree_5rlrllr = true := by decide +kernel
def tree_5rlrll : BinaryTree (List W) := .node [v0,v1,v732,v3,v4,v5] tree_5rlrlll tree_5rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by
  change (_ && everyKey _ tree_5rlrlll && everyKey _ tree_5rlrllr) = true
  rw [ok_tree_5rlrlll, ok_tree_5rlrllr]
  decide +kernel
def tree_5rlrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v743,v3,v4] (.node [v0,v1,v2,v744,v3,v4] (.node [v0,v1,v2,v745,v3,v4] (.node [v0,v1,v746,v3,v4,v73] (.node [v0,v1,v746,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v747,v3,v4] .nil .nil)) (.node [v0,v1,v2,v97,v3,v4] (.node [v0,v1,v2,v748,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v749,v3,v5] (.node [v0,v1,v2,v443,v3,v73] (.node [v0,v1,v2,v750,v3,v4] .nil .nil) (.node [v0,v1,v2,v749,v72,v3] .nil .nil)) (.node [v0,v1,v2,v751,v3,v4] (.node [v0,v1,v2,v752,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v253,v3,v4] (.node [v0,v1,v2,v753,v3,v4] (.node [v0,v1,v2,v754,v4,v5] (.node [v0,v1,v2,v755,v4,v5] .nil .nil) (.node [v0,v1,v2,v756,v3,v4] .nil .nil)) (.node [v0,v1,v2,v757,v3,v4] (.node [v0,v1,v2,v758,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v759,v3,v4] (.node [v0,v1,v2,v760,v3,v4] (.node [v0,v1,v2,v761,v3,v4] .nil .nil) (.node [v0,v1,v2,v762,v3,v4] .nil .nil)) (.node [v0,v1,v2,v763,v3,v4] (.node [v0,v1,v2,v130,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrl : everyKey (rowOK 4 tree_4) tree_5rlrlrl = true := by decide +kernel
def tree_5rlrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v158,v75,v65] (.node [v0,v1,v2,v764,v3,v5] (.node [v0,v1,v2,v765,v3,v4] (.node [v0,v1,v2,v766,v3,v5] (.node [v0,v1,v2,v767,v3,v4] .nil .nil) (.node [v0,v1,v2,v768,v3,v5] .nil .nil)) (.node [v0,v1,v2,v769,v3,v73] (.node [v0,v1,v2,v770,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v158,v72,v65] (.node [v0,v1,v2,v771,v3,v4] (.node [v0,v1,v2,v162,v3,v10] .nil .nil) (.node [v0,v1,v2,v772,v3,v10] .nil .nil)) (.node [v0,v1,v2,v158,v3,v10] (.node [v0,v1,v2,v158,v3,v193] .nil .nil) .nil))) (.node [v0,v1,v2,v191,v72,v4] (.node [v0,v1,v2,v189,v72,v4] (.node [v0,v1,v2,v158,v76,v65] (.node [v0,v1,v2,v158,v5,v65] .nil .nil) (.node [v0,v1,v2,v158,v73,v65] .nil .nil)) (.node [v0,v1,v2,v189,v4,v65] (.node [v0,v1,v2,v189,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v773,v3,v4] (.node [v0,v1,v2,v774,v3,v4] (.node [v0,v1,v2,v774,v108,v4] .nil .nil) (.node [v0,v1,v2,v773,v87,v4] .nil .nil)) (.node [v0,v1,v2,v72,v108,v4] (.node [v0,v1,v2,v72,v146,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrr : everyKey (rowOK 4 tree_4) tree_5rlrlrr = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := .node [v0,v1,v2,v775,v3,v4] tree_5rlrlrl tree_5rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by
  change (_ && everyKey _ tree_5rlrlrl && everyKey _ tree_5rlrlrr) = true
  rw [ok_tree_5rlrlrl, ok_tree_5rlrlrr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v1,v776,v3,v4,v5] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrll : BinaryTree (List W) := (.node [v0,v1,v2,v72,v218,v4] (.node [v0,v1,v2,v72,v3,v777] (.node [v0,v1,v2,v72,v3,v778] (.node [v0,v1,v2,v72,v3,v88] (.node [v0,v1,v2,v72,v3,v109] .nil .nil) (.node [v0,v1,v2,v72,v3,v4] .nil .nil)) (.node [v0,v1,v2,v72,v3,v779] (.node [v0,v1,v2,v72,v3,v780] .nil .nil) (.node [v0,v1,v2,v72,v3,v781] .nil .nil))) (.node [v0,v1,v2,v72,v782,v4] (.node [v0,v1,v2,v72,v3,v10] (.node [v0,v1,v2,v72,v3,v783] .nil .nil) (.node [v0,v1,v2,v72,v217,v4] .nil .nil)) (.node [v0,v1,v2,v72,v216,v4] (.node [v0,v1,v2,v72,v784,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v72,v219,v4] (.node [v0,v1,v2,v72,v785,v4] (.node [v0,v1,v2,v72,v222,v4] (.node [v0,v1,v2,v72,v209,v4] .nil .nil) (.node [v0,v1,v2,v72,v140,v4] .nil .nil)) (.node [v0,v1,v2,v72,v124,v4] (.node [v0,v1,v2,v72,v221,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v72,v4,v786] (.node [v0,v1,v2,v72,v4,v241] (.node [v0,v1,v2,v72,v101,v4] .nil .nil) (.node [v0,v1,v2,v72,v4,v787] .nil .nil)) (.node [v0,v1,v2,v72,v493,v10] (.node [v0,v1,v2,v72,v4,v493] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrll : everyKey (rowOK 4 tree_4) tree_5rlrrll = true := by decide +kernel
def tree_5rlrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v788,v3,v4] (.node [v0,v1,v2,v789,v3,v4] (.node [v0,v1,v2,v487,v3,v4] (.node [v0,v1,v2,v790,v3,v4] (.node [v0,v1,v2,v791,v3,v4] .nil .nil) (.node [v0,v1,v2,v792,v3,v4] .nil .nil)) (.node [v0,v1,v2,v793,v3,v4] (.node [v0,v1,v2,v485,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v67,v3,v73] (.node [v0,v1,v2,v794,v3,v4] (.node [v0,v1,v2,v795,v3,v4] .nil .nil) (.node [v0,v1,v2,v67,v3,v4] .nil .nil)) (.node [v0,v1,v2,v796,v3,v4] (.node [v0,v1,v2,v797,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v798,v3,v4] (.node [v0,v1,v2,v799,v3,v4] (.node [v0,v1,v2,v800,v4,v5] (.node [v0,v1,v2,v801,v3,v4] .nil .nil) (.node [v0,v1,v2,v802,v3,v4] .nil .nil)) (.node [v0,v1,v2,v803,v4,v5] (.node [v0,v1,v2,v804,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v146,v4,v568] (.node [v0,v1,v2,v805,v4,v5] (.node [v0,v1,v2,v806,v4,v5] .nil .nil) (.node [v0,v1,v2,v146,v4,v5] .nil .nil)) (.node [v0,v1,v2,v146,v4,v73] (.node [v0,v1,v2,v146,v4,v535] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrlr : everyKey (rowOK 4 tree_4) tree_5rlrrlr = true := by decide +kernel
def tree_5rlrrl : BinaryTree (List W) := .node [v0,v1,v2,v807,v3,v4] tree_5rlrrll tree_5rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by
  change (_ && everyKey _ tree_5rlrrll && everyKey _ tree_5rlrrlr) = true
  rw [ok_tree_5rlrrll, ok_tree_5rlrrlr]
  decide +kernel
def tree_5rlrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v8,v65] (.node [v0,v1,v2,v8,v3,v10] (.node [v0,v1,v2,v808,v3,v4] (.node [v0,v1,v2,v809,v4,v5] (.node [v0,v1,v2,v810,v4,v5] .nil .nil) (.node [v0,v1,v2,v811,v3,v4] .nil .nil)) (.node [v0,v1,v2,v8,v3,v4] (.node [v0,v1,v2,v812,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v8,v4,v813] (.node [v0,v1,v2,v8,v4,v493] (.node [v0,v1,v2,v8,v3,v65] .nil .nil) (.node [v0,v1,v2,v8,v4,v65] .nil .nil)) (.node [v0,v1,v2,v8,v73,v65] (.node [v0,v1,v2,v8,v5,v65] .nil .nil) .nil))) (.node [v0,v1,v2,v108,v4,v73] (.node [v0,v1,v2,v108,v109,v5] (.node [v0,v1,v2,v177,v3,v73] (.node [v0,v1,v2,v177,v3,v4] .nil .nil) (.node [v0,v1,v2,v814,v4,v5] .nil .nil)) (.node [v0,v1,v2,v108,v4,v5] (.node [v0,v1,v2,v108,v4,v240] .nil .nil) .nil)) (.node [v0,v1,v2,v87,v88,v5] (.node [v0,v1,v2,v815,v4,v5] (.node [v0,v1,v2,v816,v4,v5] .nil .nil) (.node [v0,v1,v2,v817,v4,v5] .nil .nil)) (.node [v0,v1,v2,v87,v4,v5] (.node [v0,v1,v2,v87,v4,v255] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrl : everyKey (rowOK 4 tree_4) tree_5rlrrrl = true := by decide +kernel
def tree_5rlrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v818,v4] (.node [v0,v1,v2,v819,v4,v5] (.node [v0,v1,v2,v820,v4,v5] (.node [v0,v1,v2,v821,v4,v5] (.node [v0,v1,v2,v822,v4,v5] .nil .nil) (.node [v0,v1,v2,v823,v4,v5] .nil .nil)) (.node [v0,v1,v2,v156,v4,v73] (.node [v0,v1,v2,v156,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v3,v10] (.node [v0,v1,v2,v824,v4,v5] (.node [v0,v1,v2,v825,v4,v5] .nil .nil) (.node [v0,v1,v2,v826,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v827,v4] (.node [v0,v1,v2,v3,v217,v73] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v828,v4] (.node [v0,v1,v2,v3,v829,v4] (.node [v0,v1,v2,v3,v830,v4] (.node [v0,v1,v2,v3,v831,v4] .nil .nil) (.node [v0,v1,v2,v3,v100,v4] .nil .nil)) (.node [v0,v1,v2,v3,v832,v4] (.node [v0,v1,v2,v3,v833,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v123,v4] (.node [v0,v1,v2,v3,v834,v4] (.node [v0,v1,v2,v3,v835,v4] .nil .nil) (.node [v0,v1,v2,v3,v836,v4] .nil .nil)) (.node [v0,v1,v2,v3,v837,v4] (.node [v0,v1,v2,v3,v838,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrr : everyKey (rowOK 4 tree_4) tree_5rlrrrr = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := .node [v0,v1,v2,v87,v4,v73] tree_5rlrrrl tree_5rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by
  change (_ && everyKey _ tree_5rlrrrl && everyKey _ tree_5rlrrrr) = true
  rw [ok_tree_5rlrrrl, ok_tree_5rlrrrr]
  decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v2,v839,v4,v5] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v2,v72,v87,v4] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v1,v840,v3,v4,v5] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrllll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v841,v4] (.node [v0,v1,v2,v3,v141,v4] (.node [v0,v1,v2,v3,v842,v4] (.node [v0,v1,v2,v3,v843,v4] (.node [v0,v1,v2,v3,v844,v4] .nil .nil) (.node [v0,v1,v2,v3,v845,v4] .nil .nil)) (.node [v0,v1,v2,v3,v246,v4] (.node [v0,v1,v2,v3,v846,v4] .nil .nil) (.node [v0,v1,v2,v3,v847,v4] .nil .nil))) (.node [v0,v1,v2,v3,v848,v4] (.node [v0,v1,v2,v3,v849,v4] (.node [v0,v1,v2,v3,v215,v4] .nil .nil) (.node [v0,v1,v2,v3,v850,v4] .nil .nil)) (.node [v0,v1,v2,v3,v851,v4] (.node [v0,v1,v2,v3,v852,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v853,v4] (.node [v0,v1,v2,v3,v854,v4] (.node [v0,v1,v2,v3,v855,v4] (.node [v0,v1,v2,v3,v856,v4] .nil .nil) (.node [v0,v1,v2,v3,v857,v4] .nil .nil)) (.node [v0,v1,v2,v3,v245,v4] (.node [v0,v1,v2,v3,v858,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v142,v4] (.node [v0,v1,v2,v3,v859,v4] (.node [v0,v1,v2,v3,v860,v4] .nil .nil) (.node [v0,v1,v2,v3,v140,v4] .nil .nil)) (.node [v0,v1,v2,v3,v150,v4] (.node [v0,v1,v2,v3,v257,v10] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllll : everyKey (rowOK 4 tree_4) tree_5rrllll = true := by decide +kernel
def tree_5rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v861,v4] (.node [v0,v1,v2,v3,v862,v4] (.node [v0,v1,v2,v3,v863,v4] (.node [v0,v1,v2,v3,v864,v4] (.node [v0,v1,v2,v3,v865,v4] .nil .nil) (.node [v0,v1,v2,v3,v866,v4] .nil .nil)) (.node [v0,v1,v2,v3,v867,v4] (.node [v0,v1,v2,v3,v127,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v648,v10] (.node [v0,v1,v2,v3,v868,v4] (.node [v0,v1,v2,v3,v869,v4] .nil .nil) (.node [v0,v1,v2,v3,v870,v4] .nil .nil)) (.node [v0,v1,v2,v3,v170,v10] (.node [v0,v1,v2,v3,v220,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v871,v4] (.node [v0,v1,v2,v3,v872,v4] (.node [v0,v1,v2,v3,v873,v4] (.node [v0,v1,v2,v3,v874,v4] .nil .nil) (.node [v0,v1,v2,v3,v104,v4] .nil .nil)) (.node [v0,v1,v2,v3,v875,v4] (.node [v0,v1,v2,v3,v876,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v184,v10] (.node [v0,v1,v2,v3,v709,v10] (.node [v0,v1,v2,v3,v877,v4] .nil .nil) (.node [v0,v1,v2,v3,v224,v4] .nil .nil)) (.node [v0,v1,v2,v3,v454,v73] (.node [v0,v1,v2,v3,v454,v10] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllr : everyKey (rowOK 4 tree_4) tree_5rrlllr = true := by decide +kernel
def tree_5rrlll : BinaryTree (List W) := .node [v0,v1,v2,v3,v149,v10] tree_5rrllll tree_5rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by
  change (_ && everyKey _ tree_5rrllll && everyKey _ tree_5rrlllr) = true
  rw [ok_tree_5rrllll, ok_tree_5rrlllr]
  decide +kernel
def tree_5rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v878,v5] (.node [v0,v1,v2,v3,v879,v73] (.node [v0,v1,v2,v3,v880,v73] (.node [v0,v1,v2,v3,v881,v73] (.node [v0,v1,v2,v3,v882,v73] .nil .nil) (.node [v0,v1,v2,v3,v883,v73] .nil .nil)) (.node [v0,v1,v2,v3,v884,v73] (.node [v0,v1,v2,v3,v885,v73] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v109,v5] (.node [v0,v1,v2,v3,v886,v5] (.node [v0,v1,v2,v3,v887,v4] .nil .nil) (.node [v0,v1,v2,v3,v109,v240] .nil .nil)) (.node [v0,v1,v2,v3,v109,v73] (.node [v0,v1,v2,v3,v109,v888] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v889,v5] (.node [v0,v1,v2,v3,v88,v5] (.node [v0,v1,v2,v3,v890,v5] (.node [v0,v1,v2,v3,v891,v5] .nil .nil) (.node [v0,v1,v2,v3,v88,v255] .nil .nil)) (.node [v0,v1,v2,v3,v88,v73] (.node [v0,v1,v2,v3,v88,v892] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v893,v5] (.node [v0,v1,v2,v3,v894,v5] (.node [v0,v1,v2,v3,v895,v5] .nil .nil) (.node [v0,v1,v2,v3,v896,v5] .nil .nil)) (.node [v0,v1,v2,v3,v897,v5] (.node [v0,v1,v2,v3,v898,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrl : everyKey (rowOK 4 tree_4) tree_5rrllrl = true := by decide +kernel
def tree_5rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v899] (.node [v0,v1,v2,v3,v4,v900] (.node [v0,v1,v2,v3,v4,v193] (.node [v0,v1,v2,v3,v4,v901] (.node [v0,v1,v2,v3,v902,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v903] .nil .nil)) (.node [v0,v1,v2,v3,v4,v904] (.node [v0,v1,v2,v3,v4,v905] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v906] (.node [v0,v1,v2,v3,v4,v907] (.node [v0,v1,v2,v3,v4,v908] .nil .nil) (.node [v0,v1,v2,v3,v4,v909] .nil .nil)) (.node [v0,v1,v2,v3,v4,v910] (.node [v0,v1,v2,v3,v4,v911] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v912] (.node [v0,v1,v2,v3,v4,v913] (.node [v0,v1,v2,v3,v4,v914] (.node [v0,v1,v2,v3,v4,v915] .nil .nil) (.node [v0,v1,v2,v3,v4,v916] .nil .nil)) (.node [v0,v1,v2,v3,v4,v917] (.node [v0,v1,v2,v3,v4,v240] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v918] (.node [v0,v1,v2,v3,v4,v255] (.node [v0,v1,v2,v3,v4,v919] .nil .nil) (.node [v0,v1,v2,v3,v4,v920] .nil .nil)) (.node [v0,v1,v2,v3,v4,v921] (.node [v0,v1,v2,v3,v4,v922] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrr : everyKey (rowOK 4 tree_4) tree_5rrllrr = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := .node [v0,v1,v2,v3,v923,v5] tree_5rrllrl tree_5rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by
  change (_ && everyKey _ tree_5rrllrl && everyKey _ tree_5rrllrr) = true
  rw [ok_tree_5rrllrl, ok_tree_5rrllrr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v268,v73] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v924] (.node [v0,v1,v2,v3,v4,v925] (.node [v0,v1,v2,v3,v4,v926] (.node [v0,v1,v2,v3,v4,v927] (.node [v0,v1,v2,v3,v4,v75] .nil .nil) (.node [v0,v1,v2,v3,v4,v928] .nil .nil)) (.node [v0,v1,v2,v3,v4,v929] (.node [v0,v1,v2,v3,v4,v930] .nil .nil) (.node [v0,v1,v2,v3,v4,v931] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v932] (.node [v0,v1,v2,v3,v4,v933] .nil .nil) (.node [v0,v1,v2,v3,v4,v934] .nil .nil)) (.node [v0,v1,v2,v3,v4,v935] (.node [v0,v1,v2,v3,v4,v936] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v937] (.node [v0,v1,v2,v3,v4,v938] (.node [v0,v1,v2,v3,v4,v939] (.node [v0,v1,v2,v3,v4,v940] .nil .nil) (.node [v0,v1,v2,v3,v4,v941] .nil .nil)) (.node [v0,v1,v2,v3,v4,v942] (.node [v0,v1,v2,v3,v4,v943] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v944] (.node [v0,v1,v2,v3,v4,v945] (.node [v0,v1,v2,v3,v4,v946] .nil .nil) (.node [v0,v1,v2,v3,v4,v947] .nil .nil)) (.node [v0,v1,v2,v3,v4,v948] (.node [v0,v1,v2,v3,v4,v949] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrll : everyKey (rowOK 4 tree_4) tree_5rrlrll = true := by decide +kernel
def tree_5rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v950] (.node [v0,v1,v2,v3,v4,v951] (.node [v0,v1,v2,v3,v4,v952] (.node [v0,v1,v2,v3,v4,v953] (.node [v0,v1,v2,v3,v4,v954] .nil .nil) (.node [v0,v1,v2,v3,v4,v955] .nil .nil)) (.node [v0,v1,v2,v3,v4,v956] (.node [v0,v1,v2,v3,v4,v957] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v958] (.node [v0,v1,v2,v3,v4,v959] (.node [v0,v1,v2,v3,v4,v960] .nil .nil) (.node [v0,v1,v2,v3,v4,v241] .nil .nil)) (.node [v0,v1,v2,v3,v4,v126] (.node [v0,v1,v2,v3,v4,v961] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v962] (.node [v0,v1,v2,v3,v4,v963] (.node [v0,v1,v2,v3,v4,v964] (.node [v0,v1,v2,v3,v4,v103] .nil .nil) (.node [v0,v1,v2,v3,v4,v965] .nil .nil)) (.node [v0,v1,v2,v3,v4,v74] (.node [v0,v1,v2,v3,v4,v966] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v967] (.node [v0,v1,v2,v3,v4,v490] (.node [v0,v1,v2,v3,v4,v486] .nil .nil) (.node [v0,v1,v2,v3,v4,v968] .nil .nil)) (.node [v0,v1,v2,v3,v4,v969] (.node [v0,v1,v2,v3,v4,v970] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlr : everyKey (rowOK 4 tree_4) tree_5rrlrlr = true := by decide +kernel
def tree_5rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v971] tree_5rrlrll tree_5rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by
  change (_ && everyKey _ tree_5rrlrll && everyKey _ tree_5rrlrlr) = true
  rw [ok_tree_5rrlrll, ok_tree_5rrlrlr]
  decide +kernel
def tree_5rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v972] (.node [v0,v1,v2,v3,v4,v973] (.node [v0,v1,v2,v3,v4,v974] (.node [v0,v1,v2,v3,v4,v975] (.node [v0,v1,v2,v3,v4,v976] .nil .nil) (.node [v0,v1,v2,v3,v4,v135] .nil .nil)) (.node [v0,v1,v2,v3,v4,v977] (.node [v0,v1,v2,v3,v4,v254] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v978] (.node [v0,v1,v2,v3,v4,v979] (.node [v0,v1,v2,v3,v4,v980] .nil .nil) (.node [v0,v1,v2,v3,v4,v981] .nil .nil)) (.node [v0,v1,v2,v3,v4,v982] (.node [v0,v1,v2,v3,v4,v82] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v251] (.node [v0,v1,v2,v3,v4,v983] (.node [v0,v1,v2,v3,v4,v984] (.node [v0,v1,v2,v3,v4,v985] .nil .nil) (.node [v0,v1,v2,v3,v4,v986] .nil .nil)) (.node [v0,v1,v2,v3,v4,v987] (.node [v0,v1,v2,v3,v4,v134] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v988] (.node [v0,v1,v2,v3,v4,v989] (.node [v0,v1,v2,v3,v4,v990] .nil .nil) (.node [v0,v1,v2,v3,v4,v991] .nil .nil)) (.node [v0,v1,v2,v3,v4,v992] (.node [v0,v1,v2,v3,v4,v993] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrl : everyKey (rowOK 4 tree_4) tree_5rrlrrl = true := by decide +kernel
def tree_5rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v994] (.node [v0,v1,v2,v3,v4,v995] (.node [v0,v1,v2,v3,v4,v996] (.node [v0,v1,v2,v3,v4,v997] (.node [v0,v1,v2,v3,v4,v998] .nil .nil) (.node [v0,v1,v2,v3,v4,v999] .nil .nil)) (.node [v0,v1,v2,v3,v4,v244] (.node [v0,v1,v2,v3,v4,v1000] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1001] (.node [v0,v1,v2,v3,v4,v1002] (.node [v0,v1,v2,v3,v4,v1003] .nil .nil) (.node [v0,v1,v2,v3,v4,v1004] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1005] (.node [v0,v1,v2,v3,v4,v1006] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1007] (.node [v0,v1,v2,v3,v4,v1008] (.node [v0,v1,v2,v3,v4,v243] (.node [v0,v1,v2,v3,v4,v1009] .nil .nil) (.node [v0,v1,v2,v3,v4,v1010] .nil .nil)) (.node [v0,v1,v2,v3,v4,v125] (.node [v0,v1,v2,v3,v4,v1011] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1012] (.node [v0,v1,v2,v3,v4,v1013] (.node [v0,v1,v2,v3,v4,v1014] .nil .nil) (.node [v0,v1,v2,v3,v4,v1015] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1016] (.node [v0,v1,v2,v3,v4,v1017] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrr : everyKey (rowOK 4 tree_4) tree_5rrlrrr = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v117] tree_5rrlrrl tree_5rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by
  change (_ && everyKey _ tree_5rrlrrl && everyKey _ tree_5rrlrrr) = true
  rw [ok_tree_5rrlrrl, ok_tree_5rrlrrr]
  decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1018] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1019] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1020] (.node [v0,v1,v2,v3,v4,v1021] (.node [v0,v1,v2,v3,v4,v1022] (.node [v0,v1,v2,v3,v4,v1023] (.node [v0,v1,v2,v3,v4,v102] .nil .nil) (.node [v0,v1,v2,v3,v4,v1024] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1025] (.node [v0,v1,v2,v3,v4,v1026] .nil .nil) (.node [v0,v1,v2,v3,v4,v1027] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1028] (.node [v0,v1,v2,v3,v4,v76] (.node [v0,v1,v2,v3,v4,v1029] .nil .nil) (.node [v0,v1,v2,v3,v4,v1030] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1031] (.node [v0,v1,v2,v3,v4,v1032] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1033] (.node [v0,v1,v2,v3,v4,v10] (.node [v0,v1,v2,v3,v4,v1034] (.node [v0,v1,v2,v3,v4,v1035] .nil .nil) (.node [v0,v1,v2,v3,v4,v1036] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1037] (.node [v0,v1,v2,v3,v4,v1038] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1039] (.node [v0,v1,v2,v3,v4,v1040] (.node [v0,v1,v2,v3,v4,v1041] .nil .nil) (.node [v0,v1,v2,v3,v4,v1042] .nil .nil)) (.node [v0,v1,v2,v3,v4,v888] (.node [v0,v1,v2,v3,v4,v1043] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlll : everyKey (rowOK 4 tree_4) tree_5rrrlll = true := by decide +kernel
def tree_5rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1044,v5] (.node [v0,v1,v2,v3,v4,v1045] (.node [v0,v1,v2,v3,v4,v1046] (.node [v0,v1,v2,v3,v4,v1047] (.node [v0,v1,v2,v3,v4,v73] .nil .nil) (.node [v0,v1,v2,v3,v4,v1048] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1049] (.node [v0,v1,v2,v3,v4,v1050] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1051,v5] (.node [v0,v1,v2,v3,v1052,v5] (.node [v0,v1,v2,v3,v4,v1053] .nil .nil) (.node [v0,v1,v2,v3,v1054,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1055,v5] (.node [v0,v1,v2,v3,v1056,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v778,v5] (.node [v0,v1,v2,v3,v193,v73] (.node [v0,v1,v2,v3,v1057,v73] (.node [v0,v1,v2,v3,v1058,v73] .nil .nil) (.node [v0,v1,v2,v3,v1059,v73] .nil .nil)) (.node [v0,v1,v2,v3,v1060,v5] (.node [v0,v1,v2,v3,v1061,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v560,v73] (.node [v0,v1,v2,v3,v1062,v5] (.node [v0,v1,v2,v3,v518,v73] .nil .nil) (.node [v0,v1,v2,v3,v780,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1063,v73] (.node [v0,v1,v2,v3,v779,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllr : everyKey (rowOK 4 tree_4) tree_5rrrllr = true := by decide +kernel
def tree_5rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v892] tree_5rrrlll tree_5rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by
  change (_ && everyKey _ tree_5rrrlll && everyKey _ tree_5rrrllr) = true
  rw [ok_tree_5rrrlll, ok_tree_5rrrllr]
  decide +kernel
def tree_5rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v482,v10] (.node [v0,v1,v2,v3,v332,v10] (.node [v0,v1,v2,v3,v330,v10] (.node [v0,v1,v2,v3,v781,v5] (.node [v0,v1,v2,v3,v1064,v5] .nil .nil) (.node [v0,v1,v2,v3,v192,v73] .nil .nil)) (.node [v0,v1,v2,v3,v660,v73] (.node [v0,v1,v2,v3,v777,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v75,v10] (.node [v0,v1,v2,v3,v720,v73] (.node [v0,v1,v2,v3,v783,v5] .nil .nil) (.node [v0,v1,v2,v3,v335,v10] .nil .nil)) (.node [v0,v1,v2,v3,v5,v10] (.node [v0,v1,v2,v3,v75,v73] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v10,v10] (.node [v0,v1,v2,v3,v786,v73] (.node [v0,v1,v2,v3,v535,v10] (.node [v0,v1,v2,v3,v568,v10] .nil .nil) (.node [v0,v1,v2,v3,v76,v65] .nil .nil)) (.node [v0,v1,v2,v3,v10] (.node [v0,v1,v2,v3,v493,v10] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v10,v107] (.node [v0,v1,v2,v3,v10,v172] (.node [v0,v1,v2,v3,v10,v73] .nil .nil) (.node [v0,v1,v2,v3,v10,v180] .nil .nil)) (.node [v0,v1,v2,v3,v10,v65] (.node [v0,v1,v2,v3,v10,v86] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrl : everyKey (rowOK 4 tree_4) tree_5rrrlrl = true := by decide +kernel
def tree_5rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v845,v218,v4] (.node [v0,v1,v2,v1065,v4,v5] (.node [v0,v1,v2,v1066,v4,v5] (.node [v0,v1,v2,v1067,v4,v5] (.node [v0,v1,v2,v3,v73,v65] .nil .nil) (.node [v0,v1,v2,v1068,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1069,v4,v5] (.node [v0,v1,v2,v1070,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1071,v4,v5] (.node [v0,v1,v2,v1072,v4,v5] (.node [v0,v1,v2,v1073,v4,v5] .nil .nil) (.node [v0,v1,v2,v1074,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1075,v5,v65] (.node [v0,v1,v2,v1076,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v1077,v4,v5] (.node [v0,v1,v2,v218,v4,v5] (.node [v0,v1,v2,v1078,v4,v5] (.node [v0,v1,v2,v1079,v4,v5] .nil .nil) (.node [v0,v1,v2,v1080,v4,v5] .nil .nil)) (.node [v0,v1,v2,v218,v4,v73] (.node [v0,v1,v2,v218,v4,v243] .nil .nil) .nil)) (.node [v0,v1,v2,v863,v124,v4] (.node [v0,v1,v2,v1081,v4,v5] (.node [v0,v1,v2,v1082,v4,v5] .nil .nil) (.node [v0,v1,v2,v1083,v5,v65] .nil .nil)) (.node [v0,v1,v2,v124,v4,v5] (.node [v0,v1,v2,v1084,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrr : everyKey (rowOK 4 tree_4) tree_5rrrlrr = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v10,v157] tree_5rrrlrl tree_5rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by
  change (_ && everyKey _ tree_5rrrlrl && everyKey _ tree_5rrrlrr) = true
  rw [ok_tree_5rrrlrl, ok_tree_5rrrlrr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v1085,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrll : BinaryTree (List W) := (.node [v0,v1,v1086,v3,v4,v5] (.node [v0,v1,v2,v101,v4,v102] (.node [v0,v1,v2,v1087,v5,v65] (.node [v0,v1,v2,v1088,v4,v5] (.node [v0,v1,v2,v124,v4,v73] .nil .nil) (.node [v0,v1,v2,v170,v73,v65] .nil .nil)) (.node [v0,v1,v2,v1089,v4,v5] (.node [v0,v1,v2,v873,v101,v4] .nil .nil) (.node [v0,v1,v2,v101,v4,v5] .nil .nil))) (.node [v0,v1,v2,v4,v5,v223] (.node [v0,v1,v2,v1090,v4,v5] (.node [v0,v1,v2,v101,v4,v73] .nil .nil) (.node [v0,v1,v2,v184,v73,v65] .nil .nil)) (.node [v0,v1,v225,v3,v4,v5] (.node [v0,v1,v1091,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v428,v3,v4,v5] (.node [v0,v1,v1092,v3,v4,v5] (.node [v0,v1,v1093,v3,v4,v5] (.node [v0,v1,v1094,v3,v4,v5] .nil .nil) (.node [v0,v1,v1095,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1096,v3,v4,v5] (.node [v0,v1,v1092,v3,v4,v73] .nil .nil) .nil)) (.node [v0,v1,v253,v229,v3,v4] (.node [v0,v1,v427,v3,v4,v5] (.node [v0,v1,v1097,v3,v4,v5] .nil .nil) (.node [v0,v1,v1098,v3,v4,v5] .nil .nil)) (.node [v0,v1,v230,v72,v3,v4] (.node [v0,v1,v1099,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrll : everyKey (rowOK 4 tree_4) tree_5rrrrll = true := by decide +kernel
def tree_5rrrrlr : BinaryTree (List W) := (.node [v0,v1100,v2,v3,v4,v5] (.node [v0,v1,v229,v3,v4,v73] (.node [v0,v1,v229,v72,v3,v4] (.node [v0,v1,v1101,v3,v4,v5] (.node [v0,v1,v1102,v3,v4,v5] .nil .nil) (.node [v0,v1,v1103,v3,v4,v5] .nil .nil)) (.node [v0,v1,v229,v3,v4,v254] (.node [v0,v1,v229,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1104,v2,v3,v4,v5] (.node [v0,v1,v3,v1105,v4,v5] (.node [v0,v1,v72,v3,v228,v4] .nil .nil) (.node [v0,v1,v3,v228,v4,v5] .nil .nil)) (.node [v0,v1106,v2,v3,v4,v5] (.node [v0,v231,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1107,v2,v3,v4,v5] (.node [v0,v1108,v2,v3,v4,v73] (.node [v0,v1109,v2,v3,v4,v5] (.node [v0,v1110,v2,v3,v4,v5] .nil .nil) (.node [v0,v1108,v2,v3,v4,v5] .nil .nil)) (.node [v0,v444,v2,v3,v4,v5] (.node [v0,v1111,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1112,v2,v3,v4,v5] (.node [v0,v1113,v2,v3,v4,v5] (.node [v0,v431,v2,v3,v4,v5] .nil .nil) (.node [v0,v249,v2,v233,v3,v4] .nil .nil)) (.node [v0,v234,v2,v3,v4,v5] (.node [v0,v234,v2,v72,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrlr : everyKey (rowOK 4 tree_4) tree_5rrrrlr = true := by decide +kernel
def tree_5rrrrl : BinaryTree (List W) := .node [v0,v1,v230,v3,v4,v5] tree_5rrrrll tree_5rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by
  change (_ && everyKey _ tree_5rrrrll && everyKey _ tree_5rrrrlr) = true
  rw [ok_tree_5rrrrll, ok_tree_5rrrrlr]
  decide +kernel
def tree_5rrrrrl : BinaryTree (List W) := (.node [v0,v229,v3,v4,v5,v86] (.node [v0,v2,v233,v72,v3,v4] (.node [v0,v2,v1114,v3,v4,v5] (.node [v0,v2,v18,v3,v4,v5] (.node [v0,v89,v162,v3,v4,v5] .nil .nil) (.node [v0,v2,v1115,v3,v4,v5] .nil .nil)) (.node [v0,v2,v1116,v3,v4,v5] (.node [v0,v2,v1117,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v2,v72,v3,v232,v4] (.node [v0,v2,v233,v3,v4,v251] (.node [v0,v2,v233,v3,v4,v5] .nil .nil) (.node [v0,v2,v233,v3,v4,v73] .nil .nil)) (.node [v0,v2,v3,v232,v4,v5] (.node [v0,v2,v3,v1118,v4,v5] .nil .nil) .nil))) (.node [v55,v1,v2,v218,v4,v5] (.node [v1119,v1,v2,v3,v4,v5] (.node [v0,v162,v3,v4,v5,v129] (.node [v0,v233,v3,v4,v5,v107] .nil .nil) (.node [v226,v1,v2,v3,v4,v5] .nil .nil)) (.node [v55,v16,v1,v2,v4,v5] (.node [v1120,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v61,v1,v2,v3,v4] (.node [v136,v1,v2,v3,v1063,v5] (.node [v136,v37,v1,v2,v3,v5] .nil .nil) (.node [v289,v61,v1,v2,v3,v4] .nil .nil)) (.node [v61,v1,v2,v3,v4,v482] (.node [v61,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrrl = true := by decide +kernel
def tree_5rrrrrr : BinaryTree (List W) := (.node [v37,v1,v2,v3,v4,v5] (.node [v79,v1,v2,v3,v4,v5] (.node [v79,v1,v2,v158,v5,v65] (.node [v79,v14,v2,v3,v4,v5] (.node [v113,v2,v18,v3,v4,v5] .nil .nil) (.node [v79,v1,v7,v3,v4,v5] .nil .nil)) (.node [v79,v1,v2,v3,v4,v75] (.node [v79,v1,v2,v72,v3,v4] .nil .nil) .nil)) (.node [v1121,v1,v2,v3,v4,v5] (.node [v79,v1,v2,v3,v73,v65] (.node [v79,v1,v2,v3,v4,v73] .nil .nil) (.node [v79,v1,v2,v218,v4,v5] .nil .nil)) (.node [v1122,v1,v2,v3,v4,v5] (.node [v1121,v1,v2,v3,v4,v73] .nil .nil) .nil))) (.node [v1,v19,v3,v4,v5] (.node [v16,v1,v2,v149,v4,v5] (.node [v37,v1,v2,v3,v5] (.node [v37,v1,v2,v3,v330,v5] .nil .nil) (.node [v16,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1,v19,v2,v3,v4,v5] (.node [v16,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v1,v2,v3,v4,v5,v1123] (.node [v1,v2,v18,v3,v4,v5] (.node [v1,v19,v3,v4,v5,v107] .nil .nil) (.node [v1,v2,v3,v4,v1124,v5] .nil .nil)) (.node [v2,v18,v3,v4,v5,v86] (.node [v2,v18,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrrr = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := .node [v92,v1,v19,v3,v4,v5] tree_5rrrrrl tree_5rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by
  change (_ && everyKey _ tree_5rrrrrl && everyKey _ tree_5rrrrrr) = true
  rw [ok_tree_5rrrrrl, ok_tree_5rrrrrr]
  decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v0,v89,v233,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v124,v4,v125] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1125] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v3,v1126,v4] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v481,v1,v2,v146,v4,v482] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v266,v0,v1,v2,v3,v4,v5] (.node [v1127,v0,v1,v2,v3,v4,v5] (.node [v1128,v0,v1,v2,v3,v4,v5] (.node [v259,v0,v1,v2,v72,v3,v4] (.node [v259,v38,v0,v1,v2,v3,v4] (.node [v259,v21,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v259,v0,v1,v2,v3,v4,v73] (.node [v259,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v258,v38,v0,v1,v2,v3,v4] (.node [v1129,v0,v1,v2,v3,v4,v5] (.node [v1130,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1131,v0,v1,v2,v3,v4,v5] (.node [v258,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v1132,v0,v1,v2,v3,v4,v5] (.node [v1133,v0,v1,v2,v3,v4,v5] (.node [v1134,v0,v1,v2,v3,v4,v5] (.node [v1135,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1136,v0,v1,v2,v3,v4,v5] (.node [v1137,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v262,v0,v1,v2,v3,v4,v5] (.node [v260,v0,v1,v2,v3,v4,v73] (.node [v260,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v262,v0,v1,v2,v3,v4,v73] .nil .nil)))) (.node [v1138,v0,v1,v2,v3,v4,v5] (.node [v24,v0,v1,v2,v3,v4,v73] (.node [v24,v45,v0,v1,v2,v3,v4] (.node [v24,v21,v0,v1,v2,v3,v4] (.node [v266,v0,v1,v2,v3,v4,v73] .nil .nil) .nil) (.node [v24,v0,v1,v2,v3,v4,v5] (.node [v24,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v1139,v0,v1,v2,v3,v4,v5] (.node [v1140,v0,v1,v2,v3,v4,v5] (.node [v276,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1141,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1142,v0,v1,v2,v3,v4,v5] (.node [v274,v0,v1,v2,v3,v4,v5] (.node [v274,v21,v0,v1,v2,v3,v4] (.node [v1143,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1144,v0,v1,v2,v3,v4,v5] (.node [v1145,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v282,v0,v1,v2,v3,v4,v5] (.node [v282,v21,v0,v1,v2,v3,v4] (.node [v1146,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1147,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v1148,v0,v1,v2,v3,v4,v5] (.node [v277,v0,v1,v532,v2,v3,v4] (.node [v277,v21,v0,v1,v2,v3,v4] (.node [v1149,v0,v1,v2,v3,v4,v5] (.node [v279,v0,v1,v2,v3,v4,v5] (.node [v279,v21,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v277,v299,v0,v1,v2,v3,v4] (.node [v277,v292,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v277,v0,v289,v1,v2,v3,v4] (.node [v277,v481,v1,v2,v3,v4,v5] (.node [v277,v38,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v277,v0,v569,v1,v2,v3,v4] .nil .nil))) (.node [v277,v289,v1,v2,v3,v4,v5] (.node [v277,v0,v1,v2,v3,v4,v482] (.node [v277,v0,v1,v2,v3,v4,v5] (.node [v277,v0,v1,v2,v72,v3,v4] .nil .nil) .nil) (.node [v277,v289,v1,v2,v3,v4] (.node [v277,v0,v1,v2,v3,v4,v73] .nil .nil) .nil)) (.node [v1150,v0,v1,v2,v3,v4,v5] (.node [v287,v0,v1,v2,v3,v4,v5] (.node [v287,v21,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1151,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v292,v481,v0,v1,v2,v3,v4] (.node [v292,v38,v0,v1,v2,v3,v4] (.node [v294,v0,v1,v2,v3,v4,v5] (.node [v294,v21,v0,v1,v2,v3,v4] (.node [v1152,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v292,v21,v0,v1,v2,v3,v4] (.node [v1153,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v292,v293,v0,v2,v3,v4] (.node [v292,v293,v0,v1,v2,v3,v4] (.node [v292,v311,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v292,v293,v0,v2,v3,v4,v5] .nil .nil))) (.node [v292,v0,v1,v2,v3,v4,v73] (.node [v292,v0,v1,v2,v3,v4,v5] (.node [v292,v0,v1,v2,v72,v3,v4] (.node [v292,v0,v569,v2,v3,v4,v5] .nil .nil) .nil) (.node [v292,v0,v1,v2,v3,v4,v535] (.node [v292,v0,v1,v2,v3,v4,v568] .nil .nil) .nil)) (.node [v1154,v0,v1,v2,v3,v4,v5] (.node [v308,v0,v1,v2,v3,v4,v5] (.node [v308,v21,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v299,v21,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v1155,v0,v1,v2,v3,v4,v5] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v21,v53,v0,v1,v2,v3,v4] (.node [v299,v0,v1,v2,v3,v4,v73] (.node [v299,v0,v1,v532,v3,v4,v5] (.node [v299,v311,v0,v1,v3,v4,v5] (.node [v299,v311,v0,v1,v3,v4] (.node [v299,v311,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v299,v481,v0,v1,v2,v3,v4] (.node [v299,v293,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v299,v0,v1,v2,v3,v4,v568] (.node [v299,v0,v1,v2,v3,v4,v5] (.node [v299,v0,v1,v2,v72,v3,v4] .nil .nil) .nil) (.node [v299,v0,v1,v2,v3,v4,v535] .nil .nil))) (.node [v21,v324,v0,v1,v2,v3,v4] (.node [v316,v0,v1,v2,v3,v4,v5] (.node [v316,v21,v0,v1,v2,v3,v4] (.node [v1156,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v21,v369,v0,v1,v2,v3,v4] (.node [v21,v21,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v21,v38,v0,v1,v2,v3,v4] (.node [v21,v322,v0,v1,v2,v3,v4] (.node [v21,v326,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v21,v45,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v21,v311,v0,v1,v2,v3,v4] (.node [v21,v265,v0,v1,v2,v3,v4] (.node [v21,v328,v0,v1,v2,v3,v4] (.node [v21,v57,v0,v1,v2,v3,v4] (.node [v21,v59,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v21,v328,v0,v1,v2,v4,v5] (.node [v21,v328,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v21,v58,v0,v1,v2,v3,v4] (.node [v21,v85,v0,v1,v2,v3,v4] (.node [v21,v143,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v21,v323,v0,v1,v2,v3,v4] .nil .nil))) (.node [v21,v293,v0,v1,v2,v3,v4] (.node [v21,v106,v0,v1,v2,v3,v4] (.node [v21,v144,v0,v1,v2,v3,v4] (.node [v21,v91,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v21,v327,v0,v1,v2,v3,v4] (.node [v21,v60,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v21,v138,v0,v1,v2,v3,v4] (.node [v21,v52,v0,v1,v2,v3,v4] (.node [v21,v112,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v21,v481,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v21,v0,v1,v2,v72,v4,v5] (.node [v21,v0,v283,v1,v2,v3,v4] (.node [v21,v0,v113,v1,v2,v3,v4] (.node [v21,v0,v136,v1,v2,v3,v4] (.node [v21,v0,v55,v1,v2,v3,v4] (.node [v21,v0,v280,v1,v2,v3,v4] .nil .nil) .nil) (.node [v21,v0,v92,v1,v2,v3,v4] (.node [v21,v0,v289,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v21,v0,v331,v1,v2,v3,v4] (.node [v21,v0,v169,v1,v2,v3,v4] (.node [v21,v0,v161,v1,v2,v3,v4] .nil .nil) .nil) (.node [v21,v0,v569,v1,v2,v3,v4] .nil .nil))) (.node [v21,v0,v1,v2,v309,v3,v4] (.node [v21,v0,v1,v334,v2,v3,v4] (.node [v21,v0,v1,v183,v2,v3,v4] (.node [v21,v0,v1,v295,v2,v3,v4] .nil .nil) .nil) (.node [v21,v0,v1,v275,v2,v3,v4] (.node [v21,v0,v1,v532,v2,v3,v4] .nil .nil) .nil)) (.node [v21,v0,v1,v2,v72,v3,v4] (.node [v21,v0,v1,v2,v158,v3,v4] (.node [v21,v0,v1,v2,v162,v3,v4] .nil .nil) .nil) (.node [v21,v0,v1,v2,v72,v4] .nil .nil)))) (.node [v21,v0,v1,v2,v3,v4,v335] (.node [v21,v0,v1,v2,v3,v268,v4] (.node [v21,v0,v1,v2,v3,v170,v4] (.node [v21,v0,v1,v2,v3,v149,v4] (.node [v21,v0,v1,v2,v3,v3,v4] .nil .nil) .nil) (.node [v21,v0,v1,v2,v3,v454,v4] (.node [v21,v0,v1,v2,v3,v184,v4] .nil .nil) .nil)) (.node [v21,v0,v1,v2,v3,v4,v330] (.node [v21,v0,v1,v2,v3,v4,v193] (.node [v21,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v21,v0,v1,v2,v3,v4,v332] .nil .nil))) (.node [v21,v0,v1,v2,v3,v4,v73] (.node [v21,v0,v1,v2,v3,v4,v568] (.node [v21,v0,v1,v2,v3,v4,v482] (.node [v21,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v21,v0,v1,v2,v3,v4,v493] (.node [v21,v0,v1,v2,v3,v4,v535] .nil .nil) .nil)) (.node [v21,v0,v1,v2,v3,v4,v65] (.node [v21,v0,v1,v2,v3,v4,v86] (.node [v21,v0,v1,v2,v3,v4,v107] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v149,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v21,v145,v0,v1,v2,v3,v4] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v299,v38,v0,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v43,v0,v1,v2,v3,v4] (.node [v369,v0,v1,v2,v72,v3,v4] (.node [v41,v0,v1,v2,v3,v4] (.node [v42,v0,v1,v2,v3,v4] (.node [v42,v0,v1,v2,v3,v170,v4] (.node [v20,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v184,v4] (.node [v42,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v369,v38,v0,v1,v2,v3,v4] (.node [v369,v38,v0,v1,v2,v3] (.node [v41,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v369,v265,v0,v1,v2,v3,v5] (.node [v369,v38,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v1157,v0,v1,v2,v3,v4,v5] (.node [v369,v0,v1,v2,v3,v4,v73] (.node [v369,v0,v1,v2,v3,v4,v5] (.node [v369,v0,v1,v2,v3,v454,v5] .nil .nil) .nil) (.node [v1158,v0,v1,v2,v3,v4,v5] (.node [v369,v0,v1,v2,v3,v5,v65] .nil .nil) .nil)) (.node [v40,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v3,v4] (.node [v1159,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v40,v0,v1,v2,v3,v4,v107] .nil .nil)))) (.node [v1160,v0,v1,v2,v3,v4,v5] (.node [v1161,v0,v1,v2,v3,v4,v5] (.node [v39,v0,v1,v2,v3,v4] (.node [v43,v0,v1,v2,v3,v4,v86] (.node [v43,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v39,v0,v1,v2,v3,v4,v65] (.node [v39,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1162,v0,v1,v2,v3,v4,v5] (.node [v380,v0,v1,v2,v3,v4,v5] (.node [v380,v38,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1163,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v374,v38,v0,v1,v2,v3,v4] (.node [v1164,v0,v1,v2,v3,v4,v5] (.node [v383,v0,v1,v2,v3,v4,v5] (.node [v383,v38,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1165,v0,v1,v2,v3,v4,v5] (.node [v1166,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1167,v0,v1,v2,v3,v4,v5] (.node [v1168,v0,v1,v2,v3,v4,v5] (.node [v374,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1169,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v326,v38,v0,v1,v2,v3,v4] (.node [v324,v0,v1,v2,v72,v3,v4] (.node [v324,v38,v0,v1,v2,v3,v4] (.node [v1170,v0,v1,v2,v3,v4,v5] (.node [v387,v0,v1,v2,v3,v4,v5] (.node [v387,v38,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v324,v322,v0,v1,v2,v3,v5] (.node [v324,v326,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v324,v0,v331,v1,v2,v3,v5] (.node [v324,v0,v136,v1,v2,v3,v5] (.node [v324,v138,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v324,v0,v1,v334,v2,v3,v5] .nil .nil))) (.node [v1171,v0,v1,v2,v3,v4,v5] (.node [v324,v0,v1,v2,v3,v330,v5] (.node [v324,v0,v1,v2,v3,v4,v73] (.node [v324,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v324,v136,v1,v2,v3,v5] (.node [v324,v136,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v391,v0,v1,v2,v3,v4,v5] (.node [v391,v38,v0,v1,v2,v3,v4] (.node [v1172,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1173,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v394,v38,v0,v1,v2,v3,v4] (.node [v326,v0,v1,v2,v72,v3,v4] (.node [v326,v327,v0,v2,v3,v5] (.node [v326,v327,v0,v2,v3,v4,v5] (.node [v326,v327,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v326,v0,v331,v2,v3,v4,v5] (.node [v326,v138,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v326,v0,v1,v2,v3,v332,v5] (.node [v326,v0,v1,v2,v3,v4,v73] (.node [v326,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1174,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v322,v323,v0,v1,v3,v5] (.node [v322,v38,v0,v1,v2,v3,v4] (.node [v1175,v0,v1,v2,v3,v4,v5] (.node [v394,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v322,v323,v0,v1,v3,v4,v5] (.node [v322,v323,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v322,v0,v1,v2,v72,v3,v4] (.node [v322,v0,v1,v334,v3,v4,v5] (.node [v322,v138,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v322,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v1176,v0,v1,v2,v3,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v38,v144,v0,v1,v2,v3,v4] (.node [v38,v53,v0,v1,v2,v3,v4] (.node [v44,v0,v1,v2,v72,v3,v4] (.node [v399,v0,v1,v2,v3,v4,v5] (.node [v1177,v0,v1,v2,v3,v4,v5] (.node [v322,v0,v1,v2,v3,v335,v5] .nil .nil) .nil) (.node [v44,v45,v0,v1,v2,v3,v4] (.node [v44,v38,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v38,v38,v0,v1,v2,v3,v4] (.node [v44,v0,v1,v2,v3,v4,v5] (.node [v44,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v38,v45,v0,v1,v2,v3,v4] .nil .nil))) (.node [v38,v85,v0,v1,v2,v3,v4] (.node [v38,v328,v0,v1,v2,v3,v4] (.node [v38,v57,v0,v1,v2,v3,v4] (.node [v38,v59,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v38,v143,v0,v1,v2,v3,v4] (.node [v38,v265,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v38,v311,v0,v1,v2,v3,v4] (.node [v38,v323,v0,v1,v2,v3,v4] (.node [v38,v58,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v38,v91,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v38,v0,v55,v1,v2,v3,v4] (.node [v38,v52,v0,v1,v2,v3,v4] (.node [v38,v327,v0,v1,v2,v3,v4] (.node [v38,v60,v0,v1,v2,v3,v4] (.node [v38,v106,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v38,v112,v0,v1,v2,v3,v4] (.node [v38,v293,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v38,v481,v0,v1,v2,v3,v4] (.node [v38,v375,v0,v1,v2,v3,v4] (.node [v38,v138,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v38,v0,v388,v1,v2,v3,v4] .nil .nil))) (.node [v38,v0,v169,v1,v2,v3,v4] (.node [v38,v0,v92,v1,v2,v3,v4] (.node [v38,v0,v289,v1,v2,v3,v4] (.node [v38,v0,v136,v1,v2,v3,v4] .nil .nil) .nil) (.node [v38,v0,v161,v1,v2,v3,v4] (.node [v38,v0,v113,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v38,v0,v569,v1,v2,v3,v4] (.node [v38,v0,v384,v1,v2,v3,v4] (.node [v38,v0,v331,v1,v2,v3,v4] .nil .nil) .nil) (.node [v38,v0,v1,v392,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v38,v0,v1,v2,v3,v4,v535] (.node [v38,v0,v1,v2,v3,v170,v4] (.node [v38,v0,v1,v2,v158,v3,v4] (.node [v38,v0,v1,v532,v2,v3,v4] (.node [v38,v0,v1,v381,v2,v3,v4] (.node [v38,v0,v1,v334,v2,v3,v4] .nil .nil) .nil) (.node [v38,v0,v1,v2,v162,v3,v4] (.node [v38,v0,v1,v2,v395,v3,v4] .nil .nil) .nil)) (.node [v38,v0,v1,v2,v3,v217,v4] (.node [v38,v0,v1,v2,v72,v3,v4] (.node [v38,v0,v1,v2,v189,v3,v4] .nil .nil) .nil) (.node [v38,v0,v1,v2,v3,v149,v4] .nil .nil))) (.node [v38,v0,v1,v2,v3,v4,v332] (.node [v38,v0,v1,v2,v3,v4] (.node [v38,v0,v1,v2,v3,v454,v4] (.node [v38,v0,v1,v2,v3,v184,v4] .nil .nil) .nil) (.node [v38,v0,v1,v2,v3,v4,v330] (.node [v38,v0,v1,v2,v3,v4,v4] .nil .nil) .nil)) (.node [v38,v0,v1,v2,v3,v4,v482] (.node [v38,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4,v335] .nil .nil) .nil) (.node [v38,v0,v1,v2,v3,v4,v568] .nil .nil)))) (.node [v45,v265,v0,v1,v2,v3,v5] (.node [v38,v0,v1,v2,v3,v5,v73] (.node [v38,v0,v1,v2,v3,v4,v107] (.node [v38,v0,v1,v2,v3,v4,v73] (.node [v38,v0,v1,v2,v3,v4,v493] .nil .nil) .nil) (.node [v38,v0,v1,v2,v3,v4,v65] (.node [v38,v0,v1,v2,v3,v4,v86] .nil .nil) .nil)) (.node [v440,v0,v1,v2,v3,v4,v5] (.node [v439,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v73] .nil .nil) .nil) (.node [v45,v53,v0,v1,v2,v4,v5] .nil .nil))) (.node [v45,v0,v1,v2,v158,v4,v5] (.node [v45,v58,v0,v1,v2,v4,v5] (.node [v45,v265,v0,v1,v2,v5] (.node [v45,v265,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v45,v52,v0,v1,v2,v4,v5] (.node [v45,v60,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v45,v0,v1,v2,v3,v4,v73] (.node [v45,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v72,v3,v4] .nil .nil) .nil) (.node [v45,v0,v1,v2,v3,v5,v65] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v38,v0,v1,v183,v2,v3,v4] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v322,v0,v1,v2,v3,v4,v73] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v20,v0,v1,v2,v3,v4] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v1178,v0,v1,v2,v3,v4,v5] (.node [v447,v0,v1,v2,v3,v4,v5] (.node [v48,v0,v1,v2,v3,v4,v5] (.node [v1179,v0,v1,v2,v3,v4,v5] (.node [v1180,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v184,v4,v5] .nil .nil) .nil) (.node [v446,v0,v1,v2,v3,v4,v5] (.node [v1181,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v81,v0,v1,v2,v3,v4,v5] (.node [v48,v0,v1,v2,v3,v5,v107] (.node [v48,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v81,v0,v1,v2,v3,v5,v86] (.node [v81,v0,v1,v2,v3,v5] .nil .nil) .nil))) (.node [v1182,v0,v1,v2,v3,v4,v5] (.node [v1183,v0,v1,v2,v3,v4,v5] (.node [v1184,v0,v1,v2,v3,v4,v5] (.node [v453,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1185,v0,v1,v2,v3,v4,v5] (.node [v1186,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1187,v0,v1,v2,v3,v4,v5] (.node [v1188,v0,v1,v2,v3,v4,v5] (.node [v1189,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1190,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v53,v52,v1,v2,v3,v4,v5] (.node [v1191,v0,v1,v2,v3,v4,v5] (.node [v1192,v0,v1,v2,v3,v4,v5] (.node [v1193,v0,v1,v2,v3,v4,v5] (.node [v1194,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1195,v0,v1,v2,v3,v4,v5] (.node [v1196,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v53,v57,v0,v1,v2,v4,v5] (.node [v53,v59,v0,v1,v2,v4,v5] (.node [v1197,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v53,v328,v0,v1,v2,v4,v5] .nil .nil))) (.node [v53,v0,v1,v2,v72,v4,v5] (.node [v53,v0,v1,v183,v2,v4,v5] (.node [v53,v0,v169,v1,v2,v4,v5] (.node [v53,v0,v55,v1,v2,v4,v5] .nil .nil) .nil) (.node [v53,v0,v1,v2,v72,v4] (.node [v53,v0,v1,v2,v72,v3,v4] .nil .nil) .nil)) (.node [v53,v0,v1,v2,v3,v4,v241] (.node [v53,v0,v1,v2,v3,v4,v5] (.node [v53,v0,v1,v2,v3,v246,v4] .nil .nil) .nil) (.node [v53,v0,v1,v2,v3,v4,v73] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v467,v0,v1,v2,v3,v4,v5] (.node [v59,v60,v0,v2,v3,v4,v5] (.node [v1198,v0,v1,v2,v3,v4,v5] (.node [v53,v55,v1,v2,v4,v5] (.node [v53,v55,v1,v2,v3,v4,v5] (.node [v53,v0,v1,v2,v4,v5,v65] .nil .nil) .nil) (.node [v51,v0,v1,v2,v3,v4,v5] (.node [v51,v0,v1,v2,v72,v3,v4] .nil .nil) .nil)) (.node [v1199,v0,v1,v2,v3,v4,v5] (.node [v1200,v0,v1,v2,v3,v4,v5] (.node [v1201,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v59,v60,v0,v1,v2,v4,v5] .nil .nil))) (.node [v59,v0,v1,v2,v3,v4,v5] (.node [v59,v0,v169,v2,v3,v4,v5] (.node [v59,v52,v0,v1,v2,v4,v5] (.node [v59,v60,v0,v2,v4,v5] .nil .nil) .nil) (.node [v59,v0,v1,v2,v3,v123,v4] (.node [v59,v0,v1,v2,v72,v3,v4] .nil .nil) .nil)) (.node [v59,v0,v1,v2,v170,v4,v5] (.node [v59,v0,v1,v2,v3,v4,v73] (.node [v59,v0,v1,v2,v3,v4,v126] .nil .nil) .nil) (.node [v467,v0,v1,v2,v72,v3,v4] .nil .nil)))) (.node [v57,v0,v1,v2,v3,v4,v5] (.node [v57,v58,v0,v1,v4,v5] (.node [v1202,v0,v1,v2,v3,v4,v5] (.node [v1203,v0,v1,v2,v3,v4,v5] (.node [v1204,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v57,v58,v0,v1,v3,v4,v5] (.node [v57,v58,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v57,v0,v1,v2,v72,v3,v4] (.node [v57,v0,v1,v183,v3,v4,v5] (.node [v57,v52,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v57,v0,v1,v2,v3,v100,v4] .nil .nil))) (.node [v1205,v0,v1,v2,v3,v4,v5] (.node [v57,v0,v1,v2,v184,v4,v5] (.node [v57,v0,v1,v2,v3,v4,v73] (.node [v57,v0,v1,v2,v3,v4,v103] .nil .nil) .nil) (.node [v473,v0,v1,v2,v3,v4,v5] (.node [v473,v0,v1,v2,v72,v3,v4] .nil .nil) .nil)) (.node [v328,v0,v1,v2,v72,v3,v4] (.node [v328,v52,v0,v1,v2,v4,v5] (.node [v478,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v328,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v53,v0,v1,v2,v149,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v62,v0,v1,v2,v4,v5] (.node [v265,v0,v1,v2,v3,v4,v5] (.node [v321,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v1,v2,v4,v5] (.node [v56,v0,v1,v2,v3,v4,v5] (.node [v328,v0,v1,v2,v4,v5,v493] .nil .nil) .nil) (.node [v329,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v1,v2,v4,v5,v482] .nil .nil) .nil)) (.node [v265,v0,v1,v2,v72,v3,v4] (.node [v265,v0,v1,v2,v158,v3,v5] (.node [v1206,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v265,v0,v1,v2,v67,v3,v4] .nil .nil))) (.node [v50,v0,v1,v2,v3,v4,v5] (.node [v265,v0,v1,v2,v3,v5,v73] (.node [v265,v0,v1,v2,v3,v4,v73] (.node [v265,v0,v1,v2,v3,v4,v74] .nil .nil) .nil) (.node [v265,v0,v1,v2,v4,v5,v65] (.node [v265,v0,v1,v2,v3,v73] .nil .nil) .nil)) (.node [v63,v0,v1,v2,v4,v5,v107] (.node [v63,v0,v1,v2,v4,v5] (.node [v63,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v62,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v69,v0,v1,v2,v158,v3,v4] (.node [v66,v0,v1,v2,v72,v3] (.node [v1207,v0,v1,v2,v3,v4,v5] (.node [v1208,v0,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v2,v4,v5,v86] .nil .nil) .nil) (.node [v264,v0,v1,v2,v3,v4,v73] (.node [v264,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v66,v0,v1,v2,v3,v4,v5] (.node [v66,v0,v1,v2,v72,v3,v5] (.node [v66,v0,v1,v2,v72,v3,v4] .nil .nil) .nil) (.node [v66,v0,v1,v2,v3,v5] .nil .nil))) (.node [v499,v0,v1,v2,v3,v4,v5] (.node [v1209,v0,v1,v2,v3,v4,v5] (.node [v69,v0,v1,v2,v3,v4,v5] (.node [v69,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1210,v0,v1,v2,v3,v4,v5] (.node [v1211,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1212,v0,v1,v2,v3,v4,v5] (.node [v1213,v0,v1,v2,v3,v4,v5] (.node [v1214,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1215,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v85,v0,v161,v2,v3,v4,v5] (.node [v143,v0,v1,v2,v3,v4,v135] (.node [v143,v0,v113,v2,v3,v4,v5] (.node [v143,v144,v0,v2,v3,v4,v5] (.node [v143,v144,v0,v1,v3,v4,v5] (.node [v143,v91,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v143,v106,v0,v1,v3,v4,v5] (.node [v143,v144,v0,v3,v4,v5] .nil .nil) .nil)) (.node [v143,v0,v1,v2,v72,v3,v4] (.node [v143,v0,v1,v2,v130,v3,v4] (.node [v143,v0,v161,v2,v3,v4,v5] .nil .nil) .nil) (.node [v143,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1216,v0,v1,v2,v3,v4,v5] (.node [v143,v0,v2,v3,v4,v5,v86] (.node [v143,v0,v1,v162,v3,v4,v5] (.node [v143,v0,v1,v2,v3,v4,v73] .nil .nil) .nil) (.node [v1217,v0,v1,v2,v3,v4,v5] (.node [v503,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v85,v112,v1,v2,v3,v4,v5] (.node [v85,v144,v0,v2,v3,v4,v5] (.node [v1218,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v85,v0,v113,v2,v3,v4,v5] .nil .nil)))) (.node [v510,v0,v1,v2,v3,v4,v5] (.node [v85,v0,v1,v2,v3,v4,v73] (.node [v85,v0,v1,v2,v72,v3,v4] (.node [v85,v0,v1,v2,v253,v3,v4] (.node [v85,v0,v1,v182,v3,v4,v5] .nil .nil) .nil) (.node [v85,v0,v1,v2,v3,v4,v254] (.node [v85,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v85,v1,v2,v3,v4,v5,v86] (.node [v85,v0,v2,v3,v4,v5,v86] (.node [v85,v0,v1,v229,v3,v4,v5] .nil .nil) .nil) (.node [v85,v2,v3,v4,v5,v86] .nil .nil))) (.node [v1219,v0,v1,v2,v3,v4,v5] (.node [v1220,v0,v1,v2,v3,v4,v5] (.node [v513,v0,v1,v2,v3,v4,v5] (.node [v509,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1221,v0,v1,v2,v3,v4,v5] (.node [v1222,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v474,v0,v1,v2,v72,v3,v4] (.node [v1223,v0,v1,v2,v3,v4,v5] (.node [v1224,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v474,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v1225,v0,v1,v2,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v328,v0,v1,v2,v3,v4,v73] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v323,v0,v1,v3,v4,v335,v5] (.node [v93,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v1,v2,v3,v4,v73] (.node [v58,v0,v1,v334,v3,v4,v5] (.node [v58,v0,v1,v183,v2,v4,v5] (.node [v58,v323,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v58,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v1,v2,v72,v3,v4] .nil .nil) .nil)) (.node [v84,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v1,v3,v184,v4,v5] (.node [v58,v0,v1,v2,v4,v5,v65] .nil .nil) .nil) (.node [v93,v0,v1,v334,v2,v4,v5] .nil .nil))) (.node [v323,v0,v1,v2,v97,v3,v4] (.node [v1226,v0,v1,v2,v3,v4,v5] (.node [v1227,v0,v1,v2,v3,v4,v5] (.node [v93,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v323,v0,v1,v334,v2,v3,v5] (.node [v323,v0,v1,v183,v3,v4,v5] .nil .nil) .nil)) (.node [v323,v0,v1,v2,v3,v4,v82] (.node [v323,v0,v1,v2,v3,v4,v5] (.node [v323,v0,v1,v2,v72,v3,v4] .nil .nil) .nil) (.node [v323,v0,v1,v2,v3,v4,v73] .nil .nil)))) (.node [v311,v0,v1,v3,v4,v5,v535] (.node [v311,v0,v1,v532,v2,v3,v4] (.node [v1228,v0,v1,v2,v3,v4,v5] (.node [v1229,v0,v1,v2,v3,v4,v5] (.node [v408,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v311,v0,v569,v1,v2,v3,v4] (.node [v311,v0,v289,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v311,v0,v1,v2,v3,v4,v482] (.node [v311,v0,v1,v2,v3,v4,v5] (.node [v311,v0,v1,v2,v72,v3,v4] .nil .nil) .nil) (.node [v311,v0,v1,v2,v3,v4,v73] .nil .nil))) (.node [v91,v0,v92,v1,v3,v4,v5] (.node [v263,v0,v1,v2,v3,v4,v5] (.node [v1230,v0,v1,v2,v3,v4,v5] (.node [v310,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v91,v106,v1,v2,v3,v4,v5] (.node [v263,v0,v1,v2,v3,v4,v73] .nil .nil) .nil)) (.node [v91,v0,v1,v2,v3,v4,v5] (.node [v91,v0,v1,v2,v72,v3,v4] (.node [v91,v0,v161,v1,v3,v4,v5] .nil .nil) .nil) (.node [v91,v0,v1,v2,v3,v4,v73] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v1231,v0,v1,v2,v3,v4,v5] (.node [v1232,v0,v1,v2,v3,v4,v5] (.node [v83,v0,v1,v3,v4,v5,v86] (.node [v1233,v0,v1,v2,v3,v4,v5] (.node [v91,v92,v1,v3,v4,v5] (.node [v91,v92,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v83,v0,v1,v3,v4,v5] (.node [v83,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v71,v0,v1,v3,v4,v5] (.node [v71,v0,v1,v2,v3,v4,v5] (.node [v1234,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v71,v0,v1,v3,v4,v5,v65] .nil .nil))) (.node [v98,v0,v1,v2,v3,v4,v5] (.node [v1235,v0,v1,v2,v3,v4,v5] (.node [v1236,v0,v1,v2,v3,v4,v5] (.node [v1237,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v98,v0,v1,v2,v3,v4] (.node [v98,v0,v1,v334,v2,v3,v4] .nil .nil) .nil)) (.node [v543,v0,v1,v2,v3,v4,v5] (.node [v1238,v0,v1,v2,v3,v4,v5] (.node [v539,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1239,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v144,v0,v1,v2,v3,v4,v134] (.node [v144,v0,v92,v1,v3,v4,v5] (.node [v1240,v0,v1,v2,v3,v4,v5] (.node [v1241,v0,v1,v2,v3,v4,v5] (.node [v1242,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v144,v112,v0,v2,v3,v4,v5] (.node [v1243,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v144,v0,v1,v2,v72,v3,v4] (.node [v144,v0,v1,v131,v2,v3,v4] (.node [v144,v0,v161,v1,v3,v4,v5] .nil .nil) .nil) (.node [v144,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1244,v0,v1,v2,v3,v4,v5] (.node [v144,v0,v2,v162,v3,v4,v5] (.node [v144,v0,v1,v3,v4,v5,v107] (.node [v144,v0,v1,v2,v3,v4,v73] .nil .nil) .nil) (.node [v1245,v0,v1,v2,v3,v4,v5] (.node [v525,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v106,v0,v161,v1,v3,v4,v5] (.node [v106,v0,v92,v1,v3,v4,v5] (.node [v1246,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v106,v0,v159,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v91,v0,v1,v3,v4,v5,v107] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v60,v0,v169,v1,v2,v4,v5] (.node [v523,v0,v1,v2,v3,v4,v5] (.node [v106,v0,v2,v233,v3,v4,v5] (.node [v106,v0,v1,v2,v3,v4,v251] (.node [v106,v0,v1,v2,v3,v4,v5] (.node [v106,v0,v1,v2,v72,v3,v4] .nil .nil) .nil) (.node [v106,v0,v1,v3,v4,v5,v107] (.node [v106,v0,v1,v2,v3,v4,v73] .nil .nil) .nil)) (.node [v505,v0,v1,v2,v3,v4,v5] (.node [v106,v1,v3,v4,v5,v107] (.node [v106,v1,v2,v3,v4,v5,v107] .nil .nil) .nil) (.node [v551,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1247,v0,v1,v2,v3,v4,v5] (.node [v1248,v0,v1,v2,v3,v4,v5] (.node [v1249,v0,v1,v2,v3,v4,v5] (.node [v1250,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1251,v0,v1,v2,v3,v4,v5] (.node [v1252,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1253,v0,v1,v2,v3,v4,v5] (.node [v468,v0,v1,v2,v3,v4,v5] (.node [v468,v0,v1,v2,v72,v3,v4] .nil .nil) .nil) (.node [v60,v327,v0,v2,v3,v4,v5] .nil .nil)))) (.node [v1254,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v2,v3,v170,v4,v5] (.node [v60,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v1,v2,v72,v3,v4] (.node [v60,v0,v331,v2,v3,v4,v5] .nil .nil) .nil) (.node [v60,v0,v1,v2,v4,v5,v65] (.node [v60,v0,v1,v2,v3,v4,v73] .nil .nil) .nil)) (.node [v114,v0,v1,v2,v3,v4,v5] (.node [v114,v0,v331,v1,v2,v4,v5] (.node [v105,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v114,v0,v1,v2,v4,v5] .nil .nil))) (.node [v327,v0,v1,v2,v3,v4,v5] (.node [v327,v0,v331,v1,v2,v3,v5] (.node [v327,v0,v169,v2,v3,v4,v5] (.node [v1255,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v327,v0,v1,v2,v72,v3,v4] (.node [v327,v0,v1,v121,v2,v3,v4] .nil .nil) .nil)) (.node [v327,v0,v2,v3,v4,v332,v5] (.node [v327,v0,v1,v2,v3,v4,v73] (.node [v327,v0,v1,v2,v3,v4,v117] .nil .nil) .nil) (.node [v409,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v1256,v0,v1,v2,v3,v4,v5] (.node [v1257,v0,v1,v2,v3,v4,v5] (.node [v293,v0,v1,v2,v3,v4,v5] (.node [v293,v0,v569,v1,v2,v3,v4] (.node [v293,v0,v289,v1,v2,v3,v4] (.node [v1258,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v293,v0,v1,v2,v72,v3,v4] (.node [v293,v0,v1,v532,v2,v3,v4] .nil .nil) .nil)) (.node [v293,v0,v2,v3,v4,v5,v568] (.node [v293,v0,v1,v2,v3,v4,v73] (.node [v293,v0,v1,v2,v3,v4,v482] .nil .nil) .nil) (.node [v298,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v112,v0,v1,v2,v3,v4,v5] (.node [v112,v0,v113,v2,v3,v4,v5] (.node [v261,v0,v1,v2,v3,v4,v73] (.node [v261,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v112,v0,v1,v2,v72,v3,v4] (.node [v112,v0,v161,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v112,v113,v1,v2,v3,v4,v5] (.node [v112,v0,v2,v3,v4,v5,v86] (.node [v112,v0,v1,v2,v3,v4,v73] .nil .nil) .nil) (.node [v112,v113,v2,v3,v4,v5] .nil .nil)))) (.node [v1259,v0,v1,v2,v3,v4,v5] (.node [v68,v0,v2,v3,v4,v5] (.node [v115,v0,v2,v3,v4,v5,v107] (.node [v115,v0,v2,v3,v4,v5] (.node [v115,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v68,v0,v1,v2,v3,v4,v5] (.node [v1260,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1261,v0,v1,v2,v3,v4,v5] (.node [v1262,v0,v1,v2,v3,v4,v5] (.node [v68,v0,v2,v3,v4,v5,v65] .nil .nil) .nil) (.node [v1263,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v584,v0,v1,v2,v3,v4,v5] (.node [v122,v0,v1,v2,v3,v4,v5] (.node [v122,v0,v1,v2,v3,v4] (.node [v122,v0,v331,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1264,v0,v1,v2,v3,v4,v5] (.node [v577,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1265,v0,v1,v2,v3,v4,v5] (.node [v128,v0,v1,v2,v3,v4,v5] (.node [v1266,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1267,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v1268,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v106,v0,v1,v249,v2,v3,v4] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v1269,v0,v1,v2,v3,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v45,v0,v1,v2,v170,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v152,v0,v1,v2,v4,v5] (.node [v52,v0,v1,v2,v4,v5,v65] (.node [v52,v0,v1,v2,v72,v3,v4] (.node [v52,v0,v55,v1,v2,v4,v5] (.node [v52,v138,v1,v2,v3,v4,v5] (.node [v583,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v52,v0,v1,v183,v2,v4,v5] (.node [v52,v0,v169,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v52,v0,v1,v2,v3,v4,v5] (.node [v52,v0,v1,v2,v72,v4,v5] (.node [v52,v0,v1,v2,v72,v4] .nil .nil) .nil) (.node [v52,v0,v1,v2,v149,v4,v5] (.node [v52,v0,v1,v2,v3,v4,v73] .nil .nil) .nil))) (.node [v147,v0,v1,v2,v3,v4,v5] (.node [v52,v1,v2,v149,v4,v5] (.node [v52,v1,v2,v3,v149,v4,v5] (.node [v52,v136,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v151,v0,v1,v2,v3,v4,v5] (.node [v1270,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v152,v0,v136,v1,v2,v4,v5] (.node [v153,v0,v1,v2,v3,v4,v5] (.node [v1271,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v152,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v138,v0,v331,v1,v2,v3,v5] (.node [v1272,v0,v1,v2,v3,v4,v5] (.node [v1273,v0,v1,v2,v3,v4,v5] (.node [v1274,v0,v1,v2,v3,v4,v5] (.node [v1275,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1276,v0,v1,v2,v3,v4,v5] (.node [v1277,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v138,v0,v136,v1,v2,v3,v5] (.node [v1278,v0,v1,v2,v3,v4,v5] (.node [v1279,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v138,v0,v238,v1,v2,v3,v4] .nil .nil))) (.node [v138,v0,v1,v2,v3,v330,v5] (.node [v138,v0,v1,v2,v3,v4,v5] (.node [v138,v0,v1,v2,v72,v3,v4] (.node [v138,v0,v1,v334,v2,v3,v5] .nil .nil) .nil) (.node [v138,v0,v1,v2,v3,v4,v73] (.node [v138,v0,v1,v2,v3,v4,v244] .nil .nil) .nil)) (.node [v138,v1,v2,v3,v330,v5] (.node [v138,v1,v2,v3,v4,v330,v5] (.node [v138,v55,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1280,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v1281,v0,v1,v2,v3,v4,v5] (.node [v481,v0,v1,v2,v72,v3,v4] (.node [v1282,v0,v1,v2,v3,v4,v5] (.node [v411,v0,v1,v2,v3,v4,v5] (.node [v375,v0,v1,v2,v3,v4,v5] (.node [v1283,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1284,v0,v1,v2,v3,v4,v5] (.node [v1285,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v481,v0,v569,v1,v2,v3,v4] (.node [v481,v0,v289,v1,v2,v3,v4] (.node [v1286,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v481,v0,v1,v532,v2,v3,v4] .nil .nil))) (.node [v1287,v0,v1,v2,v3,v4,v5] (.node [v481,v0,v1,v2,v3,v4,v73] (.node [v481,v0,v1,v2,v3,v4,v482] (.node [v481,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v481,v1,v2,v3,v4,v482] (.node [v481,v1,v2,v3,v4,v5,v482] .nil .nil) .nil)) (.node [v145,v0,v1,v2,v3,v4,v5] (.node [v1288,v0,v1,v2,v3,v4,v5] (.node [v1289,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v608,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1290,v1,v2,v3,v4,v5] (.node [v6,v0,v1,v2,v3,v4,v5] (.node [v610,v0,v1,v2,v3,v4,v5] (.node [v1291,v0,v1,v2,v3,v4,v5] (.node [v605,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v155,v0,v1,v2,v3,v4,v73] (.node [v155,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v0,v1,v2,v3,v4,v5] (.node [v6,v1,v2,v3,v4,v5,v65] (.node [v6,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v562,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1292,v1,v2,v3,v4,v5] (.node [v0,v526,v1,v2,v3,v4,v5] (.node [v0,v1293,v1,v2,v3,v4,v5] (.node [v0,v1294,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1295,v1,v2,v3,v4,v5] (.node [v0,v1296,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v286,v1,v2,v3,v4,v5] (.node [v0,v1297,v1,v2,v3,v4,v5] (.node [v0,v280,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v278,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v1298,v0,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v1299,v1,v2,v3,v4,v5] (.node [v0,v604,v1,v2,v3,v4,v5] (.node [v0,v389,v1,v2,v3,v4,v5] (.node [v0,v586,v1,v2,v3,v4,v5] (.node [v0,v236,v1,v2,v3,v4,v5] (.node [v0,v236,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v390,v1,v2,v3,v4,v5] (.node [v0,v388,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v457,v1,v2,v3,v4,v5] (.node [v0,v1300,v1,v2,v3,v4,v5] (.node [v0,v625,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1301,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1302,v1,v2,v3,v4,v5] (.node [v0,v464,v1,v2,v72,v3,v4] (.node [v0,v1303,v1,v2,v3,v4,v5] (.node [v0,v462,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1304,v1,v2,v3,v4,v5] (.node [v0,v464,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v55,v1,v2,v3,v4,v73] (.node [v0,v55,v1,v2,v3,v4,v5] (.node [v0,v55,v1,v2,v72,v3,v4] .nil .nil) .nil) (.node [v0,v629,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1305,v1,v2,v3,v4,v5] (.node [v0,v136,v1,v2,v3,v4,v5] (.node [v0,v1306,v1,v2,v3,v4,v5] (.node [v0,v1307,v1,v2,v3,v4,v5] (.node [v0,v1308,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v136,v1,v2,v72,v3,v4] (.node [v0,v1309,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v136,v1,v2,v218,v4,v5] (.node [v0,v136,v1,v2,v3,v4,v73] (.node [v0,v136,v1,v2,v3,v4,v243] .nil .nil) .nil) (.node [v0,v412,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v289,v1,v2,v3,v4,v73] (.node [v0,v289,v1,v2,v3,v4,v5] (.node [v0,v289,v1,v2,v72,v3,v4] (.node [v0,v1310,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v289,v1,v2,v3,v4,v535] (.node [v0,v289,v1,v2,v3,v4,v568] .nil .nil) .nil)) (.node [v0,v92,v1,v2,v72,v3,v4] (.node [v0,v631,v1,v2,v3,v4,v5] (.node [v0,v1311,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v92,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v1312,v1,v2,v3,v4,v5] (.node [v0,v267,v1,v2,v3,v4,v73] (.node [v0,v1313,v1,v2,v3,v4,v5] (.node [v0,v113,v1,v2,v3,v4,v5] (.node [v0,v113,v1,v2,v72,v3,v4] (.node [v0,v92,v1,v162,v3,v4,v5] .nil .nil) .nil) (.node [v0,v113,v2,v162,v3,v4,v5] (.node [v0,v113,v1,v2,v3,v4,v73] .nil .nil) .nil)) (.node [v0,v1314,v1,v2,v3,v4,v5] (.node [v0,v1315,v1,v2,v3,v4,v5] (.node [v0,v79,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v267,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1316,v1,v2,v3,v4,v5] (.node [v0,v1317,v1,v2,v3,v4,v5] (.node [v0,v1318,v1,v2,v3,v4,v5] (.node [v0,v1319,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1320,v1,v2,v3,v4,v5] (.node [v0,v1321,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v238,v1,v2,v3,v4] (.node [v0,v1322,v1,v2,v3,v4,v5] (.node [v0,v1323,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v238,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1324,v1,v2,v3,v4,v5] (.node [v0,v161,v2,v162,v3,v4,v5] (.node [v0,v161,v1,v2,v3,v4,v5] (.node [v0,v161,v1,v2,v72,v3,v4] (.node [v0,v1325,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v161,v1,v162,v3,v4,v5] (.node [v0,v161,v1,v2,v3,v4,v73] .nil .nil) .nil)) (.node [v0,v1326,v1,v2,v3,v4,v5] (.node [v0,v1327,v1,v2,v3,v4,v5] (.node [v0,v161,v162,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1328,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1329,v1,v2,v3,v4,v5] (.node [v0,v1330,v1,v2,v3,v4,v5] (.node [v0,v1331,v1,v2,v3,v4,v5] (.node [v0,v1332,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1333,v1,v2,v3,v4,v5] (.node [v0,v1334,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1335,v1,v2,v3,v4,v5] (.node [v0,v1336,v1,v2,v3,v4,v5] (.node [v0,v442,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v647,v1,v2,v72,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v92,v1,v2,v3,v4,v73] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v0,v236,v136,v1,v2,v3,v4] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v331,v1,v2,v3,v4,v73] (.node [v0,v1337,v1,v2,v3,v4,v5] (.node [v0,v169,v2,v3,v170,v4,v5] (.node [v0,v169,v1,v2,v3,v4,v5] (.node [v0,v169,v1,v2,v72,v3,v4] (.node [v0,v169,v331,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v169,v1,v2,v170,v4,v5] (.node [v0,v169,v1,v2,v3,v4,v73] .nil .nil) .nil)) (.node [v0,v1338,v1,v2,v3,v4,v5] (.node [v0,v1339,v1,v2,v3,v4,v5] (.node [v0,v169,v2,v170,v4,v5] .nil .nil) .nil) (.node [v0,v651,v1,v2,v3,v4,v5] (.node [v0,v1340,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1341,v1,v2,v3,v4,v5] (.node [v0,v159,v1,v2,v3,v4,v5] (.node [v0,v1342,v1,v2,v3,v4,v5] (.node [v0,v1343,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1344,v1,v2,v3,v4,v5] (.node [v0,v159,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v331,v1,v2,v3,v4,v5] (.node [v0,v331,v1,v2,v72,v3,v4] (.node [v0,v1345,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v331,v1,v2,v3,v4,v125] .nil .nil)))) (.node [v0,v1346,v1,v2,v3,v4,v5] (.node [v0,v1347,v1,v2,v3,v4,v5] (.node [v0,v331,v2,v3,v4,v332,v5] (.node [v0,v331,v1,v2,v124,v4,v5] (.node [v0,v331,v1,v2,v3,v332,v5] .nil .nil) .nil) (.node [v0,v555,v1,v2,v3,v4,v5] (.node [v0,v331,v2,v3,v332,v5] .nil .nil) .nil)) (.node [v0,v1348,v1,v2,v3,v4,v5] (.node [v0,v414,v1,v2,v3,v4,v5] (.node [v0,v384,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1349,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v569,v1,v2,v3,v4,v73] (.node [v0,v569,v1,v2,v3,v4,v5] (.node [v0,v569,v1,v2,v72,v3,v4] (.node [v0,v1350,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v569,v1,v2,v3,v4,v535] (.node [v0,v569,v1,v2,v3,v4,v568] .nil .nil) .nil)) (.node [v0,v1351,v1,v2,v3,v4,v5] (.node [v0,v569,v2,v3,v4,v568] (.node [v0,v569,v2,v3,v4,v5,v568] .nil .nil) .nil) (.node [v0,v1352,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v1,v302,v2,v3,v4,v5] (.node [v0,v14,v1,v2,v3,v4,v5] (.node [v0,v667,v1,v2,v3,v4,v5] (.node [v0,v1353,v1,v2,v3,v4,v5] (.node [v0,v665,v1,v2,v3,v4,v5] (.node [v0,v666,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1354,v1,v2,v3,v4,v5] (.node [v0,v1355,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v110,v2,v3,v4,v5] (.node [v0,v110,v1,v2,v3,v4,v5] (.node [v0,v667,v1,v2,v3,v4,v73] .nil .nil) .nil) (.node [v0,v110,v2,v3,v4,v5,v107] .nil .nil))) (.node [v0,v1,v1356,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] (.node [v0,v14,v2,v3,v4,v5,v65] (.node [v0,v14,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1357,v2,v3,v4,v5] (.node [v0,v1,v1358,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v295,v2,v3,v4,v5] (.node [v0,v1,v1359,v2,v3,v4,v5] (.node [v0,v1,v1360,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1361,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v469,v2,v3,v4,v5] (.node [v0,v1,v393,v2,v3,v4,v5] (.node [v0,v1,v121,v2,v3,v4,v5] (.node [v0,v1,v121,v2,v3,v4] (.node [v0,v1,v1362,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1363,v2,v3,v4,v5] (.node [v0,v1,v392,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1364,v2,v3,v4,v5] (.node [v0,v1,v1365,v2,v3,v4,v5] (.node [v0,v1,v441,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1366,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v249,v2,v3,v4,v5] (.node [v0,v1,v1367,v2,v3,v4,v5] (.node [v0,v1,v1368,v2,v3,v4,v5] (.node [v0,v1,v1369,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v249,v2,v3,v4] (.node [v0,v1,v1370,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v131,v2,v3,v4] (.node [v0,v1,v1371,v2,v3,v4,v5] (.node [v0,v1,v1372,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v131,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v283,v1,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v1373,v2,v3,v4,v5] (.node [v0,v1,v183,v3,v184,v4,v5] (.node [v0,v1,v183,v334,v3,v4,v5] (.node [v0,v1,v1374,v2,v3,v4,v5] (.node [v0,v1,v504,v2,v3,v4,v5] (.node [v0,v1,v1375,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v708,v2,v3,v4,v5] (.node [v0,v1,v708,v2,v72,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v183,v2,v3,v4,v73] (.node [v0,v1,v183,v2,v3,v4,v5] (.node [v0,v1,v183,v2,v72,v3,v4] .nil .nil) .nil) (.node [v0,v1,v183,v2,v184,v4,v5] .nil .nil))) (.node [v0,v1,v1376,v2,v3,v4,v5] (.node [v0,v1,v1377,v2,v3,v4,v5] (.node [v0,v1,v1378,v2,v3,v4,v5] (.node [v0,v1,v183,v184,v4,v5] .nil .nil) .nil) (.node [v0,v1,v715,v2,v3,v4,v5] (.node [v0,v1,v1379,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v182,v2,v3,v4,v5] (.node [v0,v1,v1380,v2,v3,v4,v5] (.node [v0,v1,v1381,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v182,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v516,v2,v3,v4,v5] (.node [v0,v1,v334,v2,v3,v4,v73] (.node [v0,v1,v334,v2,v72,v3,v4] (.node [v0,v1,v1382,v2,v3,v4,v5] (.node [v0,v1,v1383,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v334,v2,v3,v4,v102] (.node [v0,v1,v334,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v334,v3,v4,v335,v5] (.node [v0,v1,v334,v2,v101,v4,v5] (.node [v0,v1,v334,v2,v3,v335,v5] .nil .nil) .nil) (.node [v0,v1,v334,v3,v335,v5] .nil .nil))) (.node [v0,v1,v1384,v2,v3,v4,v5] (.node [v0,v1,v417,v2,v3,v4,v5] (.node [v0,v1,v381,v2,v3,v4,v5] (.node [v0,v1,v1385,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1386,v2,v3,v4,v5] (.node [v0,v1,v1387,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v532,v2,v3,v4,v5] (.node [v0,v1,v532,v2,v72,v3,v4] (.node [v0,v1,v1388,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v532,v2,v3,v4,v568] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v1389,v3,v4,v5] (.node [v0,v1,v1390,v2,v3,v4,v5] (.node [v0,v1,v275,v2,v3,v4,v5] (.node [v0,v1,v532,v3,v4,v535] (.node [v0,v1,v532,v3,v4,v5,v535] (.node [v0,v1,v532,v2,v3,v4,v73] .nil .nil) .nil) (.node [v0,v1,v1391,v2,v3,v4,v5] (.node [v0,v1,v1392,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1393,v2,v3,v4,v5] (.node [v0,v1,v728,v2,v3,v4,v5] (.node [v0,v1,v724,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1394,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v7,v2,v3,v4,v5] (.node [v0,v1,v89,v2,v3,v4,v5] (.node [v0,v1,v730,v2,v3,v4,v73] (.node [v0,v1,v730,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v89,v3,v4,v5,v86] (.node [v0,v1,v89,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v7,v3,v4,v5,v65] (.node [v0,v1,v7,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1395,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1396,v3,v4,v5] (.node [v0,v1,v2,v313,v3,v4,v5] (.node [v0,v1,v2,v1397,v3,v4,v5] (.node [v0,v1,v2,v1398,v3,v4,v5] (.node [v0,v1,v2,v1399,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1400,v3,v4,v5] (.node [v0,v1,v2,v309,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v97,v3,v4,v5] (.node [v0,v1,v2,v97,v3,v4] (.node [v0,v1,v2,v1401,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v395,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v475,v3,v4,v5] (.node [v0,v1,v2,v1402,v3,v4,v5] (.node [v0,v1,v2,v443,v3,v4,v5] (.node [v0,v1,v2,v398,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1403,v3,v4,v5] (.node [v0,v1,v2,v1404,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1405,v3,v4,v5] (.node [v0,v1,v2,v1406,v3,v4,v5] (.node [v0,v1,v2,v1407,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1408,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v532,v2,v3,v4,v535] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v657,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v647,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v772,v72,v3,v4] (.node [v0,v1,v2,v769,v3,v4,v5] (.node [v0,v1,v2,v726,v3,v4,v5] (.node [v0,v1,v2,v1409,v3,v4,v5] (.node [v0,v1,v2,v1410,v3,v4,v5] (.node [v0,v1,v2,v253,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v130,v3,v4,v5] (.node [v0,v1,v2,v130,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v1411,v3,v4,v5] (.node [v0,v1,v2,v547,v3,v4,v5] (.node [v0,v1,v2,v1412,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1413,v3,v4,v5] (.node [v0,v1,v2,v1414,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v229,v3,v4,v5] (.node [v0,v1,v2,v1415,v3,v4,v5] (.node [v0,v1,v2,v1416,v3,v4,v5] (.node [v0,v1,v2,v1417,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1418,v3,v4,v5] (.node [v0,v1,v2,v1419,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v162,v3,v4,v5] (.node [v0,v1,v2,v162,v72,v3,v4] (.node [v0,v1,v2,v233,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v162,v3,v4,v73] .nil .nil)))) (.node [v0,v1,v2,v420,v3,v4,v5] (.node [v0,v1,v2,v158,v3,v5,v65] (.node [v0,v1,v2,v158,v3,v4,v5] (.node [v0,v1,v2,v158,v72,v3,v4] (.node [v0,v1,v2,v772,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v158,v3,v4,v73] (.node [v0,v1,v2,v158,v3,v4,v76] .nil .nil) .nil)) (.node [v0,v1,v2,v189,v3,v4] (.node [v0,v1,v2,v158,v5,v65] (.node [v0,v1,v2,v158,v4,v5,v65] .nil .nil) .nil) (.node [v0,v1,v2,v189,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1420,v3,v4,v5] (.node [v0,v1,v2,v1421,v3,v4,v5] (.node [v0,v1,v2,v1422,v3,v4,v5] (.node [v0,v1,v2,v1423,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1424,v3,v4,v5] (.node [v0,v1,v2,v191,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v72,v3,v257,v4] (.node [v0,v1,v2,v72,v3,v3,v4] (.node [v0,v1,v2,v72,v72,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v72,v3,v149,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v72,v4,v493] (.node [v0,v1,v2,v72,v3,v4,v568] (.node [v0,v1,v2,v72,v3,v4,v330] (.node [v0,v1,v2,v72,v3,v184,v4] (.node [v0,v1,v2,v72,v3,v709,v4] (.node [v0,v1,v2,v72,v3,v170,v4] .nil .nil) .nil) (.node [v0,v1,v2,v72,v3,v4] (.node [v0,v1,v2,v72,v3,v454,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v72,v3,v4,v5] (.node [v0,v1,v2,v72,v3,v4,v335] (.node [v0,v1,v2,v72,v3,v4,v332] .nil .nil) .nil) (.node [v0,v1,v2,v72,v3,v4,v482] .nil .nil))) (.node [v0,v1,v2,v72,v3,v4,v86] (.node [v0,v1,v2,v72,v3,v4,v10] (.node [v0,v1,v2,v72,v3,v4,v493] (.node [v0,v1,v2,v72,v3,v4,v535] .nil .nil) .nil) (.node [v0,v1,v2,v72,v3,v4,v107] (.node [v0,v1,v2,v72,v3,v4,v73] .nil .nil) .nil)) (.node [v0,v1,v2,v72,v3,v10] (.node [v0,v1,v2,v72,v3,v5,v10] (.node [v0,v1,v2,v72,v3,v4,v65] .nil .nil) .nil) (.node [v0,v1,v2,v72,v4,v5,v493] .nil .nil)))) (.node [v0,v1,v2,v339,v3,v4,v5] (.node [v0,v1,v2,v146,v3,v4,v5] (.node [v0,v1,v2,v333,v3,v4,v5] (.node [v0,v1,v2,v67,v3,v4,v5] (.node [v0,v1,v2,v67,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v337,v3,v4,v5] (.node [v0,v1,v2,v338,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v336,v3,v4,v5] (.node [v0,v1,v2,v146,v4,v5,v482] (.node [v0,v1,v2,v146,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v340,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v108,v4,v5,v107] (.node [v0,v1,v2,v8,v3,v4,v73] (.node [v0,v1,v2,v8,v3,v4,v5] (.node [v0,v1,v2,v8,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v108,v4,v5] (.node [v0,v1,v2,v108,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v87,v4,v5,v86] (.node [v0,v1,v2,v87,v4,v5] (.node [v0,v1,v2,v87,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v72,v3,v648,v4] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1075,v4,v5] (.node [v0,v1,v2,v3,v782,v4,v5] (.node [v0,v1,v2,v3,v342,v4,v5] (.node [v0,v1,v2,v3,v217,v4,v5] (.node [v0,v1,v2,v3,v1425,v4,v5] (.node [v0,v1,v2,v3,v1426,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v343,v4,v5] (.node [v0,v1,v2,v3,v341,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v100,v4] (.node [v0,v1,v2,v3,v1427,v4,v5] (.node [v0,v1,v2,v3,v344,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v100,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v123,v4,v5] (.node [v0,v1,v2,v3,v517,v4,v5] (.node [v0,v1,v2,v3,v1428,v4,v5] (.node [v0,v1,v2,v3,v1429,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v123,v4] (.node [v0,v1,v2,v3,v1430,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1431,v4,v5] (.node [v0,v1,v2,v3,v1432,v4,v5] (.node [v0,v1,v2,v3,v784,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v554,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v245,v149,v4] (.node [v0,v1,v2,v3,v222,v4,v5] (.node [v0,v1,v2,v3,v216,v4,v5] (.node [v0,v1,v2,v3,v246,v4,v5] (.node [v0,v1,v2,v3,v246,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v209,v4,v5] (.node [v0,v1,v2,v3,v218,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1433,v4,v5] (.node [v0,v1,v2,v3,v1434,v4,v5] (.node [v0,v1,v2,v3,v1435,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1436,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v585,v4,v5] (.node [v0,v1,v2,v3,v257,v4,v5] (.node [v0,v1,v2,v3,v245,v4,v5] (.node [v0,v1,v2,v3,v245,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v587,v4,v5] (.node [v0,v1,v2,v3,v785,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v149,v4,v73] (.node [v0,v1,v2,v3,v149,v4,v5] (.node [v0,v1,v2,v3,v589,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1437,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v454,v4,v5] (.node [v0,v1,v2,v3,v1087,v4,v5] (.node [v0,v1,v2,v3,v221,v4,v5] (.node [v0,v1,v2,v3,v127,v4] (.node [v0,v1,v2,v3,v127,v170,v4] (.node [v0,v1,v2,v3,v1438,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v648,v4,v5] (.node [v0,v1,v2,v3,v127,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v170,v4,v5] (.node [v0,v1,v2,v3,v124,v4,v5] (.node [v0,v1,v2,v3,v649,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v170,v4,v73] .nil .nil))) (.node [v0,v1,v2,v3,v219,v4,v5] (.node [v0,v1,v2,v3,v104,v4] (.node [v0,v1,v2,v3,v104,v184,v4] (.node [v0,v1,v2,v3,v1439,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v709,v4,v5] (.node [v0,v1,v2,v3,v104,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v184,v4,v5] (.node [v0,v1,v2,v3,v101,v4,v5] (.node [v0,v1,v2,v3,v713,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v184,v4,v73] .nil .nil)))) (.node [v0,v1,v2,v3,v884,v4,v5] (.node [v0,v1,v2,v3,v882,v4,v5] (.node [v0,v1,v2,v3,v454,v73] (.node [v0,v1,v2,v3,v454,v5,v73] (.node [v0,v1,v2,v3,v454,v4,v73] .nil .nil) .nil) (.node [v0,v1,v2,v3,v268,v4,v5] (.node [v0,v1,v2,v3,v1440,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v880,v4,v5] (.node [v0,v1,v2,v3,v883,v4,v5] (.node [v0,v1,v2,v3,v881,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v885,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v88,v5] (.node [v0,v1,v2,v3,v109,v5] (.node [v0,v1,v2,v3,v109,v4,v5] (.node [v0,v1,v2,v3,v879,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v88,v4,v5] (.node [v0,v1,v2,v3,v109,v5,v107] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v4,v73] (.node [v0,v1,v2,v3,v4,v4,v5] (.node [v0,v1,v2,v3,v88,v5,v86] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1441,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1083,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v1442,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1443,v5] (.node [v0,v1,v2,v3,v4,v518,v5] (.node [v0,v1,v2,v3,v4,v193] (.node [v0,v1,v2,v3,v4,v1058,v5] (.node [v0,v1,v2,v3,v4,v421,v5] (.node [v0,v1,v2,v3,v4,v1444,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1059,v5] (.node [v0,v1,v2,v3,v4,v1057,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1445,v5] (.node [v0,v1,v2,v3,v4,v1446,v5] (.node [v0,v1,v2,v3,v4,v193,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v423,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1447,v5] (.node [v0,v1,v2,v3,v4,v1448,v5] (.node [v0,v1,v2,v3,v4,v1449,v5] (.node [v0,v1,v2,v3,v4,v1450,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v560,v5] (.node [v0,v1,v2,v3,v4,v422,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v419,v5] (.node [v0,v1,v2,v3,v4,v1063,v5] (.node [v0,v1,v2,v3,v4,v1451,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1452,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1453,v5] (.node [v0,v1,v2,v3,v4,v601,v5] (.node [v0,v1,v2,v3,v4,v1454,v5] (.node [v0,v1,v2,v3,v4,v1455,v5] (.node [v0,v1,v2,v3,v4,v1456,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v425,v5] (.node [v0,v1,v2,v3,v4,v1457,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v330,v5] (.node [v0,v1,v2,v3,v4,v192,v5] (.node [v0,v1,v2,v3,v4,v602,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v330,v73] .nil .nil))) (.node [v0,v1,v2,v3,v4,v332,v5] (.node [v0,v1,v2,v3,v4,v424,v5] (.node [v0,v1,v2,v3,v4,v1458,v5] (.node [v0,v1,v2,v3,v4,v1459,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v660,v5] (.node [v0,v1,v2,v3,v4,v659,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1460,v5] (.node [v0,v1,v2,v3,v4,v1461,v5] (.node [v0,v1,v2,v3,v4,v332,v73] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v426,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v103] (.node [v0,v1,v2,v3,v4,v75] (.node [v0,v1,v2,v3,v4,v240,v5] (.node [v0,v1,v2,v3,v4,v335,v73] (.node [v0,v1,v2,v3,v4,v335,v5] (.node [v0,v1,v2,v3,v4,v720,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v240] (.node [v0,v1,v2,v3,v4,v1462,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v255,v5] (.node [v0,v1,v2,v3,v4,v255] (.node [v0,v1,v2,v3,v4,v240,v107] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v255,v86] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1463] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v75,v65] (.node [v0,v1,v2,v3,v4,v75,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1464] (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v241] (.node [v0,v1,v2,v3,v4,v5,v1465] (.node [v0,v1,v2,v3,v4,v5,v1466] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v126] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1467] (.node [v0,v1,v2,v3,v4,v5,v1468] (.node [v0,v1,v2,v3,v4,v5,v254] (.node [v0,v1,v2,v3,v4,v5,v135] (.node [v0,v1,v2,v3,v4,v5,v74] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v82] (.node [v0,v1,v2,v3,v4,v5,v1469] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1470] (.node [v0,v1,v2,v3,v4,v5,v251] (.node [v0,v1,v2,v3,v4,v5,v134] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v117] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1471] (.node [v0,v1,v2,v3,v4,v5,v606] (.node [v0,v1,v2,v3,v4,v5,v244] (.node [v0,v1,v2,v3,v4,v5,v787] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v482] (.node [v0,v1,v2,v3,v4,v5,v607] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1472] (.node [v0,v1,v2,v3,v4,v5,v1473] (.node [v0,v1,v2,v3,v4,v5,v243] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1474] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v718,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1475] (.node [v0,v1,v2,v3,v4,v5,v493] (.node [v0,v1,v2,v3,v4,v5,v725] (.node [v0,v1,v2,v3,v4,v5,v568] (.node [v0,v1,v2,v3,v4,v5,v664] (.node [v0,v1,v2,v3,v4,v5,v125] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v102] (.node [v0,v1,v2,v3,v4,v5,v1476] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v76] (.node [v0,v1,v2,v3,v4,v5,v1477] (.node [v0,v1,v2,v3,v4,v5,v535] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v786] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v668] (.node [v0,v1,v2,v3,v4,v5,v1478] (.node [v0,v1,v2,v3,v4,v5,v1479] (.node [v0,v1,v2,v3,v4,v5,v1480] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v73] (.node [v0,v1,v2,v3,v4,v5,v10] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v107] (.node [v0,v1,v2,v3,v4,v5,v129] (.node [v0,v1,v2,v3,v4,v5,v731] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v86] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1481] (.node [v0,v1,v2,v3,v4,v5,v1482] (.node [v0,v1,v2,v3,v4,v5,v1483] (.node [v0,v1,v2,v3,v4,v5,v65] (.node [v0,v1,v2,v3,v4,v5,v1484] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1485] (.node [v0,v1,v2,v3,v4,v5,v1486] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1487] (.node [v0,v1,v2,v3,v4,v5,v609] (.node [v0,v1,v2,v3,v4,v5,v1488] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1489] .nil .nil))) (.node [v0,v1,v2,v3,v4,v74] (.node [v0,v1,v2,v3,v4,v241] (.node [v0,v1,v2,v3,v4,v5,v813] (.node [v0,v1,v2,v3,v4,v5,v1490] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v103] (.node [v0,v1,v2,v3,v4,v126] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v82] (.node [v0,v1,v2,v3,v4,v254] (.node [v0,v1,v2,v3,v4,v135] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v134] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v73,v813] (.node [v0,v1,v2,v3,v4,v76] (.node [v0,v1,v2,v3,v4,v243] (.node [v0,v1,v2,v3,v4,v482,v568] (.node [v0,v1,v2,v3,v4,v244] (.node [v0,v1,v2,v3,v4,v117] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v482,v73] (.node [v0,v1,v2,v3,v4,v482,v535] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v102] (.node [v0,v1,v2,v3,v4,v568,v73] (.node [v0,v1,v2,v3,v4,v125] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v535,v73] .nil .nil))) (.node [v0,v1,v2,v3,v4,v73,v731] (.node [v0,v1,v2,v3,v4,v73] (.node [v0,v1,v2,v3,v4,v10] (.node [v0,v1,v2,v3,v4,v493,v73] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v73,v668] (.node [v0,v1,v2,v3,v4,v73,v73] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v73,v65] (.node [v0,v1,v2,v3,v4,v73,v86] (.node [v0,v1,v2,v3,v4,v73,v107] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v73,v609] .nil .nil)))) (.node [v0,v1,v162,v3,v4,v5,v107] (.node [v0,v1,v2,v124,v4,v5] (.node [v0,v1,v2,v3,v10] (.node [v0,v1,v2,v3,v5,v73,v65] (.node [v0,v1,v2,v3,v5,v10] .nil .nil) .nil) (.node [v0,v1,v2,v218,v4,v5] (.node [v0,v1,v2,v3,v73,v65] .nil .nil) .nil)) (.node [v0,v1,v2,v184,v4,v5,v65] (.node [v0,v1,v2,v101,v4,v5] (.node [v0,v1,v2,v170,v4,v5,v65] .nil .nil) .nil) (.node [v0,v1,v229,v3,v4,v5] .nil .nil))) (.node [v289,v1,v2,v3,v4,v5,v482] (.node [v55,v136,v1,v2,v3,v4,v5] (.node [v0,v2,v162,v3,v4,v5,v86] (.node [v0,v2,v233,v3,v4,v5] .nil .nil) .nil) (.node [v136,v1,v2,v3,v4,v330,v5] (.node [v55,v1,v2,v3,v149,v4,v5] .nil .nil) .nil)) (.node [v79,v1,v2,v3,v4,v5] (.node [v113,v1,v2,v3,v4,v5,v86] (.node [v92,v1,v2,v3,v4,v5,v107] .nil .nil) .nil) (.node [v79,v1,v2,v3,v4,v5,v65] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v251] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1491] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1492,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v2,v253,v3,v4] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v583,v0,v1,v2,v72,v3,v4] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v265,v0,v1,v2,v3,v4,v5] (.node [v322,v0,v1,v2,v3,v4,v5] (.node [v21,v0,v1,v2,v3,v4,v5] (.node [v299,v0,v1,v2,v3,v4,v5] (.node [v292,v0,v1,v2,v3,v4,v5] (.node [v277,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v21,v0,v1,v2,v3,v4] .nil .nil)) (.node [v324,v0,v1,v2,v3,v4,v5] (.node [v369,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v326,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v53,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4] .nil .nil) (.node [v45,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v57,v0,v1,v2,v3,v4,v5] (.node [v59,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v328,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v106,v0,v1,v2,v3,v4,v5] (.node [v323,v0,v1,v2,v3,v4,v5] (.node [v85,v0,v1,v2,v3,v4,v5] (.node [v143,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v58,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v91,v0,v1,v2,v3,v4,v5] (.node [v311,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v144,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v112,v0,v1,v2,v3,v4,v5] (.node [v327,v0,v1,v2,v3,v4,v5] (.node [v60,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v293,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v138,v0,v1,v2,v3,v4,v5] (.node [v52,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v481,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v149,v4,v5] (.node [v0,v569,v1,v2,v3,v4,v5] (.node [v0,v113,v1,v2,v3,v4,v5] (.node [v0,v289,v1,v2,v3,v4,v5] (.node [v0,v136,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v92,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v169,v1,v2,v3,v4,v5] (.node [v0,v161,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v331,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v162,v3,v4,v5] (.node [v0,v1,v334,v2,v3,v4,v5] (.node [v0,v1,v183,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v532,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v72,v3,v4] (.node [v0,v1,v2,v158,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v72,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v568] (.node [v0,v1,v2,v3,v4,v330,v5] (.node [v0,v1,v2,v3,v184,v4,v5] (.node [v0,v1,v2,v3,v170,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v454,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v335,v5] (.node [v0,v1,v2,v3,v4,v332,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v482] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v107] (.node [v0,v1,v2,v3,v4,v5,v493] (.node [v0,v1,v2,v3,v4,v5,v535] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v73] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v65] (.node [v0,v1,v2,v3,v4,v5,v86] .nil .nil) (.node [v0,v1,v2,v3,v4,v73] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v55,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [9, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3941132800 * 2 ^ 32 + 3941115904) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123096

open PEqualNP.Outside.L_meta_123096 in
theorem PEqualNP.Outside.L_meta_123096 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132800 * 2 ^ 32 + 3941115904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132800 * 2 ^ 32 + 3941115904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3941132800 * 2 ^ 32 + 3941115904) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

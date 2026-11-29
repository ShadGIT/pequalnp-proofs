import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_89812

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

def v0 : W := 0x3e1f87ff87ffff0c1b06db036db6
def v1 : W := 0xd1e3f8fffb8e3891c2f0b6f38e38
def v2 : W := 0xe1fc7f1c7c0fff61b46d1c6c0b6d
def v3 : W := 0xfe007fe07ff03ffa005be05ed01b
def v4 : W := 0xffff80007fffc0f76f80003db6c0
def v5 : W := 0xffffffff800000fefdbf6d800000
def v6 : W := 0xd1e3f8fffb800090c0b024908000
def v7 : W := 0xe1fc7f007c0fff612449006c0249
def v8 : W := 0xfe0000007ff000f20000001c9000
def v9 : W := 0x1ffffe0000fff0d6fdbe06366db
def v10 : W := 0xffe3f8fffff000f2c0b0249c9000
def v11 : W := 0x7fff80003f089076ffc2493e
def v12 : W := 0xd1e3f8ff80000090c0b024800000
def v13 : W := 0xe1fc7f1c7c0fff0190641c600b2c
def v14 : W := 0x7b8e3801024092738e38
def v15 : W := 0xc1e007fff8003ffb7486db3edb76
def v16 : W := 0x301f87e38781c7f0769daa9f8555
def v17 : W := 0x1ffc00fc03ffc09bb436fc32db76
def v18 : W := 0x1e03ff1c03f03f96dbed1c51bdad
def v19 : W := 0x2fe3871f847e076bc2ab56ad5e23
def v20 : W := 0x2e1c78ff8471f866ad70b6ce38f8
def v21 : W := 0xe1fc00007c0fc0612400002c0240
def v22 : W := 0xfe007f007ff03ff20049005c9009
def v23 : W := 0xe0007f007c003f600049004c0009
def v24 : W := 0xfffc00007fffc0f32400003c9240
def v25 : W := 0xc01ff81ff80fc0f61b5d3b5dbdad
def v26 : W := 0x7ffff8010240927fbef8
def v27 : W := 0x7f8fff010240927f8f7d
def v28 : W := 0xeffc7f007c71c79dd9f66df0e38e
def v29 : W := 0xdfe3f8e3fbf0006daf6bc76f66db
def v30 : W := 0x7ffe3f010240927fde3b
def v31 : W := 0x7ffc00003f08907ffc42493f
def v32 : W := 0x7fffff0102409273efbe
def v33 : W := 0x7fffff010240926f6fff
def v34 : W := 0x7fff80003f08906fdf42493f
def v35 : W := 0x1ff801f800fc005dba41fa12fa4
def v36 : W := 0x7fffffffc009923f6dbdb6c0
def v37 : W := 0x2e1c07000471c06e3d0f490c30c0
def v38 : W := 0xfe007fe07ff03f980052e052c01a
def v39 : W := 0xd1e3f8fffb8e0091c2b024b18600
def v40 : W := 0x1ff801f800fc005bf241f212fe4
def v41 : W := 0x1ff801c000fc005ffa41c212fe4
def v42 : W := 0xffff80007fffc0954b800031a680
def v43 : W := 0x1e0380e003f0009e4b92e013f492
def v44 : W := 0x1ff801ffff03f04fde48dded01b
def v45 : W := 0xd1e3f8fffb803890c0f0a4d28018
def v46 : W := 0x2e1c07000470076e3d0f490c5003
def v47 : W := 0x1ffffff8000000cfdbf6d800000
def v48 : W := 0xfffffffffff000fefdbf6d9c9000
def v49 : W := 0x2e1c07000471c76c3d0f490c61c7
def v50 : W := 0x1e0380e383f0009c4b92e393e492
def v51 : W := 0x100380ff838e3800020092030c30
def v52 : W := 0x1e0380e3fc0fff9f49d271ec0b6d
def v53 : W := 0xd1e3f8fff80e3891c0f034e00a28
def v54 : W := 0x2e1c07000401c76e3d0f490c0145
def v55 : W := 0x201c071c040fff00100418000924
def v56 : W := 0xffffffffffffff0d9b66df636fbe
def v57 : W := 0xfe007fe07ff03f68004bc04e401b
def v58 : W := 0xffffffff8000006cbd2f4d000000
def v59 : W := 0xd1e3f8fffb8e3801826096630e38
def v60 : W := 0xffff80007fffc0652f00002d26c0
def v61 : W := 0x2e1c78ffffffc067af3024bdb6c0
def v62 : W := 0x2e1c07007fffff0d1b46db73efbe
def v63 : W := 0xc1e0780078000091c0f024f08208
def v64 : W := 0x2e1c07007b8e386f3f4fdb738e38
def v65 : W := 0x2e1c07007fffff6f3f4fdb73efbe
def v66 : W := 0xfffff8ff800000f6edb024800000
def v67 : W := 0xd1e3ffff80000098d0bf6d800000
def v68 : W := 0xffffffff8471c0fefdbf6d8c30c0
def v69 : W := 0xffffffff847007fefdbf6d8c5003
def v70 : W := 0xffe3ffff800000fac0bb64800000
def v71 : W := 0xd1fff8ff80000094fdb42d800000
def v72 : W := 0xdfe3f8ff8000009ec9b265800000
def v73 : W := 0x2fe3871ffff03f6ac0ebc4ded01b
def v74 : W := 0xf1ffffff800000f0f4bd2c800000
def v75 : W := 0xfe007fe07ff03f080042c042401a
def v76 : W := 0xc1fc7f1c780fff01b46d1c600b6d
def v77 : W := 0x3e0007e007f03f080002c0024012
def v78 : W := 0xfe1fffffffffff9c1b56fb53edbe
def v79 : W := 0x301f87e3fc0ffff174dd38ec0b6d
def v80 : W := 0xffffffff8401c7fefdbf6d8c0145
def v81 : W := 0xc1e0781c780e3801806014600a28
def v82 : W := 0xf1ffffff8401c7f0f4bd2c8c0145
def v83 : W := 0x3e1f800007ffc0040b0000012480
def v84 : W := 0xffff87ffffffff9d5b86db33efb6
def v85 : W := 0xd1e380007b8e0091428000318600
def v86 : W := 0xfffff8ff8471c0f6edb0248c30c0
def v87 : W := 0xd00078e07b8038900050a0528018
def v88 : W := 0xffe3ffff847007fac0bb648c5003
def v89 : W := 0xcfe0781c787e380d896255606aaa
def v90 : W := 0xdfff80007bffc0976f800031b6c0
def v91 : W := 0xde007fe07bf03f9a005be052d01b
def v92 : W := 0xe1fc7f1c7c0fff01b4641c600b6c
def v93 : W := 0xe1fc7f1c7c0fff01906d1c600b2d
def v94 : W := 0xe1fc7f1c7c0fff61b46d1c600b2c
def v95 : W := 0xffff80007fffc0f76f800031a680
def v96 : W := 0xfe007fe07ff03ffa005be052c01a
def v97 : W := 0xfe007fe07ff03f98005be052c01b
def v98 : W := 0xfe007fe07ff03f9a0052e052d01a
def v99 : W := 0xffff80007fffc0956f800031a6c0
def v100 : W := 0xffff80007fffc0050b0000212680
def v101 : W := 0xffff80007fffc0974b800031b680
def v102 : W := 0xd1e3f8fff8000090c0b024800000
def v103 : W := 0xd1e3f8ff84700790c0b0248c5003
def v104 : W := 0xd1e3f8ff8401c790c0b0248c0145
def v105 : W := 0xd1e3f8ff800000f2e4b924800000
def v106 : W := 0xd1e3f8ff8471c090c0b0248c30c0
def v107 : W := 0xffffffe07fffffff6fdbe07ff6db
def v108 : W := 0xe1fc7f1c0401c760b42d0c0c0145
def v109 : W := 0xd1e3f8fff8000090c0b024908000
def v110 : W := 0xfe00001c7ff000f290241c1c9924
def v111 : W := 0xfffc00007fffc0612400002c0240
def v112 : W := 0xffff80000471c0f66d80000c30c0
def v113 : W := 0xfe007f007ff03f600049004c0009
def v114 : W := 0xe003ff007c003f644bc9004d2489
def v115 : W := 0xe1fc00e07c0fc0692412e02e4252
def v116 : W := 0xe1fc7f1c0781c760b62d8e1f8555
def v117 : W := 0xffe3fffffff03ffac0fbe4ded01b
def v118 : W := 0xfffff8e07fffc0f76f90203db6c0
def v119 : W := 0xffff80000471f8f66dc0924e38f8
def v120 : W := 0xfe007fe0047e07fb021b722d5e23
def v121 : W := 0xffe3ffe07ff03ffa40dbe05ed01b
def v122 : W := 0xfffff8ffffffc0f7efb024bdb6c0
def v123 : W := 0x3e1f87ffffffff0d1b46db73efbe
def v124 : W := 0xd1e3f8fff8000091c0f024f08208
def v125 : W := 0x3e1f87fffc71c70d19464970e38e
def v126 : W := 0xc1e0780007fffff2e6b9b6836db6
def v127 : W := 0xd1e3f8ffffffff91c2f0b6f3efbe
def v128 : W := 0xeffc7f0007ffff9cdbb6ff836db6
def v129 : W := 0xffffffff8000009cd9b66d800000
def v130 : W := 0xffffffff8471c7fefdbf6d806186
def v131 : W := 0xfe007fe0047007fa001b600c5003
def v132 : W := 0x7ffff00020092036db6
def v133 : W := 0x401c7000000000c0145
def v134 : W := 0xe0001020012210e20
def v135 : W := 0x622400000c1040
def v136 : W := 0x620009000c1001
def v137 : W := 0x602409000c0041
def v138 : W := 0x3800004092420838
def v139 : W := 0x3800000020082138410
def v140 : W := 0xe3801024092630e38
def v141 : W := 0x38e3800020092030c30
def v142 : W := 0x471c0000000000c30c0
def v143 : W := 0x47007000000000c5003
def v144 : W := 0x3e1f87ffffffff0d1b46db6f6fff
def v145 : W := 0xc1e07800000000f2e4b924800000
def v146 : W := 0x7b803800004080528018
def v147 : W := 0x780e3801004010600a28
def v148 : W := 0x78000001004000708208
def v149 : W := 0x3e1f87ff8471c70c190649006186
def v150 : W := 0xe1fc7f1c7f8fff61b66d9e7f8f7d
def v151 : W := 0x7b8e0001020000318600
def v152 : W := 0xffff80007ffff8f76fc0927fbef8
def v153 : W := 0xfe007fe07ffe3ffb025bf27fde3b
def v154 : W := 0x7b8e3801024092630e38
def v155 : W := 0x7ff80003f081006db024936
def v156 : W := 0xc1e00000780000f36480003c9240
def v157 : W := 0xffffffffffffff6dbf6fdf6f6fff
def v158 : W := 0x7fe000003f08005be042401b
def v159 : W := 0x1ff8000000fc0056f80002126c0
def v160 : W := 0x7f1c00003f00906d1c40092d
def v161 : W := 0x1e03800003f000964b800011b480
def v162 : W := 0x1e3801f800e0001c2a016a10e20
def v163 : W := 0x2e0007000470076a000b400c5003
def v164 : W := 0x1f801f800fc0041b041b012da4
def v165 : W := 0xc0007800780000f20059205c9009
def v166 : W := 0x1fc001c000fc001b4241c200b64
def v167 : W := 0x1e0000e003f0009a0012e012d012
def v168 : W := 0xffffffffffffff9ddbf6fff3efbe
def v169 : W := 0x100380e3838000904290a2938410
def v170 : W := 0x201c07000401c760340d080c0145
def v171 : W := 0x1e0380e383f0000c0b02c3036492
def v172 : W := 0xc1e0780078000061a469046c0249
def v173 : W := 0x2e1c07000000006e3d0f49000000
def v174 : W := 0x2e1c07000471c70c190649006186
def v175 : W := 0x2e1c07000471c76e3d0f49006186
def v176 : W := 0xffe3fffffffe3ffbc2fbf6ffde3b
def v177 : W := 0xffff87ffffffffff7f86db3ffff6
def v178 : W := 0xfe1ffffffffffffe1b5ffb5ffdbf
def v179 : W := 0xf1ffffffff8ffff1f6fdbeff8f7d
def v180 : W := 0xfffff8fffffff8f7eff0b6ffbef8
def v181 : W := 0xd1e3f8ff80003890c0f0b6c20838
def v182 : W := 0x78ff800038008070b6c20838
def v183 : W := 0x2e1c00000471c0662d00000c30c0
def v184 : W := 0xffffff1c7ffffff7ffed1c7dbfed
def v185 : W := 0xd1e3f8ff838e3890c2b0b6830c30
def v186 : W := 0xd1e3f8ff83800090c2b0a6938410
def v187 : W := 0xfffc7ffc7ffffffbb47ffc7edb7f
def v188 : W := 0x7b8e38010240927f9e39
def v189 : W := 0xd1e3f8fffffe3f91c2f0b6ffde3b
def v190 : W := 0xd1e3f8ffff8fff91c2f0b6ff8f7d
def v191 : W := 0xd1e3f8fffffff891c2f0b6ffbef8
def v192 : W := 0x7b8e38010240927f8e79
def v193 : W := 0x7b8e3f0102409273ce3b
def v194 : W := 0x7b8e389142d0b2f38e38
def v195 : W := 0x7b8e38010240927f9e78
def v196 : W := 0x7b8e3f01024092738f3d
def v197 : W := 0x7b8ff801024092738f7c
def v198 : W := 0x7b8e3f0102409273cf3e
def v199 : W := 0x7b8ff80102409273aef8
def v200 : W := 0x7ff03f000040805ed01b
def v201 : W := 0x7c0fff010040106c0b6d
def v202 : W := 0xe1fc7f1c7fffff61b66d9e6f6fff
def v203 : W := 0x7bfe380102409273eeba
def v204 : W := 0x7bfe380102409273de3a
def v205 : W := 0x7bfe380102409273beb8
def v206 : W := 0x1e0380e38000009e499261800000
def v207 : W := 0x7f8fff01024092738f3c
def v208 : W := 0x7f8ff8010240927f8e78
def v209 : W := 0x7f8e3f010240927f8e39
def v210 : W := 0x7f8fff010240926f0f7d
def v211 : W := 0x1ff801f80000004fda40d800000
def v212 : W := 0x7fffc0010200003db6c0
def v213 : W := 0x7ffe3f0102409273ce3a
def v214 : W := 0x7ffe38010240927f9e38
def v215 : W := 0x7fff80000008903f6d800000
def v216 : W := 0x7ffff80102409273aeb8
def v217 : W := 0x7fffff01024092636fbe
def v218 : W := 0x7b8ff80102409273afbc
def v219 : W := 0xd1e3f8ff800e0091c2b036a10e20
def v220 : W := 0x1c0000000090241c000924
def v221 : W := 0x7fffff010240927ffefb
def v222 : W := 0x7fffff010240927fdf7f
def v223 : W := 0x7fffff010240927fbffd
def v224 : W := 0x7fffff010240927fefff
def v225 : W := 0x7fffff010240927ffffe
def v226 : W := 0x7fffff010240927fffbf
def v227 : W := 0x7fffff010240927fffff
def v228 : W := 0x3e1fffff87ffff0c9b76ffc36dbe
def v229 : W := 0xe0000000080012e0024012
def v230 : W := 0x3e1fffff87ffff0c9b6fdf436dbf
def v231 : W := 0x78fffb8e38018270b6f38e38
def v232 : W := 0xd1e3fffffb8e3f99d2f6fff3cf3e
def v233 : W := 0xe1fc7ffffc0fff69b46fdf6e4b7f
def v234 : W := 0xe1fc7ffc7c0fff69b47ffc6e4b7f
def v235 : W := 0x7ffc00003f08906fdc42493f
def v236 : W := 0xfe007ffc7ff03ffa907ffc5ed93f
def v237 : W := 0x2e1c00007fffc0672f00003db6c0
def v238 : W := 0x7fff80003f089066df42493e
def v239 : W := 0xfe0000007fffc0f30200003db6c0
def v240 : W := 0x78ff80000000803024800000
def v241 : W := 0x7fff80003f08907ffec2493f
def v242 : W := 0x7fff80003f08907ffdc2493f
def v243 : W := 0x7fff80003f08907fffc2493e
def v244 : W := 0x7fff80003f08907fff42493f
def v245 : W := 0x7fff80003f08907fffc2493f
def v246 : W := 0x3fff87ff87ffff0ddba6dfa36fb6
def v247 : W := 0xffffffffffffc0ffffbf6dbdb6c0
def v248 : W := 0xffff8000000000f66d8000000000
def v249 : W := 0x38000000000044b8000012480
def v250 : W := 0x3fff87ff87ffff0dbf26df236ff6
def v251 : W := 0x1e3801f80000000c0a004800000
def v252 : W := 0x2e0007007ff03f6a004bc05ed01b
def v253 : W := 0x1e3ffff80000008d0bf6d800000
def v254 : W := 0x1e3801ffb8e3801c2e096f38e38
def v255 : W := 0xd1fff8fffb8ff895dbf4bff3afbc
def v256 : W := 0x1e3f8ff80000000c0b024800000
def v257 : W := 0xe1ffff1ffc0fff65bf6d1f6d2fed
def v258 : W := 0xe1ffff1c7c0fff65ffed1c6d2fed
def v259 : W := 0x1ff801c000fc005bf241c212fe4
def v260 : W := 0xffff801c7fffc0f7ffa41c3dbfe4
def v261 : W := 0x1ff801f800fc0059b241f212fa4
def v262 : W := 0xfe0000007ff03ff20040805ed01b
def v263 : W := 0x1ff801f800fc005ffa41fa12fa4
def v264 : W := 0x1ff801f800fc005ffa41ea12fe4
def v265 : W := 0x1ff801f800fc005ffa41da12fe4
def v266 : W := 0x1ff801f800fc005ffa41f212fe4
def v267 : W := 0xfe007fe0000000fa001b60000000
def v268 : W := 0x1ff801f800fc005ffa41fa12fe4
def v269 : W := 0xfffffffffff03ffefdffedded01b
def v270 : W := 0x1fff8ff80000004fdb42d800000
def v271 : W := 0x100380e380000090409020800000
def v272 : W := 0x201c07007c0fff61344d186c0b6d
def v273 : W := 0xe0000000070000c090241006082
def v274 : W := 0xdfe3f8fffbfe389dcbf2f7f3eeba
def v275 : W := 0x100380e3fb8e389142d0b2f38e38
def v276 : W := 0x100380ff87ffff00020092036db6
def v277 : W := 0x100380fffb8e3801024092738e38
def v278 : W := 0xfe03ffe07ff03ffe4bdbe05ff49b
def v279 : W := 0x1e007fe07ff03f9a005be05ed01b
def v280 : W := 0xffff80e07fffc0ff6f92e03ff6d2
def v281 : W := 0x3e1f87ff87ffff9c5b96fb93edb6
def v282 : W := 0x100380ff80000000000000000000
def v283 : W := 0xffffffff87ffff9cdbb6ff836db6
def v284 : W := 0xe1fc7f1c00000060b42d0c000000
def v285 : W := 0x1e0380e383f0009e4b92e293f492
def v286 : W := 0x1e0380e383f0009e4b92e193f492
def v287 : W := 0x1e0380e383f0009e4b92e393e492
def v288 : W := 0x1e0380e383f0009e4b92e313f492
def v289 : W := 0x1e0380e383f0009e4b92e393f492
def v290 : W := 0xfffffffffc0ffffffdff7dec0b6d
def v291 : W := 0x1fffffff8000009efdbf6d800000
def v292 : W := 0x1fff80007fffc0976f80003db6c0
def v293 : W := 0x201c00000401c0602400000c0040
def v294 : W := 0x20000700040007600009000c0001
def v295 : W := 0x201c7f1c0401ff60b46d1c4c096d
def v296 : W := 0xeffc7f1c7c7fff6dbd6f5d6c6bef
def v297 : W := 0xeffc7f1c7c0fff6fbd6f5d6c0b6d
def v298 : W := 0x201c07007f8fff61364d9a7f8f7d
def v299 : W := 0x201c071c040fff60340d180c0965
def v300 : W := 0xfe1c7fe07ff03ffe3d5fe95ed01b
def v301 : W := 0x2e000000047000620000000c1000
def v302 : W := 0x21fc071c040fc761b42d1c2c0b65
def v303 : W := 0x2e007fe07ff03f6a005be05ed01b
def v304 : W := 0x2e0007007ffe3f6b024bd27fde3b
def v305 : W := 0x2e007fe004703f6a005be04e501b
def v306 : W := 0x2e1c07000401c06e3d0f490c0040
def v307 : W := 0x2e1c00007ffff8672f40927fbef8
def v308 : W := 0xffff87007fffc0ff7f8f493db6c0
def v309 : W := 0x2e1c07000000006e3d0f490c0041
def v310 : W := 0x2e1c07000000006e3d0f490c1040
def v311 : W := 0x2e1c07000000006e3d0f490c1001
def v312 : W := 0x2e1c07000400076e3d0f490c0001
def v313 : W := 0x2e1c07000401c76c3d0f490c0145
def v314 : W := 0x2e1c07000470006e3d0f490c1000
def v315 : W := 0x2e1c07000471c76e2d0b400c70c3
def v316 : W := 0x3e1f87ff87ffff6c3f0fdb0f6df7
def v317 : W := 0x2e1c07000471c7663d0d080c31c5
def v318 : W := 0x2e1c07000471c76a340f480c5147
def v319 : W := 0xd1e3f8ff80000092c0b024800000
def v320 : W := 0xffffffff8471c7fefdbf6d8c61c7
def v321 : W := 0x2e1c07000471c76e190f490c7187
def v322 : W := 0x2e1c07000471c76e3d0f490c71c7
def v323 : W := 0x2e1c07000471c76e3d0f490c61c7
def v324 : W := 0x2e1c07000471c76e3d0f490c31c5
def v325 : W := 0x2e1c07000471c76e3d06490c71c6
def v326 : W := 0x2e1c07000471c76e3d0f490c5147
def v327 : W := 0x2e1c07000471c76e3d0f490c7187
def v328 : W := 0x2e1c07000471c76e3d0f490c70c3
def v329 : W := 0x2e1c07000471c76e3d0f490c71c6
def v330 : W := 0x2e1c070007ffff0c1b06db036db6
def v331 : W := 0xc1e0780000000090c0b024800000
def v332 : W := 0x2fff80007fffc0676f80003db6c0
def v333 : W := 0x2e1c07007fffff6d3f4fdb6f6fff
def v334 : W := 0xfffffffffb8e38fffffffff38e38
def v335 : W := 0x2fff8000047fc0676f80002d36c0
def v336 : W := 0x301f87ff878fff0012049a030d34
def v337 : W := 0x2fffffff8000006efdbf6d800000
def v338 : W := 0x3e0007e007f007fa001be01ed013
def v339 : W := 0xfe1fffffffffff6c1b4fdb4f6dbf
def v340 : W := 0x3e1f87ff87ffff081206da034d36
def v341 : W := 0x3e1f800007f1c0f66f80001db4c0
def v342 : W := 0x3e007fe07ff03f08005be05ed01b
def v343 : W := 0xffff87ffffffff6d3f06db2f6ff6
def v344 : W := 0x3e1f87ff8000000c190649000000
def v345 : W := 0x3e1f800007ffc0662f00000d34c0
def v346 : W := 0xffffffff87ffff6cbf2fdf036db6
def v347 : W := 0xffffffff87fffffeffbfff836db6
def v348 : W := 0x3e1f87ff87ffff041b049a032db4
def v349 : W := 0x3e1f87ff87ffff0c1b06c9036492
def v350 : W := 0x3e1f87ff87ffff0c1906d9024936
def v351 : W := 0x3e1f87ff87ffff0c0b02d2036cb2
def v352 : W := 0x3e1f87ff87ffff0c1b0659012da4
def v353 : W := 0x3e1f87ff87ffff6e1b0fdb0f7db7
def v354 : W := 0x3e1f87ff87ffff6e3f06db0f7df6
def v355 : W := 0xc000780078003800004000400008
def v356 : W := 0x3fffffff8000000cfdbf6d800000
def v357 : W := 0x3fff80007fffc0056f80003db6c0
def v358 : W := 0xc000780078000090005020508008
def v359 : W := 0xc1e0000078000091408000308200
def v360 : W := 0xc1e00000780e0001000000200200
def v361 : W := 0x3e0007e007f03f6a000bc00e5013
def v362 : W := 0xf1ffffffff8fff91d2f4bef38f3c
def v363 : W := 0xc1e0780078000001806004600208
def v364 : W := 0xc1e078007b8e3891c2f0b6f38e38
def v365 : W := 0xc1e07800780000f3e4f924f08208
def v366 : W := 0xc1e0781c00000000802004000000
def v367 : W := 0xf1fffffffc0ffff1f4fd3cec0b6d
def v368 : W := 0xf1ffffffff8fff61b66d9e6f0f7d
def v369 : W := 0xc1e3f81ff80e3801c2e016e10e28
def v370 : W := 0xc1e078fff8003891c0f0b6f28a38
def v371 : W := 0xc1e0781c780e3891c0f034f08a28
def v372 : W := 0xc1e0781c7b8e3801826096738e38
def v373 : W := 0xc1e07f1c780e3f01906d1c600b2d
def v374 : W := 0xc1e078fff80e38018070b6e20a38
def v375 : W := 0xc1e3f81ff80e0091c2f036f18e28
def v376 : W := 0xc1e3f8fff80e3891c2f0b6f38e38
def v377 : W := 0xc1e3f8fff80e3801c2f0b6e30e38
def v378 : W := 0xc1fc781c780ff801b4641c600b6c
def v379 : W := 0xc1ffffff800000fefdbf6d800000
def v380 : W := 0xc1fc7f1c780fff61b46d1c6c0b6d
def v381 : W := 0xd00000007b800090000000108000
def v382 : W := 0xd1e3800000000090408000000000
def v383 : W := 0xd00078e000000090001020000000
def v384 : W := 0xffe3fffffffe3f99c2f2f6f3ce3a
def v385 : W := 0xd003f8e3fb80389042d0a2d38418
def v386 : W := 0xd00078fffb8038908070b6d28838
def v387 : W := 0xd00078e07b8e38910250b2738e38
def v388 : W := 0xd0007fe07b803f98005be052c01b
def v389 : W := 0xd1e078e07b803891c0f0a4f28218
def v390 : W := 0xd003f8fffb8e38900250b2538c38
def v391 : W := 0xd1e078fc7b8e38918070b4728a38
def v392 : W := 0xfffff8fffffff895cbf0b6f3aeb8
def v393 : W := 0xd1e380fffb8e3891428092338e30
def v394 : W := 0xd1e3801ffb8e0091c2a016b18e20
def v395 : W := 0xd1e380007b8e389142c092738e38
def v396 : W := 0xd1e380e3fb8e00914290a2b38610
def v397 : W := 0xd1e3f81c7b8e3891c2e014718e28
def v398 : W := 0xd1e3f8007b8e0091c2f024f18608
def v399 : W := 0xd1e3f8e07b8e389142d0a0738618
def v400 : W := 0xd00000007b8e3891024092738e38
def v401 : W := 0xd1e3f8ff80000000802004000000
def v402 : W := 0xee007f007ff03f6a004bc05ed01b
def v403 : W := 0xe1fc7f007c0fff61b46d1c6c0b6d
def v404 : W := 0xeffc00007fffc0672f00003db6c0
def v405 : W := 0xee007f007ff03ffa005be05ed01b
def v406 : W := 0xeffc00007fffc0f76f80003db6c0
def v407 : W := 0xffff80e3ffffc0f76f9020bdb6c0
def v408 : W := 0xfe03fffffff03ffa005be05ed01b
def v409 : W := 0xffff80ffffffc0f76f80003db6c0
def v410 : W := 0xfe03ffe3fff03ffa40dbe0ded01b
def v411 : W := 0xf1fffffffc0fff61b46d1c6c0b6d
def v412 : W := 0xd1e3f8fffb8e38f3e6f9b6f38e38
def v413 : W := 0xe1fc7f1c780e3861b46d1c600a28
def v414 : W := 0xd1fff8fffb8ff895eff0b6f3aef8
def v415 : W := 0xd1ff80007b8fc0956f800031a6c0
def v416 : W := 0xd1e3fffffb8e3f99c2fbf6f3ce3b
def v417 : W := 0xd1e3fffffb8e3f91d2fdbef38f3d
def v418 : W := 0xd1e3fffffb8e3899d2fffff38e38
def v419 : W := 0xd1fff8fffb8ff891f6f4bef38f7c
def v420 : W := 0xd1fff8fffb8e3895fff4bff38e38
def v421 : W := 0xdfe3f8fffbfe3897cbf0b6f3beb8
def v422 : W := 0xdfe380007bfe00974b800031b680
def v423 : W := 0xde0078e07bf0389a0052e052d01a
def v424 : W := 0xdfe3f8fffb8e389fcbf2f7f38e38
def v425 : W := 0xdfe3f8fffbfe389bc2f2f6f3de3a
def v426 : W := 0xf1fffffffb8e38f1f6fdbef38e38
def v427 : W := 0xfe007fe07b8038fa005be0528018
def v428 : W := 0xd1e3f8e3fb800091c2f0a6f38618
def v429 : W := 0xfffffffffb8038fefdffedd28018
def v430 : W := 0xffff80007b8e00f76f8000318600
def v431 : W := 0xfffff8fffb8e38f7eff0b6f38e38
def v432 : W := 0xfffffffff80000fffdff6df08208
def v433 : W := 0xfffffffff80e38fffdff7de00a28
def v434 : W := 0xd1e3f8ff80000090c0b924800000
def v435 : W := 0xfffffffffb8e389ddbf6fff38e38
def v436 : W := 0xfffffffffb8e00ffffbf6db18600
def v437 : W := 0xfffffffffffffffffffffff3efbe
def v438 : W := 0xd1e3f8ff80000090c0b024908000
def v439 : W := 0xd1e3f8ff80000094c9b025800000
def v440 : W := 0xd1e3f8ff80000090e4b024800000
def v441 : W := 0xd1e3f8ff80000090d0b42d800000
def v442 : W := 0xd1e3f8ff800000f0e4b924800000
def v443 : W := 0xd1e3f8ff80000098c0b265800000
def v444 : W := 0xd1e3f8ff800000f2c0b924800000
def v445 : W := 0xd1e3f8fff80e3891c0f034f08a28
def v446 : W := 0xd1e3f8fff8003890c0f024c00008
def v447 : W := 0xd1e3f8fff8000091c0f024e00208
def v448 : W := 0xd1e3f8fff8000090c0f024d08008
def v449 : W := 0xd1e3f8fff8000091c0b024b08200
def v450 : W := 0xd1e3f8fff80e3801806014600a28
def v451 : W := 0xd1e3f8fff80e0091c0b024a00200
def v452 : W := 0xd1e3f8fff8003891c0f0b6f28a38
def v453 : W := 0xd1e3f8fff80e0091c2f036f18e28
def v454 : W := 0xd1e3f8fffb800091c2f0a6f38618
def v455 : W := 0xd1e3f8fff80e3891c2f036e10e28
def v456 : W := 0xd1e3f8fff80e3891c0f0b6e20a38
def v457 : W := 0xd1e3f8fffb803890c2f0a6d38418
def v458 : W := 0xd1e3f8fffb803890c0f0b6d28838
def v459 : W := 0xd1e3f8fffb803891c0f0a4f28218
def v460 : W := 0xd1e3f8ff800000f2e4b024800000
def v461 : W := 0xd1e3f8fffb8e389142d0b2738e38
def v462 : W := 0xd1e3f8fffb8e0091c2b036b18e20
def v463 : W := 0xd1e3f8fffb8e0091c2f024f18608
def v464 : W := 0xd1e3f8fffb8e0091c2b0a6b38610
def v465 : W := 0xd1e3f8fffb8e0091c2f0b6f38e38
def v466 : W := 0xd1e3f8fffb8e3801826096738e38
def v467 : W := 0xd1e3f8fffb8e3801c2e096e30e38
def v468 : W := 0xd1e3f8fffb8e38018270b6e30e38
def v469 : W := 0xd1e3f8fffb8e3890c2f0b6d38c38
def v470 : W := 0xd1e3ffff80000090d0bd2c800000
def v471 : W := 0xd1e3f8fffb8e3891c2e096738e38
def v472 : W := 0xd1e3f8fffb8e3891c0f0b4f28a38
def v473 : W := 0xd1e3f8fffb8e38918270b6738e38
def v474 : W := 0xd1e3f8fffb8e3891c2b0b6b38e30
def v475 : W := 0xd1e3f8fffb8e3891c2f0a4f38618
def v476 : W := 0xd1e3f8fffb8e3891c2f034f18e28
def v477 : W := 0xd1e3f8fffb8e3891c2f0b6e30e38
def v478 : W := 0xd1e3ffff800000faf4bf6d800000
def v479 : W := 0xd1e3ffff80000098d0b66d800000
def v480 : W := 0xd1e3ffff80000098c0bb64800000
def v481 : W := 0xd1fff8ff80000094d9b42d800000
def v482 : W := 0xd1fff8ff80000090f4b42c800000
def v483 : W := 0xd1fff8ff80000094edb024800000
def v484 : W := 0xd1ffffff8000009cfdbf6d800000
def v485 : W := 0xd1fff8ff800000f6fdbd2d800000
def v486 : W := 0xde007fe07bf03ffa005be05ed01b
def v487 : W := 0xdfe3f8ff8000009ac0b264800000
def v488 : W := 0xdfe3f8ff80000096c9b024800000
def v489 : W := 0xdfe3f8ff8000009cc9b265800000
def v490 : W := 0xdfe3ffff8000009ed9bf6d800000
def v491 : W := 0xdfe3f8ff800000feedbb65800000
def v492 : W := 0xdfe3ffff800000fefdbf6d800000
def v493 : W := 0xdffff8ff8000009efdb66d800000
def v494 : W := 0xdfff80007bffc0f76f80003db6c0
def v495 : W := 0xdffff8ff800000fefdbf6d800000
def v496 : W := 0xfffc7ffc7fffff69b46fdc6e4b7f
def v497 : W := 0xfffc7f1c7ffffff3b46d1c7c9b6d
def v498 : W := 0xfffc7fe07ffffffb245be07ed25b
def v499 : W := 0xd1e3f8fffb803891c2f0b6f38e38
def v500 : W := 0xffe3fffffb8e38fbc2fbf6f38e38
def v501 : W := 0xe1fc7f007c0fff612449106c0b6d
def v502 : W := 0xffffff1c7fffff65bf6d1c6d2fed
def v503 : W := 0xe1fc7f007c0fff61a469046c0249
def v504 : W := 0xe1fc7f007c0fff61344d086c034d
def v505 : W := 0xfffffffffc0fff6dbd6f5d6c0b6d
def v506 : W := 0xe1fc7f1c7c0fff61344d186c0b6d
def v507 : W := 0xe1fc7f1c7c0fff0190641c6c0b6d
def v508 : W := 0xe1fc7f1c7c0fff60b46d1c4c092d
def v509 : W := 0xe1fc7f1c7c0fff61b4641c6c0b6c
def v510 : W := 0xe1fc7f1c7c0fff61a469146c0a69
def v511 : W := 0xe1fc7f1c7c0fff61906d1c6c0b2d
def v512 : W := 0xe1fc7f1c7c0fff61b42d1c2c0b64
def v513 : W := 0xe1fc7f1c7c0fff61b46d0c6c0249
def v514 : W := 0xe1ffffff8000006cfdbf6d800000
def v515 : W := 0xfe0000007ffe38f30240927f9e38
def v516 : W := 0xf1ffffff800000f2f4bd2c800000
def v517 : W := 0xf1fff8ff800000f0e4b024800000
def v518 : W := 0xf1e3ffff800000f0c0b924800000
def v519 : W := 0xf1ffffff80000090d0b42c800000
def v520 : W := 0xf1ffffff80000060b42d0c000000
def v521 : W := 0xf1ffffff800000f8f4bf6d800000
def v522 : W := 0xf1ffffff800000f4fdbd2d800000
def v523 : W := 0xffffff007ffffff76fc9007db6c9
def v524 : W := 0xfe007f007ff03ff20059205c9009
def v525 : W := 0xfe007f007ff03ff20049805ed01b
def v526 : W := 0xfe007f007ff03ffa004b405cd00b
def v527 : W := 0xfe007fe07ff000fa001b601c9000
def v528 : W := 0xfe007fe07ff03f68004bc05ed01b
def v529 : W := 0xfe007fe07ff03f68005be04e401b
def v530 : W := 0xffe3ffff80000098c0b264800000
def v531 : W := 0xfe007fe07ff03ffa001be01ed012
def v532 : W := 0xfe007fe07ff03f980052e05ed01b
def v533 : W := 0xfe007fe07ff03ff20059a05e9019
def v534 : W := 0xfe007fe07ff03ff8005be05ec01b
def v535 : W := 0xfe007fe07ff03ffa005be04e401b
def v536 : W := 0xfe007fe07ff03ffa0052e05ed01a
def v537 : W := 0xfe007fe07ff03ffa004bc05ed01b
def v538 : W := 0xfe007fe07ff03ffa005b605c9009
def v539 : W := 0xffe3f8ff800000f2c0b024800000
def v540 : W := 0xfffc00007fffc0f32600003db6c0
def v541 : W := 0xffe3ffff800000fec9bb65800000
def v542 : W := 0xffe3ffff800000fad0bf6d800000
def v543 : W := 0xffe3ffff800000fae4bb64800000
def v544 : W := 0xfffc00007fffc0f72d00003cb2c0
def v545 : W := 0xfffc00007fffc0f36480003c9240
def v546 : W := 0xffff80007ff000f66d80001c9000
def v547 : W := 0xffff80007fffc0656f80002d26c0
def v548 : W := 0xffff80007fffc0652f00003db6c0
def v549 : W := 0xffff80007fffc0672f00002d36c0
def v550 : W := 0xffff80007fffc0954b80003db6c0
def v551 : W := 0xffff80007fffc0f72f00003db6c0
def v552 : W := 0xffff80007fffc0f56f80003da6c0
def v553 : W := 0xffff80007fffc0f36680003d9640
def v554 : W := 0xffff80007fffc0f66f80001db480
def v555 : W := 0xffff80007fffc0f76d80003c9240
def v556 : W := 0xffff80007fffc0f74b80003db680
def v557 : W := 0xffff80007fffc0f76f80002d26c0
def v558 : W := 0xfffff8ff800000f6fdb42d800000
def v559 : W := 0xfffff8ff80000094c9b024800000
def v560 : W := 0xfffff8ff800000f6edb924800000
def v561 : W := 0xfffff8ff800000feedb265800000
def v562 : W := 0xffffffff8000000c99264d000000
def v563 : W := 0xffffffff8000006cfdaf4d800000
def v564 : W := 0xffffffff8000006cbd3f6d800000
def v565 : W := 0xffffffff8000006ebd2f4d000000
def v566 : W := 0xffffffff8000009cfdb66d800000
def v567 : W := 0xffffffff8000009cd9bf6d800000
def v568 : W := 0xffffffff8000009ed9b66d800000
def v569 : W := 0xfe007fe07ff03f6a004bc04e501b
def v570 : W := 0xffffffff800007fefdbf6d804106
def v571 : W := 0xffffffff800000fed9bf6d800000
def v572 : W := 0xffffffff800000fe7d9f69000000
def v573 : W := 0xffffffff800000fcfdbf6d800000
def v574 : W := 0xffffffff800000faf4bf6c800000
def v575 : W := 0xffffffff800000febd3f6d000000
def v576 : W := 0xffffffff800000fefdaf4d000000
def v577 : W := 0xffffffff800000feedbb64800000
def v578 : W := 0xffffffff800000fefdb66d800000
def v579 : W := 0xffffffff800000fefdbf6d908000
def v580 : W := 0xffffffff800000fefdbf6d8c1001
def v581 : W := 0xffffffff800000fefdbf6d8c0041
def v582 : W := 0xffffffff800000fefdbf6d8c1040
def v583 : W := 0xffffffff800007fefdbf6d800105
def v584 : W := 0xffffffff800000fefdbf6d909000
def v585 : W := 0xffffffff800007fefdbf6d804003
def v586 : W := 0xffffffff840007fefdbf6d8c0001
def v587 : W := 0xffffffff807000fefdbf6d803080
def v588 : W := 0xffffffff8001c0fefdbf6d8020c0
def v589 : W := 0xffffffff8001c0fefdbf6d800144
def v590 : W := 0xffffffff8001c0fefdbf6d802184
def v591 : W := 0xffffffff807000fefdbf6d806082
def v592 : W := 0xffffffff807000fefdbf6d805002
def v593 : W := 0xffffffff83f000fefdbf6d909000
def v594 : W := 0xffffffff8401c0fefdbf6d8c0040
def v595 : W := 0xffffffff84003ffefdbf6d800000
def v596 : W := 0xffffffff8401c7fefdbf6d800104
def v597 : W := 0xffffffff847000fefdbf6d8c1000
def v598 : W := 0xffffffff840fc0fefdbf6d800000
def v599 : W := 0xffffffff847007fefdbf6d804002
def v600 : W := 0xfffffffffff007fefdbf6d9cd003
def v601 : W := 0xffffffff8471c7fefdbf6d8c70c3
def v602 : W := 0xffffffff8471c76cbd2f4d0c61c7
def v603 : W := 0xffffffff8471c0fefdbf6d802080
def v604 : W := 0xffffffff8471c79cd9b66d806186
def v605 : W := 0xffffffff8471c7fefdbf6d8c5147
def v606 : W := 0xffffffff8471c7fefdbf6d8c31c5
def v607 : W := 0xfffffffff80000fefdbf6d9c9000
def v608 : W := 0xffffffff8471c7fefdbf6d8c71c6
def v609 : W := 0xffffffff8471c7fefdbf6d8c7187
def v610 : W := 0xffffffff87f000fefdbf6d800000
def v611 : W := 0xfffffffffc0000fefdbf6d8c0000
def v612 : W := 0xfffffffffb8000fefdbf6d908000
def v613 : W := 0xffff8003ffffc0f76f80033db6c0
def v614 : W := 0xffff80007fffc0f76f90203db6c0
def v615 : W := 0xffff80007fffc0f76f89003db6c0
def v616 : W := 0xfffffffffff1c0fefdbf6d9cb0c0
def v617 : W := 0xffff80007fffc0f76f89003db6c1
def v618 : W := 0xffff8003ffffc0f76f8001bdb6c0
def v619 : W := 0xffff80007fffc0f76f9020bdb6c0
def v620 : W := 0xffff8003ffffc0f76f8002bdb6c0
def v621 : W := 0xffff87007ffffff76f80003db6c0
def v622 : W := 0xffff87007fffc7f76f89003db6c1
def v623 : W := 0xfffff8007fffc0f76f99203db6c0
def v624 : W := 0xffffff007fffc0f76f89003db6c0
def v625 : W := 0xe1fc7f1ffc0fff61b46d1eec0b6d
def v626 : W := 0xfe1c7fe07ff1fffa245be05ed05b
def v627 : W := 0xfe007fe3fff03ffa005be2ded01b
def v628 : W := 0xfe007fe07ff03ffa40dbe0ded01b
def v629 : W := 0xfe007fe07ff03ffa40dbe05ed01b
def v630 : W := 0xfe007fe07ff03ffa245be05ed05b
def v631 : W := 0xfe007fe3fff03ffa005be1ded01b
def v632 : W := 0xfe007fe3fff03ffa005be35ed01b
def v633 : W := 0xfffc7fe07ff03ffa245be05ed01b
def v634 : W := 0xffe07fe07ff03ffa64dbe05ed01b
def v635 : W := 0xfe1c7fe07ffffffa005be05ed01b
def v636 : W := 0xe1fc7f1c7c0fff63b46d1c6c1b6d
def v637 : W := 0xe1fc7f1c7c0fff63b46d1c6c0b6d
def v638 : W := 0xe1fc7f1ffc0fff61b46d1dec0b6d
def v639 : W := 0xd1e3f8fffb8e3f91c2f0b6f3ce3b
def v640 : W := 0xfffc7f1c7fffff61b46d1c6c0b6d
def v641 : W := 0xeffc7f1c7c7fff63b46d1c6c1b6d
def v642 : W := 0xe1fc7f1ffc0fff61b46d1f6c0b6d
def v643 : W := 0xd1e3f8fffb8e3893c2f0b6f39e38
def v644 : W := 0xd1e3f8fffb8e3893c2f0b6f38e38
def v645 : W := 0xd1e3f8fffb8e3f91c2f0b6f38f3d
def v646 : W := 0xd1e3f8fffb8ff891c2f0b6f3afbc
def v647 : W := 0xd1e3f8fffb8ff891c2f0b6f38f7c
def v648 : W := 0xd1e3f8fffb8e3f91c2f0b6f3cf3e
def v649 : W := 0xd1e3f8fffb8ff891c2f0b6f3aef8
def v650 : W := 0xd1e3f8fffbfe3891c2f0b6f3de3a
def v651 : W := 0xd1e3f8fffbfe3891c2f0b6f3beb8
def v652 : W := 0xd1e3f8fffbfe3891c2f0b6f3eeba
def v653 : W := 0xffe3f8fffffe3891c2f0b6f38e38
def v654 : W := 0xdfe3f8fffbfe3893c2f0b6f39e38
def v655 : W := 0xd1e3f8fffffff891c2f0b6f3aeb8
def v656 : W := 0xd1e3f8fffffe3f91c2f0b6f3ce3a
def v657 : W := 0xf1e3ffffff8e3f91c2f0b6f38e38
def v658 : W := 0xf1fff8ffff8ff891c2f0b6f38e38
def v659 : W := 0xc1e07800780000f3e4f924fc9249
def v660 : W := 0xd1e3f8ffff8fff91c2f0b6f38f3c
def v661 : W := 0xfe007fe07ff03ffa245be05ed01b
def v662 : W := 0xffffffff800000f6fdbd2c800000
def v663 : W := 0xfc000020012012da4
def v664 : W := 0x92408000109000
def v665 : W := 0x0
def v666 : W := 0x90409020908000
def v667 : W := 0x62240900000000
def v668 : W := 0x92001020109000
def v669 : W := 0x3f0000401040092d
def v670 : W := 0x92409020800000
def v671 : W := 0x3f00000092024936
def v672 : W := 0x3f0000408042401b
def v673 : W := 0x3f00000020082036492
def v674 : W := 0xfc0010200002126c0
def v675 : W := 0xfc001000010200b64
def v676 : W := 0x3f0000000008012d012
def v677 : W := 0x3f0000002000011b480
def v678 : W := 0x471c700000000006186
def v679 : W := 0x40fff00000010000924
def v680 : W := 0x7ffc000020000012480
def v681 : W := 0x7f03f00000080024012
def v682 : W := 0x780000010040006c0249
def v683 : W := 0x780000010000003c9240
def v684 : W := 0x780000000040005c9009
def v685 : W := 0x7c0fc0010000002c0240
def v686 : W := 0x7c003f000040004c0009
def v687 : W := 0x7ff000000000001c9000
def v688 : W := 0x7fffff010240807ff6db
def v689 : W := 0x7fffff010200923ffff6
def v690 : W := 0x7fffff010040907edb7f
def v691 : W := 0x7fffff000240925ffdbf
def v692 : W := 0x7fffff010240107dbfed
def v693 : W := 0x1f8000000010041b000924
def v694 : W := 0x1c000e3800000010000820
def v695 : W := 0x1f8000000090240d800000
def v696 : W := 0x1f80000000802016800820
def v697 : W := 0x7ff80000008100649000000
def v698 : W := 0x70000000700100d08000105
def v699 : W := 0xff80003800000092020830
def v700 : W := 0xe380000008001261800000
def v701 : W := 0xe3800000080002c3024012
def v702 : W := 0x70000000008100f49000000
def v703 : W := 0x71c00003f00100418000924
def v704 : W := 0x70000000708100649004106
def v705 : W := 0x70000000708000b40004003
def v706 : W := 0x7e000003f080002c0024012
def v707 : W := 0x78e0000038000050a0420018
def v708 : W := 0x780000000000803924800000
def v709 : W := 0x7ff87ffff081206db036db6
def v710 : W := 0x780000000000005920400009
def v711 : W := 0x780000000000807024c00008
def v712 : W := 0x780000000000806904400009
def v713 : W := 0x781c00003800806014400828
def v714 : W := 0xe3800000000010a2820010
def v715 : W := 0x7f0000003f00004900400009
def v716 : W := 0x7f1c00000000902d0c000000
def v717 : W := 0x7f1c7c0fff01906d1c6c0b6d
def v718 : W := 0x7fe000000008001b60000000
def v719 : W := 0x7fe07ff03f08005be05ed01b
def v720 : W := 0x7fff80003808907fffc20838
def v721 : W := 0x7fff80003f00907dbec2093d
def v722 : W := 0x1c00000001c004190409002184
def v723 : W := 0x7fff80003f08907f7dc0092d
def v724 : W := 0x7fff80003f08903fff824936
def v725 : W := 0x7fff80003f08807bf6c2483b
def v726 : W := 0x3800380000004498001800000
def v727 : W := 0x3800380000000428002810400
def v728 : W := 0x7fff80003f08907fedc2401b
def v729 : W := 0x38003800000040b0003012480
def v730 : W := 0x1c0000000000043d0409000000
def v731 : W := 0x3801f800e0000020012010c20
def v732 : W := 0x1c00000001c000340408000144
def v733 : W := 0x1f8000000fc0040b0000012480
def v734 : W := 0x1c001c000fc000100418000924
def v735 : W := 0x1c00000001c0042d00000020c0
def v736 : W := 0x1f801f80000004190409000000
def v737 : W := 0x1f801f87ffff041b049b036db6
def v738 : W := 0x1f87ff800fff0c1b06db036db6
def v739 : W := 0x7fff80003f08105ffb42493f
def v740 : W := 0x1fc001c00000000b4240c000000
def v741 : W := 0x1e38000000e0001428000210600
def v742 : W := 0x1e0000000000001c0a004a00200
def v743 : W := 0x1e0000000000001a42004200240
def v744 : W := 0x1e0000000000001648000200240
def v745 : W := 0x1e0001c000e0001802014200a20
def v746 : W := 0x1e3f8ff800e3801c2f0b6e30e38
def v747 : W := 0x1fc0000000fc001240000200240
def v748 : W := 0x1fc7f1c000fff01b46d1c600b6d
def v749 : W := 0x1fc001c7c0fff01b4641c6c0b6d
def v750 : W := 0x1ff8000000000046d8000000000
def v751 : W := 0x1ff801f800e0005ffa41fa10e20
def v752 : W := 0x1ff80007fffc0056f80003db6c0
def v753 : W := 0x1ff801f800fc0057f841b212fe4
def v754 : W := 0x1ff801f800fc004ffa41f812da4
def v755 : W := 0x1ff801f800fc001f6a41ea10f64
def v756 : W := 0xe0000000070000a000240005002
def v757 : W := 0x1ff801f800fc005ffa40da126c0
def v758 : W := 0x1ff801f800fc005fda41da00b64
def v759 : W := 0x1ff801f800fc005efa016a12ee0
def v760 : W := 0xe0000000000000e090241000000
def v761 : W := 0xe00000000700006090000003080
def v762 : W := 0x10038000038e0000020000010400
def v763 : W := 0x100000e003803800000080020010
def v764 : W := 0x100000e0038000900010a0128010
def v765 : W := 0x1003800003800090428000118400
def v766 : W := 0x100380e383800000020082030410
def v767 : W := 0x11e380ff838e0091c2b0b6b38e30
def v768 : W := 0x100387ff838e3f081206db034d36
def v769 : W := 0x100380ff838e38904290b2938c30
def v770 : W := 0x1003f8ff838e38008270b6c30c38
def v771 : W := 0x1003f8ff83803890c2f0b6d38c38
def v772 : W := 0x101f80ff838ff8041b049b032db4
def v773 : W := 0x1e0000e00000009a001260000000
def v774 : W := 0x1e00000003f00092000000109000
def v775 : W := 0x11e380ff838e3801c2a096a30e30
def v776 : W := 0x1e0000e003f000080002c0024012
def v777 : W := 0x1e03800003f000040b0000012480
def v778 : W := 0x1e007fe003f03f9a005be052d01b
def v779 : W := 0x1e0000e07ff03f9a0052e05ed01b
def v780 : W := 0x1e03800000000096498000000000
def v781 : W := 0x1e0380007fffc0974b80003db6c0
def v782 : W := 0x1e0380e38000000c090241000000
def v783 : W := 0x1e0380e38380009e4b92e3938410
def v784 : W := 0x1e0380e383f0009a4292e293d412
def v785 : W := 0x1e0380e383f000964b90a293b490
def v786 : W := 0x1e0380e383f0009e0b12e313f492
def v787 : W := 0x1e0380e383f0009e4992e192d012
def v788 : W := 0x1e0387ff83f03f0c1b06db036db6
def v789 : W := 0x1e0380e387ffff0c0b02d3036db6
def v790 : W := 0x1e0380e383f0009e4b92e3836492
def v791 : W := 0x1e0380e383f0009e4b926191b480
def v792 : W := 0x1e0380ff83fe380c0b02d3036cb2
def v793 : W := 0x1fff800003ffc0976f800031b6c0
def v794 : W := 0x1e1f80ff83ffc00c1b06db036db6
def v795 : W := 0x1e03ffff8000009ed9bf6d800000
def v796 : W := 0x1fff80ff8000009efdb66d800000
def v797 : W := 0x201c07000401c700100408000104
def v798 : W := 0x201c0000040fc000000000000000
def v799 : W := 0x2000070004003f00000000000000
def v800 : W := 0x201c070000000060340d08000000
def v801 : W := 0x201c071c00000000100408000000
def v802 : W := 0x2e0007000000006a000b40000000
def v803 : W := 0x201f871f840fff041b041b012da4
def v804 : W := 0x201c07ff840fff081006db024936
def v805 : W := 0x201c071c7c0fff011044186c0b6d
def v806 : W := 0x201c7f1c040fff00906d1c40092d
def v807 : W := 0x21fc071c040fff01b4241c200b64
def v808 : W := 0x2e00070004700708000240004002
def v809 : W := 0x2e1c0000000000662d0000000000
def v810 : W := 0x2e1c00000471c004090000002080
def v811 : W := 0x201c071c07ffff0012049a036db6
def v812 : W := 0x3e0007e000000008000240000000
def v813 : W := 0x2e1c7fff8000006ebd3f6d800000
def v814 : W := 0x2e1c07ff8471ff0c1906db0269b6
def v815 : W := 0x2e1c071c047fff0c1906590069a6
def v816 : W := 0x2e1f871f847fc70c1b065b016da6
def v817 : W := 0x2fff871f8000006efdaf4d800000
def v818 : W := 0x3e00000007f00000000000000000
def v819 : W := 0x3e1c07e007f1ff0c1906c9026196
def v820 : W := 0x3e0007ff87f03f081006db024936
def v821 : W := 0x3e0007e007ffff080202d2036db6
def v822 : W := 0x3e0007e007f03f9a0012e012d012
def v823 : W := 0x3e0007e07ff03f080042c05ed01b
def v824 : W := 0x3e0387e387f03f0c0b02c3036492
def v825 : W := 0x3e007fe007f03f08005be042401b
def v826 : W := 0x3e0387ff87fe3f080202d2034c32
def v827 : W := 0x3e1f800000000004090000000000
def v828 : W := 0x3e1c07fc07ffff081006d8024936
def v829 : W := 0x2e1c07000000000c190649000000
def v830 : W := 0x1e0380e383f0009e4b82c313f492
def v831 : W := 0x1e0000000000000e4a004800000
def v832 : W := 0x3e1f870007ffc70c1b0649016586
def v833 : W := 0x3e1f800007ffff040b0092036db6
def v834 : W := 0x3e1f800007ffc0964b800011b480
def v835 : W := 0x3e1f80e387ffc00c0b02c3036492
def v836 : W := 0x3e1f801f87ffc0041b041b012da4
def v837 : W := 0x3e1f80007fffc0050b00003db6c0
def v838 : W := 0x3e1f80ff87fff8040b0092032cb0
def v839 : W := 0x3e1f87e3800000fe7d9f69800000
def v840 : W := 0x3e1f87e007ffff0c0b02c0036492
def v841 : W := 0x3e1f871c07ffff041b0418012da4
def v842 : W := 0x3e1f87e387f1c70c1b06cb036596
def v843 : W := 0x3e1f87ff840fff0c190659000924
def v844 : W := 0x3e1f87ff80003f0c1906db024936
def v845 : W := 0x3e1f87ff8000006e3d0f49000000
def v846 : W := 0x3e1f87ff8000009e599669800000
def v847 : W := 0x3e1f87ff838e380c1b06db030c30
def v848 : W := 0x3e1f87ff800fc00c1b065b012da4
def v849 : W := 0x3e1f87ff83f0000c1b06cb036492
def v850 : W := 0x3e1f87ff87ffc00c1b0649012480
def v851 : W := 0x3e1f87ff87f03f0c1906c9024012
def v852 : W := 0x3e1f87ff87ffff6e3f0fdb036db6
def v853 : W := 0xc0000000780000f20000001c9000
def v854 : W := 0x3e1fffff87ffff0c9b3fff836db6
def v855 : W := 0x3e1f87ffffffff0d1b06db3ffff6
def v856 : W := 0x3e1f87ff87ffff9e5b96fb836db6
def v857 : W := 0x3e1f87ff87ffff9e5b86db13fdb6
def v858 : W := 0x3e1f87ff87ffff9e1b16fb13fdb6
def v859 : W := 0x3e1f87ffffffff0c1b46db5ffdbf
def v860 : W := 0x3e1fffff8000000c993f6d800000
def v861 : W := 0x3e1fffff87ffff0c1b5ffb436dbf
def v862 : W := 0x3fff87ff87ffff0cffa6df836db6
def v863 : W := 0x3fff800007ffc0056f80002126c0
def v864 : W := 0x3fff87ff8000000cfda64d800000
def v865 : W := 0x3fff87ff87ffff0d7f86db236ff6
def v866 : W := 0xc1e00000000000f2648000000000
def v867 : W := 0xc0007800780000600049004c0009
def v868 : W := 0xc0007800000000f2001920000000
def v869 : W := 0xc00078007ff03ff20059a05ed01b
def v870 : W := 0xc0007fe078003ffa005be05ed01b
def v871 : W := 0xc1e00000780000612400002c0240
def v872 : W := 0xc1e0780000000060a42904000000
def v873 : W := 0xc1e000007fffc0f36680003db6c0
def v874 : W := 0xc1e07800780000f1e4f924fc8249
def v875 : W := 0xc1e07800780000f3e4b924bc9240
def v876 : W := 0xc1e07800780000f3a479247c9249
def v877 : W := 0xc1e07800780000f364d9207c9249
def v878 : W := 0xc1e07800780000f2e4f924dc9009
def v879 : W := 0xc1e07800780000f3c0f924fc9209
def v880 : W := 0xc1e07800780000f3e4f024fc9248
def v881 : W := 0xc1e07800780000f3e4e9047c9249
def v882 : W := 0xc1e07800780000f3e4f924ec0249
def v883 : W := 0xc1e078007c0fff61a469146c0b6d
def v884 : W := 0xc1e0781c780e3861a469146c0a69
def v885 : W := 0xc1e0781c7c0fff018060146c0b6d
def v886 : W := 0xc1fc781c780fc061b46d1c6c0b6d
def v887 : W := 0xc1e07fff800000faf4bf6d800000
def v888 : W := 0xc1ff8000780fc0f76f80003db6c0
def v889 : W := 0xc1fff81f800000f6fdbd2d800000
def v890 : W := 0xd00078e07ff03f900050a05ed01b
def v891 : W := 0xd00078e07b8038f20059a05e9019
def v892 : W := 0xc1e07f1c78003f61b46d1c6c0b6d
def v893 : W := 0xd1e380007fffc0914280003db6c0
def v894 : W := 0xd1e380007b8e00f36680003d9640
def v895 : W := 0xd1e3f8fffb8e38f3e6f0b6ff9e78
def v896 : W := 0xd1e3f8fffb8e38f3c2f9b6ff9e39
def v897 : W := 0xd1e3f8fffb8e38f1e6f9b6ff8e79
def v898 : W := 0xdfe380007bf000f76f80003db6c0
def v899 : W := 0xde0078e07bf000fa005be05ed01b
def v900 : W := 0xdfe3f8e3800000feedbb65800000
def v901 : W := 0xe00000007c0000600000000c0000
def v902 : W := 0xe0007f0000000060000900000000
def v903 : W := 0xe0007f007c0fff610049106c0b6d
def v904 : W := 0xe0007f007c003ff20059205c9009
def v905 : W := 0xe0007f1c7c003f60906d1c4c092d
def v906 : W := 0xe0007f007ff03f600049805ed01b
def v907 : W := 0xe0007fe07c003f68005be04e401b
def v908 : W := 0xe1fc7f007c01c761b46d0c6c034d
def v909 : W := 0xe1e07f1c7c0e3f618069146c0a29
def v910 : W := 0xe1e07f007c003f61a469046c0249
def v911 : W := 0xe01c7f1c7c0fff60104d184c092d
def v912 : W := 0xe1fc000000000060240000000000
def v913 : W := 0xe1fc07007c0fc761340d082c0345
def v914 : W := 0xe1fc00007fffc0612600003db6c0
def v915 : W := 0xe1fc00007c0fff612440106c0b6d
def v916 : W := 0xe1fc00007c0fc0f36480003c9240
def v917 : W := 0xe1fc001c7c0fc061b4241c2c0b64
def v918 : W := 0xe1fc78007c0fc061a469046c0249
def v919 : W := 0xe1fc071c7c0fff613404182c0b64
def v920 : W := 0xe1fc781c7c0ff861a460146c0a68
def v921 : W := 0xe1fc7f1c00003f60b46d1c40092d
def v922 : W := 0xe1fc7f1c000000f2f4bd2c800000
def v923 : W := 0xe1fc7f1c040fff60b42d1c000924
def v924 : W := 0xe1fc7f1c000fc061b42d1c200b64
def v925 : W := 0xe1fc7f1c78000061b46d0c6c0249
def v926 : W := 0xe1fc7f1c7c0fc061b42d0c2c0240
def v927 : W := 0xe1fc7f1c7c003f60b46d0c4c0009
def v928 : W := 0xe01c7f007c01ff60344d084c014d
def v929 : W := 0xe1ffff1ffc0fff61f6ed1eed0f6d
def v930 : W := 0xe1fc7f1c7c0ffff3f4ed1c7c9b6d
def v931 : W := 0xe1fc7f1c7c0ffff1f4fd3cfc8b6d
def v932 : W := 0xe1fc7f1c7c0ffff3b47d3c7c9b6d
def v933 : W := 0xe1fc7f1c7fffff61b46d9c7edb7f
def v934 : W := 0xe1fc7f1c7c0ffff3f4fd3cec0b6d
def v935 : W := 0xe1fc7f1c7fffff61b66d1c7dbfed
def v936 : W := 0xe1fc7ffffc0fff69b47f7dec0b6d
def v937 : W := 0xe1fc7ffffc0fff61b47dbeee0b7d
def v938 : W := 0xe1fc7fff80000068b43f6d800000
def v939 : W := 0xe1ff80007c0fc0656f80002d26c0
def v940 : W := 0xe1ffff1f80000064fdad0d800000
def v941 : W := 0xeffc00007c71c0f76d80003cb2c0
def v942 : W := 0xee007f007c7007fa005b605cd00b
def v943 : W := 0xe1ffff1ffc0fff65fded1dec0b6d
def v944 : W := 0xee007f007c703f6a004b404c500b
def v945 : W := 0xeffc7f00000000fefdbf6d800000
def v946 : W := 0xeffc00007c7fc0672d00002c32c0
def v947 : W := 0xeffc7f1c0000006ebd2f4d000000
def v948 : W := 0xf1e3ffffff8e3ff1c2f9b6ff8e39
def v949 : W := 0xeffc7f1c7c7fff6bb46f5c6c5b6f
def v950 : W := 0xeffc7f1c7c7fff67bd6d1c6c3bed
def v951 : W := 0xf0007fe07f803ff00059a05e8019
def v952 : W := 0xf1ff80007f8fc0f16680003d8640
def v953 : W := 0xf1fc7ffc7f8ffff1b47dbc7e8b7d
def v954 : W := 0xf1fff8ffff8ff8f1e6f0b6ff8e78
def v955 : W := 0xfe0007e07ff03ffa0002c01ed012
def v956 : W := 0xfe000000000000f2000000000000
def v957 : W := 0xfe0000e07ff000fa0012e01ed012
def v958 : W := 0xfe0007007ff007fa000b401cd003
def v959 : W := 0xfe0078e07ff038f20050a05e9018
def v960 : W := 0xfe0078007ff000f20059205c9009
def v961 : W := 0xfe007fe0780000fa005b605c9009
def v962 : W := 0xfe007fe003f000fa001be012d012
def v963 : W := 0xfe007fe000003ffa005be042401b
def v964 : W := 0xfe007fe007f03ffa001be0024012
def v965 : W := 0xfe007fe07c003ffa005b604c0009
def v966 : W := 0xf1ffff1c7f8ffff1f6ed1c7d8f6d
def v967 : W := 0xfe03ffe3fff03ffa42dbe2dfd41b
def v968 : W := 0xfe007fe07ffffffb025be07ff6db
def v969 : W := 0xfe007fe07ffffffa025bf25ffdbf
def v970 : W := 0xfe007fe07ffffffb005bf07edb7f
def v971 : W := 0xfe007ffffff03ffa907fedded01b
def v972 : W := 0xfe007ffffff03ffa105ffb5ed93f
def v973 : W := 0xfe007fff800000fa903f6d800000
def v974 : W := 0xfe007ffffff03ffa807bf6ded83b
def v975 : W := 0xfe0380007ff000f64b80001db480
def v976 : W := 0xfe03ffe3800000fe499b61800000
def v977 : W := 0xfe1c7fe07ff1fffe2d5be05ef0db
def v978 : W := 0xfe1c7fe0000000fe3d1f69000000
def v979 : W := 0xfe03fffffffe3ffa025bf25fdc3b
def v980 : W := 0xfe03ffe3fff03ffe49dbe1ded01b
def v981 : W := 0xfe03ffe3fff03ffe0b5be35ff49b
def v982 : W := 0xfe1c00007ff1c0f62d00001cb0c0
def v983 : W := 0xfe1c7fe07ff1fffa345fe85ed15f
def v984 : W := 0xfe1c7fe07ff1fffe195fe95ef19f
def v985 : W := 0xfe1fffff800000fe191f69000000
def v986 : W := 0xfe1f87fffffffffe1b06db1ffdb6
def v987 : W := 0xfe1f80007fffc0f60b00001db480
def v988 : W := 0xfe1c7ffc7ffffffa105ff85ed93f
def v989 : W := 0xfe1fffe07ffffffe0b5be05ff49b
def v990 : W := 0xfe1ffffffff03ffe195fe95ed01b
def v991 : W := 0xfe1fffff87fffffe1b1ffb036db6
def v992 : W := 0xffe380007ffe00f34280003d9600
def v993 : W := 0xffe07fe07ff03ffb64dbe07ed25b
def v994 : W := 0xffe07fe0000000fae4bb64800000
def v995 : W := 0xffe000007ff000f36480003c9240
def v996 : W := 0xffe07fe07ff03ffae4fbe4ded01b
def v997 : W := 0xffe07fe07ff03ffbc0fbe4fed21b
def v998 : W := 0xffe07fe07ff03ffba47be47ed25b
def v999 : W := 0xffe07ffc7ffe3ffb807bf47eda3b
def v1000 : W := 0xffe3ffe07ffe3ffb42dbe07fd61b
def v1001 : W := 0xffe3f8fffffe38f3c2f0b6ff9e38
def v1002 : W := 0xfffc7ffc7c0ffffbb47f7c6c0b6d
def v1003 : W := 0xfffc7ffc000000fab43f6c000000
def v1004 : W := 0xfffc7ffc7ff03ffab47fec5ed01b
def v1005 : W := 0xffff800003f000f66f800011b480
def v1006 : W := 0xffff8000000fc0f76f80002126c0
def v1007 : W := 0xffff801fffffc0f7efa016bdbee0
def v1008 : W := 0xffff80007c0fc0f76d80002c0240
def v1009 : W := 0xffff8000780000f76d80003c9240
def v1010 : W := 0xffff80007ffffff76fc0807ff6db
def v1011 : W := 0xffff80007ffffff76f80923ffff6
def v1012 : W := 0xffff80007ffffff76fc0107dbfed
def v1013 : W := 0xffff801f800000f6fda40d800000
def v1014 : W := 0xffff801fffffc0f77f841b3dbfe4
def v1015 : W := 0xffff80e3ffffc0ff6f82c33ff6d2
def v1016 : W := 0xffff80e3800000fe6d9261800000
def v1017 : W := 0xffff801fffffc0f7ffa40dbdb6c0
def v1018 : W := 0xffff80e3ffffc0f76f90a2bfb6d0
def v1019 : W := 0xffff80fffffff8f76f80923fbef0
def v1020 : W := 0xffff80e3ffffc0ff6f9261bdb6c0
def v1021 : W := 0xffff8700000000fe7d8f49000000
def v1022 : W := 0xffff87e07fffffff6f82c03ff6d2
def v1023 : W := 0xffff87007fffc7ff7f86493df7c6
def v1024 : W := 0xffff87007fffc7ff6f8b403df6c3
def v1025 : W := 0xffff87007fffc7f77f8d083db7c5
def v1026 : W := 0xffff871c7ffffff77f84183dbfe4
def v1027 : W := 0xffff87ff87fffffe7f86db036db6
def v1028 : W := 0xffff87ff800000fe7d8649000000
def v1029 : W := 0xffff87ffffffc0ff7f86493db6c0
def v1030 : W := 0xffffff1c000000f6fdad0c000000
def v1031 : W := 0xfffff8e07ffff8f76fd0a07fb6d8
def v1032 : W := 0xfffff8007fffc0f7efb924bdb6c0
def v1033 : W := 0xfffff800000000f6edb924800000
def v1034 : W := 0xfffff8007fffc0f76fd9207db6c9
def v1035 : W := 0xfffff8007fffc0f7eff024fdb6c8
def v1036 : W := 0xfffff8007fffc0f7efe9047db6c9
def v1037 : W := 0xfffff81c7ffff8f7efe0147dbee8
def v1038 : W := 0xfffffffc7ffffffffffffc7fffff
def v1039 : W := 0xffffffe0000000fe6d9b60000000
def v1040 : W := 0xffffff1c7fffc0f7ffad0c3db6c0
def v1041 : W := 0xffffff1c7c0ffff7fded1c6c0b6d
def v1042 : W := 0xffffffe07fffc0ff6f9b603db6c0
def v1043 : W := 0xffffffe07ff03ffe6ddbe05ed01b
def v1044 : W := 0xffffffff87ffc0feffbf6d812480
def v1045 : W := 0xffffffff83f000fefdbfed92d012
def v1046 : W := 0xffffffff800fc0feffbf7f812da4
def v1047 : W := 0xffffffff80003ffefdffedc2401b
def v1048 : W := 0xffffffff80003ffefdff7dc0092d
def v1049 : W := 0xffffffff80003ffefdbfff824936
def v1050 : W := 0xffffffff800e00ffffbf7fa10e20
def v1051 : W := 0xffffffff838000feffbfef938410
def v1052 : W := 0xffffffff800fc0ffffbf6da126c0
def v1053 : W := 0xffffffff800fc0fffdbf7da00b64
def v1054 : W := 0xffffffff838e38feffbfff830c30
def v1055 : W := 0xffffffff83f000feffbfef836492
def v1056 : W := 0xffffffff83f000feffbf6d91b480
def v1057 : W := 0xffffffff840ffffefdbf7d800924
def v1058 : W := 0xffffffff87f03ffefdbfed824012
def v1059 : W := 0xfffffffff80000fffdbf6dbc9240
def v1060 : W := 0xfffffffff80000fefdff6ddc9009
def v1061 : W := 0xfffffffff80000fffdff6dec0249
def v1062 : W := 0xfffffffffc0fc0fffdbf6dac0240
def v1063 : W := 0xfffffffffc003ffefdff6dcc0009
def v1064 : W := 0xffffffffff8fffffffffffff8f7d
def v1065 : W := 0xffffffffffffffffffefdf7fffff
def v1066 : W := 0xfffffffffffffffbf6fffeffdf7f
def v1067 : W := 0xfffffffffffe3fffffffffffde3b
def v1068 : W := 0xfffffffffffff8ffffffffffbef8
def v1069 : W := 0xfffffffffffffff7fffdbeffbffd
def v1070 : W := 0xffffffffffffffffdbffffffffbf
def v1071 : W := 0xffffffffffffffff7fdffb7fffff
def v1072 : W := 0xfffffffffffffffeffffffdffdbf
def v1073 : W := 0xfffffffffffffffdffffffffefff
def v1074 : W := 0xffffffffffffffffbf7fff7fffff
def v1075 : W := 0xfffffffffffffffffdfffdfedb7f
def v1076 : W := 0xffffffffffffffffeffbf6fffefb
def v1077 : W := 0xffffffffffffffffffbfffbffff6
def v1078 : W := 0xffffffffffffffffffffedfff6db
def v1079 : W := 0xffffffffffffffffffff7dfdbfed
def v1080 : W := 0xfffffffffffffffffff6fffffffe
def v1081 : W := 0xffffffffffffffffffffffef6fff
def v1082 : W := 0xffffffff800038fefdffffc20838
def v1083 : W := 0xffff800007ffc0f66f8000012480

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (3941132424 * 2 ^ 32 + 3936395264) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v0,v6,v7,v8] (.node [v9,v0,v6,v2] .nil .nil) (.node [v0,v1,v7,v10] .nil .nil))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4ll : BinaryTree (List W) := (.node [v11,v0,v12,v13,v3] (.node [v14,v15,v1,v2,v3] (.node [v14,v16,v0,v3,v4] (.node [v14,v17,v0,v1,v4] (.node [v14,v18,v0,v1,v3] (.node [v14,v9,v0,v1,v2] .nil .nil) .nil) (.node [v14,v19,v0,v2,v4] (.node [v14,v20,v0,v2,v3] .nil .nil) .nil)) (.node [v14,v0,v1,v7,v8] (.node [v14,v0,v1,v21,v22] (.node [v14,v0,v1,v23,v24] .nil .nil) .nil) (.node [v14,v25,v1,v2,v4] .nil .nil))) (.node [v26,v20,v0,v2,v3] (.node [v27,v16,v0,v3,v4] (.node [v14,v2,v28,v3,v4] (.node [v14,v1,v29,v3,v4] .nil .nil) .nil) (.node [v30,v19,v0,v2,v4] .nil .nil)) (.node [v31,v17,v0,v1,v5] (.node [v32,v2,v28,v3,v4] (.node [v33,v1,v29,v3,v4] .nil .nil) .nil) (.node [v34,v1,v29,v3,v5] .nil .nil)))) (.node [v35,v2,v28,v4,v5] (.node [v36,v0,v1,v2,v3] (.node [v36,v37,v0,v2,v3] (.node [v11,v2,v28,v3,v5] (.node [v11,v0,v12,v2,v38] .nil .nil) .nil) (.node [v36,v0,v39,v2,v3] .nil .nil)) (.node [v35,v0,v12,v13,v4] (.node [v40,v1,v29,v4,v5] (.node [v41,v18,v0,v1,v5] .nil .nil) .nil) (.node [v35,v0,v12,v2,v42] .nil .nil))) (.node [v9,v43,v0,v1,v5] (.node [v44,v0,v1,v2,v4] (.node [v44,v0,v45,v2,v4] (.node [v44,v46,v0,v2,v4] .nil .nil) .nil) (.node [v9,v47,v0,v1,v2] .nil .nil)) (.node [v9,v0,v1,v2,v5] (.node [v9,v0,v1,v7,v5] (.node [v9,v0,v12,v1,v2] .nil .nil) .nil) (.node [v9,v0,v1,v2,v48] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := (.node [v49,v29,v3,v4,v5] (.node [v18,v0,v1,v22,v5] (.node [v50,v28,v3,v4,v5] (.node [v51,v2,v38,v42,v5] (.node [v51,v13,v3,v42,v5] (.node [v51,v13,v38,v4,v5] .nil .nil) .nil) (.node [v50,v0,v12,v3,v42] (.node [v50,v0,v12,v38,v4] .nil .nil) .nil)) (.node [v52,v0,v1,v3,v4] (.node [v52,v0,v53,v3,v4] (.node [v52,v54,v0,v3,v4] .nil .nil) .nil) (.node [v18,v0,v12,v1,v3] .nil .nil))) (.node [v55,v12,v3,v4,v56] (.node [v17,v0,v1,v24,v5] (.node [v17,v0,v12,v1,v4] (.node [v18,v0,v1,v3,v5] .nil .nil) .nil) (.node [v17,v0,v1,v4,v5] .nil .nil)) (.node [v55,v1,v57,v4,v58] (.node [v55,v59,v3,v60,v5] (.node [v55,v59,v57,v4,v5] .nil .nil) .nil) (.node [v55,v1,v3,v60,v58] .nil .nil)))) (.node [v61,v0,v1,v2,v3] (.node [v20,v0,v12,v2,v3] (.node [v62,v63,v2,v3,v4] (.node [v62,v0,v13,v3,v4] (.node [v64,v0,v2,v3,v4] .nil .nil) .nil) (.node [v65,v0,v2,v3,v4] .nil .nil)) (.node [v20,v0,v2,v3,v5] (.node [v20,v0,v2,v3,v66] (.node [v20,v0,v67,v2,v3] .nil .nil) .nil) (.node [v20,v0,v2,v3,v68] .nil .nil))) (.node [v19,v0,v2,v4,v69] (.node [v19,v0,v2,v70,v4] (.node [v19,v0,v71,v2,v4] (.node [v19,v0,v12,v2,v4] .nil .nil) .nil) (.node [v19,v0,v2,v4,v5] .nil .nil)) (.node [v16,v0,v72,v3,v4] (.node [v16,v0,v12,v3,v4] (.node [v73,v0,v1,v2,v4] .nil .nil) .nil) (.node [v16,v0,v74,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by decide +kernel
def tree_4l : BinaryTree (List W) := .node [v47,v0,v1,v7,v8] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rl : BinaryTree (List W) := (.node [v0,v12,v2,v75,v4] (.node [v0,v12,v1,v21,v22] (.node [v0,v76,v12,v3,v4] (.node [v77,v12,v2,v78,v4] (.node [v79,v0,v1,v3,v4] (.node [v16,v0,v3,v4,v80] .nil .nil) .nil) (.node [v0,v81,v82,v3,v4] (.node [v83,v12,v2,v3,v84] .nil .nil) .nil)) (.node [v0,v85,v2,v3,v86] (.node [v0,v87,v2,v88,v4] (.node [v0,v89,v3,v4,v5] .nil .nil) .nil) (.node [v0,v12,v1,v23,v24] .nil .nil))) (.node [v0,v12,v13,v3,v42] (.node [v0,v12,v90,v2,v3] (.node [v0,v12,v91,v2,v4] (.node [v0,v12,v1,v7,v8] .nil .nil) .nil) (.node [v0,v12,v13,v38,v4] .nil .nil)) (.node [v0,v12,v92,v3,v4] (.node [v0,v12,v93,v3,v4] (.node [v0,v12,v13,v3,v4] .nil .nil) .nil) (.node [v0,v12,v94,v3,v4] .nil .nil)))) (.node [v0,v12,v2,v3,v95] (.node [v0,v12,v2,v96,v4] (.node [v0,v12,v2,v97,v4] (.node [v0,v12,v2,v38,v4] (.node [v0,v12,v2,v38,v42] .nil .nil) .nil) (.node [v0,v12,v2,v98,v4] .nil .nil)) (.node [v0,v12,v2,v3,v99] (.node [v0,v12,v2,v3,v42] (.node [v0,v12,v2,v3,v100] .nil .nil) .nil) (.node [v0,v12,v2,v3,v101] .nil .nil))) (.node [v0,v102,v2,v3,v4] (.node [v0,v103,v2,v3,v4] (.node [v0,v104,v2,v3,v4] (.node [v0,v105,v13,v3,v4] .nil .nil) .nil) (.node [v0,v106,v2,v3,v4] .nil .nil)) (.node [v0,v6,v2,v8,v107] (.node [v0,v53,v108,v3,v4] (.node [v0,v109,v2,v3,v4] .nil .nil) .nil) (.node [v0,v6,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := (.node [v15,v12,v1,v2,v3] (.node [v0,v1,v2,v110,v5] (.node [v0,v1,v21,v22,v5] (.node [v0,v1,v23,v24,v5] (.node [v0,v1,v23,v111,v5] (.node [v0,v39,v2,v3,v112] .nil .nil) .nil) (.node [v0,v1,v21,v113,v5] (.node [v0,v1,v114,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v7,v8,v48] (.node [v0,v1,v7,v8,v5] (.node [v0,v1,v115,v3,v5] .nil .nil) .nil) (.node [v0,v1,v116,v3,v4] .nil .nil))) (.node [v0,v1,v2,v117,v118] (.node [v0,v1,v2,v10,v107] (.node [v0,v1,v2,v3,v119] (.node [v0,v1,v2,v120,v4] .nil .nil) .nil) (.node [v0,v1,v2,v121,v122] .nil .nil)) (.node [v25,v12,v1,v2,v4] (.node [v123,v124,v2,v3,v4] (.node [v125,v1,v2,v3,v4] .nil .nil) .nil) (.node [v25,v1,v2,v4,v5] .nil .nil)))) (.node [v1,v29,v3,v60,v5] (.node [v12,v1,v29,v3,v4] (.node [v126,v1,v2,v3,v4] (.node [v126,v124,v2,v3,v4] (.node [v15,v1,v2,v3,v5] .nil .nil) .nil) (.node [v126,v127,v2,v3,v4] .nil .nil)) (.node [v59,v29,v3,v4,v5] (.node [v105,v2,v28,v3,v4] (.node [v12,v2,v28,v3,v4] .nil .nil) .nil) (.node [v1,v29,v57,v4,v5] .nil .nil))) (.node [v2,v28,v38,v4,v5] (.node [v1,v2,v128,v3,v4] (.node [v1,v29,v3,v4,v5] (.node [v1,v29,v3,v4,v58] .nil .nil) .nil) (.node [v13,v28,v3,v4,v5] .nil .nil)) (.node [v2,v28,v3,v4,v5] (.node [v2,v28,v3,v4,v129] (.node [v2,v28,v3,v42,v5] .nil .nil) .nil) (.node [v2,v28,v3,v4,v130] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v45,v2,v131,v4] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v16,v0,v3,v4,v5] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lllll : BinaryTree (List W) := (.node [v132,v126,v1,v2,v3,v4] (.node [v133,v0,v12,v2,v3,v4] (.node [v134,v0,v1,v2,v131,v4] (.node [v135,v0,v12,v2,v3,v4] (.node [v136,v0,v12,v2,v3,v4] (.node [v137,v0,v12,v2,v3,v4] .nil .nil) .nil) (.node [v138,v0,v1,v2,v3,v112] .nil .nil)) (.node [v139,v0,v1,v108,v3,v4] (.node [v140,v0,v1,v2,v3,v4] .nil .nil) (.node [v141,v123,v1,v2,v3,v4] .nil .nil))) (.node [v132,v123,v1,v2,v3,v4] (.node [v142,v0,v12,v2,v3,v4] (.node [v143,v0,v12,v2,v3,v4] .nil .nil) (.node [v132,v144,v1,v2,v3,v4] .nil .nil)) (.node [v132,v145,v1,v2,v3,v4] (.node [v132,v145,v124,v2,v3,v4] .nil .nil) (.node [v132,v145,v127,v2,v3,v4] .nil .nil)))) (.node [v146,v0,v45,v2,v3,v4] (.node [v147,v0,v12,v2,v3,v4] (.node [v148,v0,v12,v2,v3,v4] (.node [v148,v149,v1,v2,v3,v4] .nil .nil) (.node [v148,v0,v124,v2,v3,v4] .nil .nil)) (.node [v147,v0,v1,v150,v3,v4] (.node [v147,v0,v53,v2,v3,v4] .nil .nil) (.node [v146,v0,v12,v2,v3,v4] .nil .nil))) (.node [v151,v0,v1,v2,v3,v152] (.node [v151,v0,v12,v2,v3,v4] (.node [v146,v0,v1,v2,v153,v4] .nil .nil) (.node [v151,v0,v39,v2,v3,v4] .nil .nil)) (.node [v154,v0,v1,v2,v3,v4] (.node [v154,v0,v59,v2,v3,v4] .nil .nil) (.node [v14,v155,v156,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := (.node [v14,v55,v1,v3,v4,v157] (.node [v14,v41,v0,v1,v2,v4] (.node [v14,v11,v0,v1,v2,v3] (.node [v14,v31,v0,v1,v2,v3] (.node [v14,v158,v159,v0,v1,v2] (.node [v14,v160,v161,v0,v1,v3] .nil .nil) .nil) (.node [v14,v34,v0,v1,v2,v3] .nil .nil)) (.node [v14,v162,v163,v0,v2,v4] (.node [v14,v164,v165,v1,v2,v4] .nil .nil) (.node [v14,v166,v167,v0,v1,v4] .nil .nil))) (.node [v14,v51,v2,v3,v4,v168] (.node [v14,v35,v0,v1,v2,v4] (.node [v14,v40,v0,v1,v2,v4] .nil .nil) (.node [v14,v169,v170,v0,v3,v4] .nil .nil)) (.node [v14,v171,v172,v1,v3,v4] (.node [v14,v43,v0,v1,v3,v4] .nil .nil) (.node [v14,v50,v0,v1,v3,v4] .nil .nil)))) (.node [v14,v64,v0,v2,v3,v4] (.node [v14,v37,v0,v2,v3,v4] (.node [v14,v54,v0,v2,v3,v4] (.node [v14,v173,v0,v2,v3,v4] .nil .nil) (.node [v14,v46,v0,v2,v3,v4] .nil .nil)) (.node [v14,v49,v0,v2,v3,v4] (.node [v14,v174,v63,v2,v3,v4] .nil .nil) (.node [v14,v175,v0,v2,v3,v4] .nil .nil))) (.node [v14,v0,v87,v2,v176,v4] (.node [v14,v83,v1,v2,v3,v177] (.node [v14,v77,v1,v2,v178,v4] .nil .nil) (.node [v14,v0,v81,v179,v3,v4] .nil .nil)) (.node [v14,v0,v12,v2,v3,v4] (.node [v14,v0,v85,v2,v3,v180] .nil .nil) (.node [v14,v0,v181,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v14,v182,v183,v0,v2,v3] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrl : BinaryTree (List W) := (.node [v14,v0,v1,v2,v3,v60] (.node [v14,v0,v1,v21,v3,v184] (.node [v14,v0,v45,v2,v3,v4] (.node [v14,v0,v124,v2,v3,v4] (.node [v14,v0,v185,v2,v3,v4] (.node [v14,v0,v186,v2,v3,v4] .nil .nil) .nil) (.node [v14,v0,v53,v2,v3,v4] .nil .nil)) (.node [v14,v0,v59,v2,v3,v4] (.node [v14,v0,v39,v2,v3,v4] .nil .nil) (.node [v14,v0,v1,v23,v187,v4] .nil .nil))) (.node [v14,v0,v1,v2,v22,v4] (.node [v14,v0,v1,v13,v3,v4] (.node [v14,v0,v1,v7,v3,v4] .nil .nil) (.node [v14,v0,v1,v2,v8,v107] .nil .nil)) (.node [v14,v0,v1,v2,v38,v4] (.node [v14,v0,v1,v2,v57,v4] .nil .nil) (.node [v14,v0,v1,v2,v3,v24] .nil .nil)))) (.node [v188,v0,v1,v2,v3,v4] (.node [v14,v0,v189,v2,v3,v4] (.node [v14,v0,v1,v2,v3,v4] (.node [v14,v0,v1,v2,v3,v42] .nil .nil) (.node [v14,v0,v190,v2,v3,v4] .nil .nil)) (.node [v14,v0,v127,v2,v3,v4] (.node [v14,v0,v191,v2,v3,v4] .nil .nil) (.node [v192,v0,v1,v2,v3,v4] .nil .nil))) (.node [v193,v0,v1,v2,v3,v4] (.node [v194,v0,v1,v2,v3,v4] (.node [v195,v0,v1,v2,v3,v4] .nil .nil) (.node [v196,v0,v1,v2,v3,v4] .nil .nil)) (.node [v197,v0,v1,v2,v3,v4] (.node [v198,v0,v1,v2,v3,v4] .nil .nil) (.node [v199,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := (.node [v200,v44,v0,v1,v2,v4] (.node [v201,v0,v1,v202,v3,v4] (.node [v201,v52,v0,v1,v3,v4] (.node [v203,v0,v1,v2,v3,v4] (.node [v204,v0,v1,v2,v3,v4] (.node [v205,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v201,v206,v0,v1,v3,v4] .nil .nil)) (.node [v201,v0,v53,v2,v3,v4] (.node [v201,v0,v124,v2,v3,v4] .nil .nil) (.node [v201,v0,v1,v150,v3,v4] .nil .nil))) (.node [v207,v0,v1,v2,v3,v4] (.node [v208,v0,v1,v2,v3,v4] (.node [v209,v0,v1,v2,v3,v4] .nil .nil) (.node [v210,v0,v1,v2,v3,v4] .nil .nil)) (.node [v27,v0,v1,v2,v3,v4] (.node [v27,v0,v81,v179,v3,v4] .nil .nil) (.node [v200,v211,v0,v1,v2,v4] .nil .nil)))) (.node [v212,v36,v0,v1,v2,v3] (.node [v213,v0,v1,v2,v3,v4] (.node [v200,v0,v1,v2,v153,v4] (.node [v200,v0,v45,v2,v3,v4] .nil .nil) (.node [v214,v0,v1,v2,v3,v4] .nil .nil)) (.node [v30,v0,v1,v2,v3,v4] (.node [v30,v0,v87,v2,v176,v4] .nil .nil) (.node [v212,v215,v0,v1,v2,v3] .nil .nil))) (.node [v26,v0,v85,v2,v3,v180] (.node [v212,v0,v1,v2,v3,v152] (.node [v212,v0,v39,v2,v3,v4] .nil .nil) (.node [v216,v0,v1,v2,v3,v4] .nil .nil)) (.node [v217,v0,v1,v2,v3,v4] (.node [v26,v0,v1,v2,v3,v4] .nil .nil) (.node [v33,v34,v0,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v218,v0,v1,v2,v3,v4] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v14,v0,v219,v2,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrll : BinaryTree (List W) := (.node [v32,v0,v127,v2,v3,v4] (.node [v32,v51,v2,v3,v4,v168] (.node [v33,v0,v1,v2,v3,v60] (.node [v33,v0,v59,v2,v3,v4] (.node [v33,v49,v0,v2,v3,v4] (.node [v33,v55,v1,v3,v4,v157] .nil .nil) .nil) (.node [v33,v0,v1,v2,v57,v4] .nil .nil)) (.node [v32,v11,v0,v1,v2,v3] (.node [v33,v0,v1,v2,v3,v4] .nil .nil) (.node [v32,v35,v0,v1,v2,v4] .nil .nil))) (.node [v32,v0,v1,v13,v3,v4] (.node [v32,v173,v0,v2,v3,v4] (.node [v32,v50,v0,v1,v3,v4] .nil .nil) (.node [v32,v0,v12,v2,v3,v4] .nil .nil)) (.node [v32,v0,v1,v2,v3,v42] (.node [v32,v0,v1,v2,v38,v4] .nil .nil) (.node [v32,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v220,v0,v1,v2,v8,v5] (.node [v221,v0,v1,v2,v3,v4] (.node [v222,v0,v1,v2,v3,v4] (.node [v223,v0,v1,v2,v3,v4] .nil .nil) (.node [v224,v0,v1,v2,v3,v4] .nil .nil)) (.node [v225,v0,v1,v2,v3,v4] (.node [v226,v0,v1,v2,v3,v4] .nil .nil) (.node [v227,v0,v1,v2,v3,v4] .nil .nil))) (.node [v155,v228,v1,v2,v3,v5] (.node [v155,v0,v85,v12,v2,v3] (.node [v229,v0,v1,v21,v3,v5] .nil .nil) (.node [v155,v230,v1,v2,v3,v5] .nil .nil)) (.node [v155,v156,v1,v2,v3,v5] (.node [v155,v156,v12,v1,v2,v3] .nil .nil) (.node [v155,v15,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := (.node [v158,v0,v1,v7,v3,v5] (.node [v160,v161,v0,v1,v3,v5] (.node [v182,v20,v0,v2,v3,v5] (.node [v182,v183,v0,v2,v3,v5] (.node [v182,v183,v0,v67,v2,v3] (.node [v182,v183,v0,v12,v2,v3] .nil .nil) .nil) (.node [v182,v183,v0,v2,v3,v68] .nil .nil)) (.node [v231,v0,v12,v2,v3,v4] (.node [v182,v0,v232,v2,v3,v5] .nil .nil) (.node [v160,v161,v0,v12,v1,v3] .nil .nil))) (.node [v160,v0,v1,v233,v3,v5] (.node [v160,v0,v1,v2,v22,v5] (.node [v160,v18,v0,v1,v3,v5] .nil .nil) (.node [v160,v0,v1,v234,v3,v5] .nil .nil)) (.node [v158,v159,v0,v1,v2,v5] (.node [v158,v159,v0,v12,v1,v2] .nil .nil) (.node [v158,v9,v0,v1,v2,v5] .nil .nil)))) (.node [v215,v0,v45,v2,v3,v4] (.node [v31,v0,v1,v23,v187,v5] (.node [v235,v0,v1,v2,v3,v5] (.node [v158,v0,v1,v2,v236,v5] .nil .nil) (.node [v31,v0,v12,v1,v2,v3] .nil .nil)) (.node [v215,v36,v0,v1,v2,v3] (.node [v31,v0,v1,v2,v3,v5] .nil .nil) (.node [v215,v237,v0,v1,v2,v3] .nil .nil))) (.node [v34,v55,v1,v3,v5,v157] (.node [v238,v0,v1,v2,v3,v5] (.node [v215,v0,v1,v2,v239,v3] .nil .nil) (.node [v34,v40,v0,v1,v2,v5] .nil .nil)) (.node [v34,v0,v12,v1,v2,v3] (.node [v34,v49,v0,v2,v3,v5] .nil .nil) (.node [v34,v0,v59,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v240,v237,v0,v1,v2,v3] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrl : BinaryTree (List W) := (.node [v36,v0,v1,v2,v3] (.node [v11,v0,v1,v2,v38,v5] (.node [v11,v50,v0,v1,v3,v5] (.node [v11,v35,v0,v1,v2,v5] (.node [v34,v0,v1,v2,v3,v5] (.node [v34,v0,v1,v2,v3,v58] .nil .nil) .nil) (.node [v11,v51,v2,v3,v5,v168] .nil .nil)) (.node [v11,v0,v12,v2,v3,v168] (.node [v11,v0,v12,v1,v2,v3] .nil .nil) (.node [v11,v0,v1,v13,v3,v5] .nil .nil))) (.node [v241,v0,v1,v2,v3,v5] (.node [v11,v0,v1,v2,v3,v5] (.node [v11,v0,v1,v2,v3,v129] .nil .nil) (.node [v242,v0,v1,v2,v3,v5] .nil .nil)) (.node [v243,v0,v1,v2,v3,v5] (.node [v244,v0,v1,v2,v3,v5] .nil .nil) (.node [v245,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v164,v246,v1,v2,v4,v5] (.node [v36,v0,v1,v2,v3,v247] (.node [v36,v0,v1,v2,v3,v4] (.node [v36,v0,v1,v2,v3,v248] .nil .nil) (.node [v36,v0,v1,v2,v3,v5] .nil .nil)) (.node [v164,v0,v87,v12,v2,v4] (.node [v249,v0,v1,v23,v4,v5] .nil .nil) (.node [v164,v250,v1,v2,v4,v5] .nil .nil))) (.node [v251,v252,v0,v1,v2,v4] (.node [v164,v165,v1,v2,v4,v5] (.node [v164,v165,v12,v1,v2,v4] .nil .nil) (.node [v164,v25,v1,v2,v4,v5] .nil .nil)) (.node [v162,v163,v0,v71,v2,v4] (.node [v162,v163,v0,v12,v2,v4] .nil .nil) (.node [v162,v163,v0,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := (.node [v41,v0,v1,v21,v184,v5] (.node [v166,v0,v1,v2,v24,v5] (.node [v253,v0,v1,v2,v3,v4] (.node [v254,v0,v12,v2,v3,v4] (.node [v162,v0,v255,v2,v4,v5] (.node [v162,v19,v0,v2,v4,v5] .nil .nil) .nil) (.node [v256,v0,v1,v2,v3,v4] .nil .nil)) (.node [v166,v167,v0,v1,v4,v5] (.node [v166,v167,v0,v12,v1,v4] .nil .nil) (.node [v166,v17,v0,v1,v4,v5] .nil .nil))) (.node [v159,v0,v1,v7,v4,v5] (.node [v166,v0,v1,v257,v4,v5] (.node [v166,v0,v1,v258,v4,v5] .nil .nil) (.node [v159,v9,v0,v1,v2,v5] .nil .nil)) (.node [v259,v0,v1,v2,v4,v5] (.node [v159,v0,v1,v2,v260,v5] .nil .nil) (.node [v41,v0,v12,v1,v2,v4] .nil .nil)))) (.node [v40,v49,v0,v2,v4,v5] (.node [v211,v0,v39,v2,v3,v4] (.node [v211,v44,v0,v1,v2,v4] (.node [v41,v0,v1,v2,v4,v5] .nil .nil) (.node [v211,v252,v0,v1,v2,v4] .nil .nil)) (.node [v261,v0,v1,v2,v4,v5] (.node [v211,v0,v1,v2,v262,v4] .nil .nil) (.node [v40,v55,v1,v4,v5,v157] .nil .nil))) (.node [v40,v0,v1,v2,v4,v58] (.node [v40,v0,v59,v2,v4,v5] (.node [v40,v0,v12,v1,v2,v4] .nil .nil) (.node [v40,v0,v1,v2,v60,v5] .nil .nil)) (.node [v35,v51,v2,v4,v5,v168] (.node [v40,v0,v1,v2,v4,v5] .nil .nil) (.node [v35,v50,v0,v1,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v162,v163,v0,v2,v4,v69] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v34,v0,v1,v2,v57,v5] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v33,v40,v0,v1,v2,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrlll : BinaryTree (List W) := (.node [v9,v0,v1,v2,v8,v5] (.node [v263,v0,v1,v2,v4,v5] (.node [v35,v0,v1,v2,v4,v5] (.node [v35,v0,v1,v2,v42,v5] (.node [v35,v0,v1,v13,v4,v5] (.node [v35,v0,v12,v2,v4,v168] .nil .nil) .nil) (.node [v35,v0,v1,v2,v4,v129] .nil .nil)) (.node [v264,v0,v1,v2,v4,v5] (.node [v265,v0,v1,v2,v4,v5] .nil .nil) (.node [v266,v0,v1,v2,v4,v5] .nil .nil))) (.node [v44,v0,v1,v2,v4] (.node [v44,v0,v1,v2,v267,v4] (.node [v268,v0,v1,v2,v4,v5] .nil .nil) (.node [v44,v0,v1,v2,v3,v4] .nil .nil)) (.node [v44,v0,v1,v2,v4,v269] (.node [v44,v0,v1,v2,v4,v5] .nil .nil) (.node [v270,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v271,v272,v0,v1,v3,v4] (.node [v9,v0,v1,v2,v5] (.node [v9,v0,v1,v2,v4,v5] (.node [v9,v0,v1,v2,v3,v5] .nil .nil) (.node [v9,v0,v1,v2,v107,v5] .nil .nil)) (.node [v47,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v8,v107] .nil .nil) (.node [v273,v0,v81,v3,v4,v5] .nil .nil))) (.node [v169,v170,v0,v3,v4,v80] (.node [v169,v170,v0,v72,v3,v4] (.node [v169,v170,v0,v12,v3,v4] .nil .nil) (.node [v169,v170,v0,v3,v4,v5] .nil .nil)) (.node [v169,v0,v274,v3,v4,v5] (.node [v169,v16,v0,v3,v4,v5] .nil .nil) (.node [v275,v0,v12,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := (.node [v161,v18,v0,v1,v3,v5] (.node [v51,v2,v3,v4,v5,v56] (.node [v51,v2,v28,v3,v4,v5] (.node [v51,v12,v2,v3,v4,v168] (.node [v51,v0,v13,v3,v4,v5] (.node [v51,v50,v3,v4,v5,v168] .nil .nil) .nil) (.node [v51,v13,v3,v4,v5,v168] .nil .nil)) (.node [v51,v2,v3,v42,v5,v168] (.node [v51,v2,v38,v4,v5,v168] .nil .nil) (.node [v51,v2,v3,v4,v129,v168] .nil .nil))) (.node [v167,v17,v0,v1,v4,v5] (.node [v276,v2,v3,v4,v5,v168] (.node [v51,v2,v3,v4,v5,v168] .nil .nil) (.node [v277,v0,v12,v2,v3,v4] .nil .nil)) (.node [v167,v0,v1,v278,v4,v5] (.node [v167,v0,v1,v3,v24,v5] .nil .nil) (.node [v279,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v171,v0,v81,v12,v3,v4] (.node [v43,v0,v1,v8,v107,v5] (.node [v161,v0,v1,v3,v280,v5] (.node [v161,v0,v1,v22,v4,v5] .nil .nil) (.node [v43,v0,v12,v1,v3,v4] .nil .nil)) (.node [v206,v52,v0,v1,v3,v4] (.node [v43,v0,v1,v3,v4,v5] .nil .nil) (.node [v206,v272,v0,v1,v3,v4] .nil .nil))) (.node [v171,v172,v1,v3,v4,v5] (.node [v171,v281,v1,v3,v4,v5] (.node [v171,v0,v59,v3,v4,v5] .nil .nil) (.node [v171,v172,v12,v1,v3,v4] .nil .nil)) (.node [v50,v0,v12,v1,v3,v4] (.node [v171,v1,v29,v3,v4,v5] .nil .nil) (.node [v50,v0,v12,v3,v4,v168] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v282,v1,v2,v3,v4,v283] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrl : BinaryTree (List W) := (.node [v18,v0,v1,v3,v184,v5] (.node [v52,v0,v1,v284,v3,v4] (.node [v285,v0,v1,v3,v4,v5] (.node [v50,v0,v1,v3,v4,v5] (.node [v50,v0,v1,v3,v4,v129] (.node [v50,v0,v1,v3,v42,v5] .nil .nil) .nil) (.node [v286,v0,v1,v3,v4,v5] .nil .nil)) (.node [v287,v0,v1,v3,v4,v5] (.node [v288,v0,v1,v3,v4,v5] .nil .nil) (.node [v289,v0,v1,v3,v4,v5] .nil .nil))) (.node [v52,v0,v1,v3,v4,v290] (.node [v52,v0,v1,v3,v4] (.node [v52,v0,v1,v2,v3,v4] .nil .nil) (.node [v52,v0,v1,v3,v4,v5] .nil .nil)) (.node [v18,v0,v1,v2,v3,v5] (.node [v18,v0,v1,v21,v3,v5] .nil .nil) (.node [v18,v0,v1,v3,v4,v5] .nil .nil)))) (.node [v291,v0,v1,v2,v3,v4] (.node [v17,v0,v1,v3,v4,v5] (.node [v17,v0,v1,v23,v4,v5] (.node [v18,v0,v1,v3,v5] .nil .nil) (.node [v17,v0,v1,v2,v4,v5] .nil .nil)) (.node [v17,v0,v1,v4,v5] (.node [v17,v0,v1,v187,v4,v5] .nil .nil) (.node [v292,v0,v1,v2,v3,v5] .nil .nil))) (.node [v170,v0,v81,v12,v3,v4] (.node [v293,v0,v12,v2,v3,v4] (.node [v294,v0,v12,v2,v3,v4] .nil .nil) (.node [v170,v16,v0,v3,v4,v5] .nil .nil)) (.node [v170,v0,v105,v2,v3,v4] (.node [v170,v0,v12,v2,v3,v4] .nil .nil) (.node [v170,v0,v2,v74,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := (.node [v295,v0,v12,v2,v3,v4] (.node [v55,v59,v3,v4,v5,v157] (.node [v55,v49,v3,v4,v5,v157] (.node [v272,v0,v81,v12,v3,v4] (.node [v170,v0,v296,v3,v4,v5] (.node [v170,v0,v297,v3,v4,v5] .nil .nil) .nil) (.node [v298,v0,v1,v2,v3,v4] .nil .nil)) (.node [v55,v0,v59,v3,v4,v5] (.node [v55,v0,v81,v12,v3,v4] .nil .nil) (.node [v55,v12,v1,v3,v4,v157] .nil .nil))) (.node [v55,v1,v3,v4,v58,v157] (.node [v55,v1,v57,v4,v5,v157] (.node [v55,v1,v29,v3,v4,v5] .nil .nil) (.node [v55,v1,v3,v60,v5,v157] .nil .nil)) (.node [v55,v1,v3,v4,v5,v157] (.node [v55,v1,v3,v4,v5,v56] .nil .nil) (.node [v299,v0,v12,v2,v3,v4] .nil .nil)))) (.node [v163,v0,v2,v300,v4,v5] (.node [v163,v0,v87,v12,v2,v4] (.node [v301,v0,v12,v2,v3,v4] (.node [v302,v0,v12,v2,v3,v4] .nil .nil) (.node [v163,v19,v0,v2,v4,v5] .nil .nil)) (.node [v163,v0,v2,v3,v70,v4] (.node [v163,v0,v12,v2,v3,v4] .nil .nil) (.node [v163,v0,v2,v3,v88,v4] .nil .nil))) (.node [v303,v0,v12,v1,v2,v4] (.node [v304,v0,v1,v2,v3,v4] (.node [v252,v0,v87,v12,v2,v4] .nil .nil) (.node [v305,v0,v12,v2,v3,v4] .nil .nil)) (.node [v183,v20,v0,v2,v3,v5] (.node [v303,v0,v1,v2,v4,v5] .nil .nil) (.node [v183,v0,v85,v12,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v170,v0,v2,v82,v3,v4] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v50,v0,v1,v38,v4,v5] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrll : BinaryTree (List W) := (.node [v306,v0,v2,v3,v4,v5] (.node [v173,v0,v2,v3,v42,v5] (.node [v307,v0,v1,v2,v3,v4] (.node [v183,v0,v2,v3,v308,v5] (.node [v183,v0,v2,v3,v4,v86] (.node [v183,v0,v2,v3,v4,v66] .nil .nil) .nil) (.node [v237,v0,v85,v12,v2,v3] .nil .nil)) (.node [v173,v0,v13,v3,v4,v5] (.node [v173,v64,v0,v2,v3,v4] .nil .nil) (.node [v173,v0,v2,v38,v4,v5] .nil .nil))) (.node [v309,v0,v2,v3,v4,v5] (.node [v173,v0,v2,v3,v4,v69] (.node [v173,v0,v2,v3,v4,v80] .nil .nil) (.node [v173,v0,v2,v3,v4,v68] .nil .nil)) (.node [v310,v0,v2,v3,v4,v5] (.node [v311,v0,v2,v3,v4,v5] .nil .nil) (.node [v312,v0,v2,v3,v4,v5] .nil .nil)))) (.node [v46,v0,v12,v2,v3,v4] (.node [v54,v0,v2,v3,v4,v5] (.node [v54,v0,v12,v2,v3,v4] (.node [v313,v0,v2,v3,v4,v5] .nil .nil) (.node [v54,v0,v284,v3,v4,v290] .nil .nil)) (.node [v314,v0,v2,v3,v4,v5] (.node [v54,v0,v2,v3,v4,v80] .nil .nil) (.node [v314,v0,v2,v3,v4,v48] .nil .nil))) (.node [v37,v0,v12,v2,v3,v4] (.node [v46,v0,v2,v3,v4,v5] (.node [v46,v0,v2,v267,v4,v269] .nil .nil) (.node [v46,v0,v2,v3,v4,v69] .nil .nil)) (.node [v37,v0,v2,v3,v4,v5] (.node [v37,v0,v2,v3,v248,v247] .nil .nil) (.node [v37,v0,v2,v3,v4,v68] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := (.node [v315,v0,v12,v2,v3,v4] (.node [v49,v0,v12,v2,v3,v4] (.node [v174,v63,v2,v3,v4,v130] (.node [v174,v63,v105,v2,v3,v4] (.node [v174,v63,v12,v2,v3,v4] (.node [v174,v316,v2,v3,v4,v5] .nil .nil) .nil) (.node [v174,v63,v2,v3,v4,v5] .nil .nil)) (.node [v317,v0,v12,v2,v3,v4] (.node [v174,v2,v28,v3,v4,v5] .nil .nil) (.node [v318,v0,v12,v2,v3,v4] .nil .nil))) (.node [v49,v0,v2,v3,v4,v58] (.node [v49,v0,v2,v57,v4,v5] (.node [v49,v0,v319,v2,v3,v4] .nil .nil) (.node [v49,v0,v2,v3,v60,v5] .nil .nil)) (.node [v49,v0,v2,v3,v4,v320] (.node [v49,v0,v2,v3,v4,v5] .nil .nil) (.node [v321,v0,v12,v2,v3,v4] .nil .nil)))) (.node [v322,v0,v2,v3,v4,v5] (.node [v323,v0,v2,v3,v4,v5] (.node [v324,v0,v2,v3,v4,v5] (.node [v325,v0,v12,v2,v3,v4] .nil .nil) (.node [v326,v0,v2,v3,v4,v5] .nil .nil)) (.node [v327,v0,v2,v3,v4,v5] (.node [v328,v0,v2,v3,v4,v5] .nil .nil) (.node [v329,v0,v2,v3,v4,v5] .nil .nil))) (.node [v330,v63,v2,v3,v4,v5] (.node [v330,v145,v1,v2,v3,v4] (.node [v330,v331,v1,v2,v3,v4] .nil .nil) (.node [v330,v63,v12,v2,v3,v4] .nil .nil)) (.node [v64,v0,v1,v2,v3,v4] (.node [v64,v0,v12,v2,v3,v4] .nil .nil) (.node [v64,v0,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v174,v0,v13,v3,v4,v5] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrl : BinaryTree (List W) := (.node [v332,v0,v12,v1,v2,v3] (.node [v20,v0,v2,v3,v180,v5] (.node [v333,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v2,v3,v4] (.node [v62,v0,v12,v2,v3,v4] (.node [v64,v0,v2,v3,v4,v334] .nil .nil) .nil) (.node [v62,v0,v2,v3,v4,v168] .nil .nil)) (.node [v20,v0,v1,v2,v3,v5] (.node [v20,v0,v85,v2,v3,v5] .nil .nil) (.node [v20,v0,v2,v3,v4,v5] .nil .nil))) (.node [v19,v0,v2,v3,v4,v5] (.node [v19,v0,v87,v2,v4,v5] (.node [v20,v0,v2,v3,v5] .nil .nil) (.node [v19,v0,v1,v2,v4,v5] .nil .nil)) (.node [v19,v0,v2,v4,v5] (.node [v19,v0,v2,v176,v4,v5] .nil .nil) (.node [v335,v0,v12,v2,v3,v4] .nil .nil)))) (.node [v336,v0,v81,v3,v4,v5] (.node [v16,v0,v1,v3,v4,v5] (.node [v337,v0,v1,v2,v3,v4] (.node [v332,v0,v1,v2,v3,v5] .nil .nil) (.node [v16,v0,v81,v3,v4,v5] .nil .nil)) (.node [v16,v0,v179,v3,v4,v5] (.node [v16,v0,v2,v3,v4,v5] .nil .nil) (.node [v16,v0,v3,v4,v5] .nil .nil))) (.node [v77,v12,v1,v2,v178,v4] (.node [v77,v0,v87,v12,v2,v4] (.node [v338,v0,v12,v2,v3,v4] .nil .nil) (.node [v77,v25,v1,v2,v4,v5] .nil .nil)) (.node [v77,v1,v2,v78,v4,v5] (.node [v77,v1,v2,v339,v4,v5] .nil .nil) (.node [v77,v1,v2,v178,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := (.node [v340,v1,v2,v3,v4,v5] (.node [v83,v1,v2,v3,v177,v5] (.node [v83,v15,v1,v2,v3,v5] (.node [v341,v0,v12,v2,v3,v4] (.node [v342,v0,v1,v2,v4,v5] .nil .nil) (.node [v83,v0,v85,v12,v2,v3] .nil .nil)) (.node [v83,v1,v2,v3,v343,v5] (.node [v83,v12,v1,v2,v3,v177] .nil .nil) (.node [v83,v1,v2,v3,v84,v5] .nil .nil))) (.node [v344,v1,v2,v3,v4,v283] (.node [v344,v126,v1,v2,v3,v4] (.node [v345,v0,v12,v2,v3,v4] .nil .nil) (.node [v344,v1,v2,v3,v4,v346] .nil .nil)) (.node [v149,v1,v2,v3,v4,v347] (.node [v344,v1,v2,v3,v4,v347] .nil .nil) (.node [v348,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v123,v12,v2,v3,v4] (.node [v349,v1,v2,v3,v4,v5] (.node [v350,v1,v2,v3,v4,v5] (.node [v351,v1,v2,v3,v4,v5] .nil .nil) (.node [v352,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v353,v12,v2,v3,v4] (.node [v0,v316,v12,v2,v3,v4] .nil .nil) (.node [v0,v354,v12,v2,v3,v4] .nil .nil))) (.node [v0,v355,v12,v2,v3,v4] (.node [v0,v356,v1,v2,v3,v4] (.node [v0,v357,v1,v2,v3,v5] .nil .nil) (.node [v0,v358,v12,v2,v3,v4] .nil .nil)) (.node [v0,v359,v12,v2,v3,v4] (.node [v0,v25,v1,v2,v4,v5] .nil .nil) (.node [v0,v360,v12,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v361,v0,v12,v2,v3,v4] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v64,v0,v2,v3,v4,v5] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v183,v0,v12,v2,v3,v4] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v35,v0,v12,v1,v2,v4] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rllll : BinaryTree (List W) := (.node [v0,v81,v362,v3,v4,v5] (.node [v0,v81,v12,v2,v3,v4] (.node [v0,v63,v105,v2,v3,v4] (.node [v0,v363,v12,v2,v3,v4] (.node [v0,v126,v1,v2,v3,v4] (.node [v0,v145,v124,v2,v3,v4] .nil .nil) .nil) (.node [v0,v63,v12,v2,v3,v4] .nil .nil)) (.node [v0,v364,v12,v2,v3,v4] (.node [v0,v365,v12,v2,v3,v4] .nil .nil) (.node [v0,v366,v1,v367,v3,v4] .nil .nil))) (.node [v0,v81,v2,v74,v3,v4] (.node [v0,v81,v12,v179,v3,v4] (.node [v0,v81,v12,v367,v3,v4] .nil .nil) (.node [v0,v81,v105,v2,v3,v4] .nil .nil)) (.node [v0,v81,v367,v3,v4,v5] (.node [v0,v81,v74,v179,v3,v4] .nil .nil) (.node [v0,v81,v368,v3,v4,v5] .nil .nil)))) (.node [v0,v369,v12,v2,v3,v4] (.node [v0,v370,v12,v2,v3,v4] (.node [v0,v371,v12,v2,v3,v4] (.node [v0,v81,v179,v3,v4,v5] .nil .nil) (.node [v0,v372,v12,v2,v3,v4] .nil .nil)) (.node [v0,v373,v12,v2,v3,v4] (.node [v0,v374,v12,v2,v3,v4] .nil .nil) (.node [v0,v375,v12,v2,v3,v4] .nil .nil))) (.node [v0,v76,v1,v3,v4,v5] (.node [v0,v376,v2,v3,v4,v5] (.node [v0,v377,v2,v3,v4,v5] .nil .nil) (.node [v0,v378,v12,v2,v3,v4] .nil .nil)) (.node [v0,v379,v1,v2,v3,v4] (.node [v0,v380,v1,v3,v4,v5] .nil .nil) (.node [v0,v381,v12,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := (.node [v0,v382,v1,v2,v3,v122] (.node [v0,v87,v2,v176,v4,v5] (.node [v0,v87,v2,v3,v70,v4] (.node [v0,v87,v12,v2,v117,v4] (.node [v0,v87,v12,v2,v3,v4] (.node [v0,v383,v1,v2,v117,v4] .nil .nil) .nil) (.node [v0,v87,v12,v2,v176,v4] .nil .nil)) (.node [v0,v87,v2,v117,v4,v5] (.node [v0,v87,v2,v70,v176,v4] .nil .nil) (.node [v0,v87,v2,v384,v4,v5] .nil .nil))) (.node [v0,v385,v12,v2,v3,v4] (.node [v0,v386,v12,v2,v3,v4] (.node [v0,v387,v12,v2,v3,v4] .nil .nil) (.node [v0,v388,v12,v2,v3,v4] .nil .nil)) (.node [v0,v389,v12,v2,v3,v4] (.node [v0,v390,v12,v2,v3,v4] .nil .nil) (.node [v0,v391,v12,v2,v3,v4] .nil .nil)))) (.node [v0,v85,v2,v3,v180,v5] (.node [v0,v85,v2,v3,v4,v66] (.node [v0,v85,v12,v2,v3,v122] (.node [v0,v85,v12,v2,v3,v4] .nil .nil) (.node [v0,v85,v12,v2,v3,v180] .nil .nil)) (.node [v0,v85,v2,v3,v122,v5] (.node [v0,v85,v2,v3,v66,v180] .nil .nil) (.node [v0,v85,v2,v3,v392,v5] .nil .nil))) (.node [v0,v393,v12,v2,v3,v4] (.node [v0,v394,v12,v2,v3,v4] (.node [v0,v395,v12,v2,v3,v4] .nil .nil) (.node [v0,v396,v12,v2,v3,v4] .nil .nil)) (.node [v0,v397,v12,v2,v3,v4] (.node [v0,v398,v12,v2,v3,v4] .nil .nil) (.node [v0,v399,v12,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v0,v400,v1,v2,v3,v4] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrl : BinaryTree (List W) := (.node [v0,v12,v1,v2,v8,v107] (.node [v0,v12,v1,v21,v3,v184] (.node [v0,v12,v45,v2,v3,v4] (.node [v0,v12,v124,v2,v3,v4] (.node [v0,v401,v1,v2,v3,v4] (.node [v0,v401,v59,v2,v3,v4] .nil .nil) .nil) (.node [v0,v12,v53,v2,v3,v4] .nil .nil)) (.node [v0,v12,v59,v2,v3,v4] (.node [v0,v12,v39,v2,v3,v4] .nil .nil) (.node [v0,v12,v1,v23,v187,v4] .nil .nil))) (.node [v0,v12,v1,v2,v402,v4] (.node [v0,v12,v1,v403,v3,v4] (.node [v0,v12,v1,v7,v3,v4] .nil .nil) (.node [v0,v12,v1,v13,v3,v4] .nil .nil)) (.node [v0,v12,v1,v2,v404,v3] (.node [v0,v12,v1,v2,v405,v4] .nil .nil) (.node [v0,v12,v1,v2,v406,v3] .nil .nil)))) (.node [v0,v12,v1,v2,v3,v407] (.node [v0,v12,v1,v2,v3,v24] (.node [v0,v12,v1,v2,v57,v4] (.node [v0,v12,v1,v2,v22,v4] .nil .nil) (.node [v0,v12,v1,v2,v38,v4] .nil .nil)) (.node [v0,v12,v1,v2,v3,v42] (.node [v0,v12,v1,v2,v3,v60] .nil .nil) (.node [v0,v12,v1,v2,v3,v4] .nil .nil))) (.node [v0,v12,v1,v2,v408,v4] (.node [v0,v12,v1,v2,v3,v118] (.node [v0,v12,v1,v2,v3,v409] .nil .nil) (.node [v0,v12,v1,v2,v410,v4] .nil .nil)) (.node [v0,v12,v1,v411,v3,v4] (.node [v0,v12,v1,v2,v121,v4] .nil .nil) (.node [v0,v12,v412,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := (.node [v0,v12,v413,v2,v3,v4] (.node [v0,v12,v414,v2,v3,v4] (.node [v0,v12,v415,v2,v3,v4] (.node [v0,v12,v416,v2,v3,v4] (.node [v0,v12,v417,v2,v3,v4] (.node [v0,v12,v418,v2,v3,v4] .nil .nil) .nil) (.node [v0,v12,v232,v2,v3,v4] .nil .nil)) (.node [v0,v12,v419,v2,v3,v4] (.node [v0,v12,v420,v2,v3,v4] .nil .nil) (.node [v0,v12,v255,v2,v3,v4] .nil .nil))) (.node [v0,v12,v421,v2,v3,v4] (.node [v0,v12,v422,v2,v3,v4] (.node [v0,v12,v423,v2,v3,v4] .nil .nil) (.node [v0,v12,v424,v2,v3,v4] .nil .nil)) (.node [v0,v12,v274,v2,v3,v4] (.node [v0,v12,v425,v2,v3,v4] .nil .nil) (.node [v0,v12,v108,v2,v3,v4] .nil .nil)))) (.node [v0,v12,v2,v131,v3,v4] (.node [v0,v12,v13,v3,v4,v168] (.node [v0,v12,v13,v3,v4] (.node [v0,v12,v13,v2,v3,v4] .nil .nil) (.node [v0,v12,v13,v3,v4,v5] .nil .nil)) (.node [v0,v12,v2,v426,v3,v4] (.node [v0,v12,v2,v82,v3,v4] .nil .nil) (.node [v0,v12,v2,v362,v3,v4] .nil .nil))) (.node [v0,v12,v2,v38,v4,v5] (.node [v0,v12,v2,v38,v3,v4] (.node [v0,v12,v2,v427,v3,v4] .nil .nil) (.node [v0,v12,v2,v38,v4] .nil .nil)) (.node [v0,v12,v2,v3,v78,v4] (.node [v0,v12,v2,v38,v4,v168] .nil .nil) (.node [v0,v12,v2,v3,v88,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v12,v127,v2,v3,v4] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v428,v12,v2,v3,v4] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrll : BinaryTree (List W) := (.node [v0,v12,v2,v3,v4,v429] (.node [v0,v12,v2,v3,v4,v86] (.node [v0,v12,v2,v3,v42,v4] (.node [v0,v12,v2,v3,v430,v4] (.node [v0,v12,v2,v3,v112,v4] (.node [v0,v12,v2,v3,v384,v4] .nil .nil) .nil) (.node [v0,v12,v2,v3,v42] .nil .nil)) (.node [v0,v12,v2,v3,v42,v168] (.node [v0,v12,v2,v3,v42,v5] .nil .nil) (.node [v0,v12,v2,v3,v4,v84] .nil .nil))) (.node [v0,v12,v2,v3,v4,v69] (.node [v0,v12,v2,v3,v4,v392] (.node [v0,v12,v2,v3,v4,v431] .nil .nil) (.node [v0,v12,v2,v3,v4,v80] .nil .nil)) (.node [v0,v12,v2,v3,v4,v432] (.node [v0,v12,v2,v3,v4,v68] .nil .nil) (.node [v0,v12,v2,v3,v4,v433] .nil .nil)))) (.node [v0,v434,v1,v2,v3,v4] (.node [v0,v12,v2,v3,v4,v56] (.node [v0,v12,v2,v3,v4,v435] (.node [v0,v12,v2,v3,v4,v436] .nil .nil) (.node [v0,v12,v2,v3,v4,v334] .nil .nil)) (.node [v0,v12,v2,v3,v4,v437] (.node [v0,v12,v2,v3,v4,v168] .nil .nil) (.node [v0,v438,v1,v2,v3,v4] .nil .nil))) (.node [v0,v439,v1,v2,v3,v4] (.node [v0,v440,v1,v2,v3,v4] (.node [v0,v441,v1,v2,v3,v4] .nil .nil) (.node [v0,v319,v1,v2,v3,v4] .nil .nil)) (.node [v0,v442,v1,v2,v3,v4] (.node [v0,v443,v1,v2,v3,v4] .nil .nil) (.node [v0,v444,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := (.node [v0,v445,v2,v3,v4,v5] (.node [v0,v446,v2,v3,v4,v5] (.node [v0,v447,v2,v3,v4,v5] (.node [v0,v448,v2,v3,v4,v5] (.node [v0,v105,v2,v3,v4,v168] (.node [v0,v105,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v449,v2,v3,v4,v5] .nil .nil)) (.node [v0,v124,v2,v3,v4,v5] (.node [v0,v124,v284,v2,v3,v4] .nil .nil) (.node [v0,v124,v2,v3,v4,v347] .nil .nil))) (.node [v0,v450,v2,v3,v4,v5] (.node [v0,v451,v2,v3,v4,v5] (.node [v0,v452,v2,v3,v4,v5] .nil .nil) (.node [v0,v453,v2,v3,v4,v5] .nil .nil)) (.node [v0,v53,v284,v3,v4,v290] (.node [v0,v53,v284,v2,v3,v4] .nil .nil) (.node [v0,v53,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v454,v2,v3,v4,v5] (.node [v0,v6,v2,v8,v3,v4] (.node [v0,v455,v2,v3,v4,v5] (.node [v0,v456,v2,v3,v4,v5] .nil .nil) (.node [v0,v6,v1,v2,v3,v4] .nil .nil)) (.node [v0,v6,v2,v3,v4,v5] (.node [v0,v6,v2,v3,v4] .nil .nil) (.node [v0,v6,v2,v3,v4,v48] .nil .nil))) (.node [v0,v45,v2,v3,v4,v247] (.node [v0,v45,v2,v267,v4,v269] (.node [v0,v45,v2,v267,v3,v4] .nil .nil) (.node [v0,v45,v2,v3,v4,v5] .nil .nil)) (.node [v0,v457,v2,v3,v4,v5] (.node [v0,v458,v2,v3,v4,v5] .nil .nil) (.node [v0,v459,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v460,v1,v2,v3,v4] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrl : BinaryTree (List W) := (.node [v0,v461,v2,v3,v4,v5] (.node [v0,v59,v2,v57,v4,v5] (.node [v0,v462,v2,v3,v4,v5] (.node [v0,v39,v2,v3,v4,v5] (.node [v0,v39,v2,v3,v248,v247] (.node [v0,v39,v2,v3,v248,v4] .nil .nil) .nil) (.node [v0,v39,v2,v3,v4,v269] .nil .nil)) (.node [v0,v463,v2,v3,v4,v5] (.node [v0,v464,v2,v3,v4,v5] .nil .nil) (.node [v0,v465,v2,v3,v4,v5] .nil .nil))) (.node [v0,v466,v2,v3,v4,v5] (.node [v0,v59,v2,v3,v4,v58] (.node [v0,v59,v2,v3,v60,v5] .nil .nil) (.node [v0,v59,v2,v3,v4,v5] .nil .nil)) (.node [v0,v467,v2,v3,v4,v5] (.node [v0,v468,v2,v3,v4,v5] .nil .nil) (.node [v0,v469,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v470,v2,v3,v4] (.node [v0,v471,v2,v3,v4,v5] (.node [v0,v472,v2,v3,v4,v5] (.node [v0,v473,v2,v3,v4,v5] .nil .nil) (.node [v0,v474,v2,v3,v4,v5] .nil .nil)) (.node [v0,v475,v2,v3,v4,v5] (.node [v0,v476,v2,v3,v4,v5] .nil .nil) (.node [v0,v477,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v478,v2,v3,v4] (.node [v0,v1,v479,v2,v3,v4] (.node [v0,v1,v480,v2,v3,v4] .nil .nil) (.node [v0,v1,v67,v2,v3,v4] .nil .nil)) (.node [v0,v1,v481,v2,v3,v4] (.node [v0,v1,v482,v2,v3,v4] .nil .nil) (.node [v0,v1,v483,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := (.node [v0,v1,v23,v21,v8,v5] (.node [v0,v1,v72,v2,v3,v4] (.node [v0,v1,v29,v3,v4,v5] (.node [v0,v1,v91,v2,v4,v5] (.node [v0,v1,v484,v2,v3,v4] (.node [v0,v1,v485,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v486,v2,v4,v5] .nil .nil)) (.node [v0,v1,v487,v2,v3,v4] (.node [v0,v1,v488,v2,v3,v4] .nil .nil) (.node [v0,v1,v489,v2,v3,v4] .nil .nil))) (.node [v0,v1,v90,v2,v3,v5] (.node [v0,v1,v490,v2,v3,v4] (.node [v0,v1,v491,v2,v3,v4] .nil .nil) (.node [v0,v1,v492,v2,v3,v4] .nil .nil)) (.node [v0,v1,v493,v2,v3,v4] (.node [v0,v1,v494,v2,v3,v5] .nil .nil) (.node [v0,v1,v495,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v23,v496,v4,v5] (.node [v0,v1,v23,v24,v4,v5] (.node [v0,v1,v23,v3,v24,v5] (.node [v0,v1,v23,v2,v24,v5] .nil .nil) (.node [v0,v1,v23,v24,v187,v5] .nil .nil)) (.node [v0,v1,v23,v497,v4,v5] (.node [v0,v1,v23,v24,v5] .nil .nil) (.node [v0,v1,v23,v498,v4,v5] .nil .nil))) (.node [v0,v1,v21,v22,v4,v5] (.node [v0,v1,v21,v2,v22,v5] (.node [v0,v1,v23,v187,v4,v5] .nil .nil) (.node [v0,v1,v21,v22,v3,v5] .nil .nil)) (.node [v0,v1,v21,v22,v5] (.node [v0,v1,v21,v22,v184,v5] .nil .nil) (.node [v0,v1,v21,v3,v497,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v71,v2,v3,v4] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v499,v2,v3,v4,v5] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v12,v2,v3,v500,v4] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrlll : BinaryTree (List W) := (.node [v0,v1,v13,v38,v4,v5] (.node [v0,v1,v501,v3,v4,v5] (.node [v0,v1,v7,v8,v4,v5] (.node [v0,v1,v7,v2,v8,v5] (.node [v0,v1,v21,v3,v184,v5] (.node [v0,v1,v21,v3,v502,v5] .nil .nil) .nil) (.node [v0,v1,v7,v8,v3,v5] .nil .nil)) (.node [v0,v1,v7,v8,v5] (.node [v0,v1,v7,v8,v107,v5] .nil .nil) (.node [v0,v1,v7,v3,v4,v5] .nil .nil))) (.node [v0,v1,v284,v367,v3,v4] (.node [v0,v1,v503,v3,v4,v5] (.node [v0,v1,v504,v3,v4,v5] .nil .nil) (.node [v0,v1,v403,v3,v4,v5] .nil .nil)) (.node [v0,v1,v284,v3,v4,v290] (.node [v0,v1,v284,v3,v4,v505] .nil .nil) (.node [v0,v1,v108,v3,v4,v290] .nil .nil)))) (.node [v0,v1,v506,v3,v4,v5] (.node [v0,v1,v507,v3,v4,v5] (.node [v0,v1,v13,v3,v4,v129] (.node [v0,v1,v13,v3,v42,v5] .nil .nil) (.node [v0,v1,v13,v3,v4,v5] .nil .nil)) (.node [v0,v1,v92,v3,v4,v5] (.node [v0,v1,v93,v3,v4,v5] .nil .nil) (.node [v0,v1,v508,v3,v4,v5] .nil .nil))) (.node [v0,v1,v509,v3,v4,v5] (.node [v0,v1,v510,v3,v4,v5] (.node [v0,v1,v511,v3,v4,v5] .nil .nil) (.node [v0,v1,v512,v3,v4,v5] .nil .nil)) (.node [v0,v1,v94,v3,v4,v5] (.node [v0,v1,v513,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v514,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v515,v3,v4] (.node [v0,v1,v2,v516,v3,v4] (.node [v0,v1,v2,v517,v3,v4] (.node [v0,v1,v2,v406,v3,v5] (.node [v0,v1,v2,v404,v3,v5] (.node [v0,v1,v2,v405,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v518,v3,v4] .nil .nil)) (.node [v0,v1,v2,v519,v3,v4] (.node [v0,v1,v2,v520,v3,v4] .nil .nil) (.node [v0,v1,v2,v74,v3,v4] .nil .nil))) (.node [v0,v1,v2,v8,v498,v5] (.node [v0,v1,v2,v521,v3,v4] (.node [v0,v1,v2,v522,v3,v4] .nil .nil) (.node [v0,v1,v2,v82,v3,v4] .nil .nil)) (.node [v0,v1,v2,v8,v107,v5] (.node [v0,v1,v2,v8,v523,v5] .nil .nil) (.node [v0,v1,v2,v8,v107,v48] .nil .nil)))) (.node [v0,v1,v2,v131,v4,v269] (.node [v0,v1,v2,v524,v4,v5] (.node [v0,v1,v2,v22,v4,v5] (.node [v0,v1,v2,v113,v4,v5] .nil .nil) (.node [v0,v1,v2,v525,v4,v5] .nil .nil)) (.node [v0,v1,v2,v267,v117,v4] (.node [v0,v1,v2,v526,v4,v5] .nil .nil) (.node [v0,v1,v2,v267,v4,v269] .nil .nil))) (.node [v0,v1,v2,v57,v4,v58] (.node [v0,v1,v2,v75,v4,v5] (.node [v0,v1,v2,v527,v4,v269] .nil .nil) (.node [v0,v1,v2,v57,v60,v5] .nil .nil)) (.node [v0,v1,v2,v528,v4,v5] (.node [v0,v1,v2,v57,v4,v5] .nil .nil) (.node [v0,v1,v2,v529,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v402,v4,v5] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v530,v4] (.node [v0,v1,v2,v531,v4,v5] (.node [v0,v1,v2,v97,v4,v5] (.node [v0,v1,v2,v38,v4,v5] (.node [v0,v1,v2,v38,v4,v129] (.node [v0,v1,v2,v38,v42,v5] .nil .nil) .nil) (.node [v0,v1,v2,v532,v4,v5] .nil .nil)) (.node [v0,v1,v2,v533,v4,v5] (.node [v0,v1,v2,v98,v4,v5] .nil .nil) (.node [v0,v1,v2,v534,v4,v5] .nil .nil))) (.node [v0,v1,v2,v535,v4,v5] (.node [v0,v1,v2,v536,v4,v5] (.node [v0,v1,v2,v537,v4,v5] .nil .nil) (.node [v0,v1,v2,v538,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v539,v4] (.node [v0,v1,v2,v96,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v10,v4] .nil .nil)))) (.node [v0,v1,v2,v3,v540,v5] (.node [v0,v1,v2,v3,v541,v4] (.node [v0,v1,v2,v3,v542,v4] (.node [v0,v1,v2,v3,v70,v4] .nil .nil) (.node [v0,v1,v2,v3,v543,v4] .nil .nil)) (.node [v0,v1,v2,v3,v111,v5] (.node [v0,v1,v2,v3,v88,v4] .nil .nil) (.node [v0,v1,v2,v3,v24,v5] .nil .nil))) (.node [v0,v1,v2,v3,v248,v247] (.node [v0,v1,v2,v3,v544,v5] (.node [v0,v1,v2,v3,v545,v5] .nil .nil) (.node [v0,v1,v2,v3,v248,v122] .nil .nil)) (.node [v0,v1,v2,v3,v546,v247] (.node [v0,v1,v2,v3,v112,v247] .nil .nil) (.node [v0,v1,v2,v3,v100,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v95,v5] (.node [v0,v1,v2,v3,v101,v5] (.node [v0,v1,v2,v3,v42,v129] (.node [v0,v1,v2,v3,v547,v5] (.node [v0,v1,v2,v3,v548,v5] (.node [v0,v1,v2,v3,v60,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v549,v5] .nil .nil)) (.node [v0,v1,v2,v3,v550,v5] (.node [v0,v1,v2,v3,v42,v5] .nil .nil) (.node [v0,v1,v2,v3,v99,v5] .nil .nil))) (.node [v0,v1,v2,v3,v551,v5] (.node [v0,v1,v2,v3,v552,v5] (.node [v0,v1,v2,v3,v553,v5] .nil .nil) (.node [v0,v1,v2,v3,v554,v5] .nil .nil)) (.node [v0,v1,v2,v3,v555,v5] (.node [v0,v1,v2,v3,v556,v5] .nil .nil) (.node [v0,v1,v2,v3,v557,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v58] (.node [v0,v1,v2,v3,v4,v558] (.node [v0,v1,v2,v3,v4,v66] (.node [v0,v1,v2,v3,v4,v559] .nil .nil) (.node [v0,v1,v2,v3,v4,v560] .nil .nil)) (.node [v0,v1,v2,v3,v4,v86] (.node [v0,v1,v2,v3,v4,v561] .nil .nil) (.node [v0,v1,v2,v3,v4,v562] .nil .nil))) (.node [v0,v1,v2,v3,v4,v129] (.node [v0,v1,v2,v3,v4,v563] (.node [v0,v1,v2,v3,v4,v564] .nil .nil) (.node [v0,v1,v2,v3,v4,v565] .nil .nil)) (.node [v0,v1,v2,v3,v4,v566] (.node [v0,v1,v2,v3,v4,v567] .nil .nil) (.node [v0,v1,v2,v3,v4,v568] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v60,v58] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v569,v4,v5] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v570] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v571] (.node [v0,v1,v2,v3,v4,v572] (.node [v0,v1,v2,v3,v4,v573] (.node [v0,v1,v2,v3,v4,v574] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v575] .nil .nil)) (.node [v0,v1,v2,v3,v4,v576] (.node [v0,v1,v2,v3,v4,v577] .nil .nil) (.node [v0,v1,v2,v3,v4,v578] .nil .nil))) (.node [v0,v1,v2,v3,v4,v579] (.node [v0,v1,v2,v3,v4,v580] (.node [v0,v1,v2,v3,v4,v581] .nil .nil) (.node [v0,v1,v2,v3,v4,v582] .nil .nil)) (.node [v0,v1,v2,v3,v4,v583] (.node [v0,v1,v2,v3,v4,v584] .nil .nil) (.node [v0,v1,v2,v3,v4,v585] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v586] (.node [v0,v1,v2,v3,v4,v587] (.node [v0,v1,v2,v3,v4,v588] (.node [v0,v1,v2,v3,v4,v589] .nil .nil) (.node [v0,v1,v2,v3,v4,v590] .nil .nil)) (.node [v0,v1,v2,v3,v4,v591] (.node [v0,v1,v2,v3,v4,v592] .nil .nil) (.node [v0,v1,v2,v3,v4,v593] .nil .nil))) (.node [v0,v1,v2,v3,v4,v80] (.node [v0,v1,v2,v3,v4,v594] (.node [v0,v1,v2,v3,v4,v595] .nil .nil) (.node [v0,v1,v2,v3,v4,v596] .nil .nil)) (.node [v0,v1,v2,v3,v4,v597] (.node [v0,v1,v2,v3,v4,v598] .nil .nil) (.node [v0,v1,v2,v3,v4,v599] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v600] (.node [v0,v1,v2,v3,v4,v601] (.node [v0,v1,v2,v3,v4,v130] (.node [v0,v1,v2,v3,v4,v602] (.node [v0,v1,v2,v3,v4,v68] (.node [v0,v1,v2,v3,v4,v603] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v604] .nil .nil)) (.node [v0,v1,v2,v3,v4,v605] (.node [v0,v1,v2,v3,v4,v606] .nil .nil) (.node [v0,v1,v2,v3,v4,v320] .nil .nil))) (.node [v0,v1,v2,v3,v4,v607] (.node [v0,v1,v2,v3,v4,v608] (.node [v0,v1,v2,v3,v4,v609] .nil .nil) (.node [v0,v1,v2,v3,v4,v610] .nil .nil)) (.node [v0,v1,v2,v3,v4,v611] (.node [v0,v1,v2,v3,v4,v612] .nil .nil) (.node [v0,v1,v2,v3,v4,v48] .nil .nil)))) (.node [v0,v1,v2,v3,v613,v5] (.node [v0,v1,v2,v3,v614,v5] (.node [v0,v1,v2,v3,v615,v5] (.node [v0,v1,v2,v3,v4,v616] .nil .nil) (.node [v0,v1,v2,v3,v617,v5] .nil .nil)) (.node [v0,v1,v2,v3,v618,v5] (.node [v0,v1,v2,v3,v619,v5] .nil .nil) (.node [v0,v1,v2,v3,v620,v5] .nil .nil))) (.node [v0,v1,v2,v3,v621,v5] (.node [v0,v1,v2,v3,v409,v5] (.node [v0,v1,v2,v3,v407,v5] .nil .nil) (.node [v0,v1,v2,v3,v622,v5] .nil .nil)) (.node [v0,v1,v2,v3,v118,v5] (.node [v0,v1,v2,v3,v623,v5] .nil .nil) (.node [v0,v1,v2,v3,v624,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v69] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrl : BinaryTree (List W) := (.node [v0,v1,v625,v3,v4,v5] (.node [v0,v1,v2,v626,v4,v5] (.node [v0,v1,v2,v627,v4,v5] (.node [v0,v1,v2,v628,v4,v5] (.node [v0,v1,v2,v629,v4,v5] (.node [v0,v1,v2,v630,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v631,v4,v5] .nil .nil)) (.node [v0,v1,v2,v410,v4,v5] (.node [v0,v1,v2,v632,v4,v5] .nil .nil) (.node [v0,v1,v2,v408,v4,v5] .nil .nil))) (.node [v0,v1,v2,v633,v4,v5] (.node [v0,v1,v2,v634,v4,v5] (.node [v0,v1,v2,v635,v4,v5] .nil .nil) (.node [v0,v1,v2,v121,v4,v5] .nil .nil)) (.node [v0,v1,v636,v3,v4,v5] (.node [v0,v1,v637,v3,v4,v5] .nil .nil) (.node [v0,v1,v638,v3,v4,v5] .nil .nil)))) (.node [v0,v639,v2,v3,v4,v5] (.node [v0,v1,v3,v640,v4,v5] (.node [v0,v1,v641,v3,v4,v5] (.node [v0,v1,v642,v3,v4,v5] .nil .nil) (.node [v0,v1,v411,v3,v4,v5] .nil .nil)) (.node [v0,v643,v2,v3,v4,v5] (.node [v0,v644,v2,v3,v4,v5] .nil .nil) (.node [v0,v645,v2,v3,v4,v5] .nil .nil))) (.node [v0,v646,v2,v3,v4,v5] (.node [v0,v647,v2,v3,v4,v5] (.node [v0,v648,v2,v3,v4,v5] .nil .nil) (.node [v0,v649,v2,v3,v4,v5] .nil .nil)) (.node [v0,v650,v2,v3,v4,v5] (.node [v0,v651,v2,v3,v4,v5] .nil .nil) (.node [v0,v652,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := (.node [v15,v1,v2,v3,v5] (.node [v0,v2,v3,v653,v4,v5] (.node [v0,v654,v2,v3,v4,v5] (.node [v0,v655,v2,v3,v4,v5] (.node [v0,v656,v2,v3,v4,v5] .nil .nil) (.node [v0,v127,v2,v3,v4,v5] .nil .nil)) (.node [v0,v2,v657,v3,v4,v5] (.node [v0,v2,v28,v3,v4,v5] .nil .nil) (.node [v0,v2,v658,v3,v4,v5] .nil .nil))) (.node [v25,v1,v2,v4,v5] (.node [v25,v1,v2,v3,v4,v5] (.node [v165,v25,v1,v2,v4,v5] .nil .nil) (.node [v25,v1,v2,v178,v4,v5] .nil .nil)) (.node [v15,v1,v2,v3,v4,v5] (.node [v156,v15,v1,v2,v3,v5] .nil .nil) (.node [v15,v1,v2,v3,v177,v5] .nil .nil)))) (.node [v63,v2,v28,v3,v4,v5] (.node [v126,v1,v2,v3,v4,v347] (.node [v126,v1,v2,v3,v4] (.node [v145,v126,v1,v2,v3,v4] .nil .nil) (.node [v126,v1,v2,v3,v4,v5] .nil .nil)) (.node [v63,v12,v2,v3,v4,v283] (.node [v172,v1,v29,v3,v4,v5] .nil .nil) (.node [v63,v12,v2,v3,v4,v168] .nil .nil))) (.node [v1,v29,v3,v4,v5,v157] (.node [v1,v29,v2,v3,v4,v5] (.node [v659,v1,v2,v3,v4,v5] .nil .nil) (.node [v1,v29,v3,v4,v5] .nil .nil)) (.node [v2,v28,v3,v4,v5] (.node [v1,v2,v28,v3,v4,v5] .nil .nil) (.node [v2,v28,v3,v4,v5,v168] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v0,v660,v2,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v661,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v662] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v21,v3,v523,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v0,v15,v1,v2,v3,v5] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v663,v0,v1,v2,v3,v4,v5] (.node [v664,v0,v1,v2,v3,v4,v5] (.node [v136,v0,v1,v2,v3,v4,v5] (.node [v665,v0,v1,v2,v3,v4,v5] (.node [v665,v0,v12,v1,v2,v3,v4] (.node [v665,v14,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v137,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v666,v0,v1,v2,v3,v4,v5] (.node [v667,v0,v1,v2,v3,v4,v5] (.node [v135,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v668,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v669,v0,v1,v2,v3,v4,v5] (.node [v138,v0,v1,v2,v3,v4,v5] (.node [v138,v14,v0,v1,v2,v3,v4] (.node [v670,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v671,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v134,v14,v0,v1,v2,v3,v4] (.node [v672,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v134,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v673,v0,v1,v2,v3,v4,v5] (.node [v141,v14,v0,v1,v2,v3,v4] (.node [v139,v14,v0,v1,v2,v3,v4] (.node [v674,v0,v1,v2,v3,v4,v5] (.node [v675,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v139,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v676,v0,v1,v2,v3,v4,v5] (.node [v141,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v677,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v678,v0,v1,v2,v3,v4,v5] (.node [v143,v0,v1,v2,v3,v4,v5] (.node [v679,v0,v1,v2,v3,v4,v5] (.node [v133,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v142,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v680,v0,v1,v2,v3,v4,v5] (.node [v681,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v132,v14,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v146,v0,v1,v2,v3,v4,v5] (.node [v132,v145,v1,v2,v3,v4,v5] (.node [v132,v0,v1,v284,v2,v3,v4] (.node [v132,v0,v12,v1,v2,v3,v4] (.node [v132,v0,v145,v1,v2,v3,v4] (.node [v132,v344,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v132,v0,v124,v2,v3,v4,v5] .nil .nil)) (.node [v132,v0,v127,v2,v3,v4,v5] (.node [v132,v0,v1,v2,v3,v4,v347] (.node [v132,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v132,v145,v1,v2,v3,v4] .nil .nil))) (.node [v148,v0,v1,v2,v3,v4,v5] (.node [v682,v0,v1,v2,v3,v4,v5] (.node [v683,v0,v1,v2,v3,v4,v5] (.node [v684,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v148,v14,v0,v1,v2,v3,v4] .nil .nil)) (.node [v147,v0,v1,v2,v3,v4,v5] (.node [v147,v14,v0,v1,v2,v3,v4] .nil .nil) (.node [v146,v14,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v14,v160,v0,v1,v2,v3,v4] (.node [v14,v200,v0,v1,v2,v3,v4] (.node [v14,v14,v0,v1,v2,v3,v4] (.node [v151,v0,v1,v2,v3,v4,v5] (.node [v151,v14,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v14,v201,v0,v1,v2,v3,v4] .nil .nil)) (.node [v14,v155,v0,v1,v2,v3,v4] (.node [v14,v212,v0,v1,v2,v3,v4] .nil .nil) (.node [v14,v182,v0,v1,v2,v3,v4] .nil .nil))) (.node [v14,v166,v0,v1,v2,v3,v4] (.node [v14,v164,v0,v1,v2,v3,v4] (.node [v14,v215,v0,v1,v2,v3,v4] (.node [v14,v158,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v14,v162,v0,v1,v2,v3,v4] .nil .nil)) (.node [v14,v211,v0,v1,v2,v3,v4] (.node [v14,v159,v0,v1,v2,v3,v4] .nil .nil) (.node [v14,v169,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v132,v201,v0,v1,v2,v3,v4] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v14,v0,v156,v1,v2,v3,v4] (.node [v14,v173,v0,v2,v3,v4] (.node [v14,v170,v0,v1,v2,v3,v4] (.node [v14,v206,v0,v1,v2,v3,v4] (.node [v14,v161,v0,v1,v2,v3,v4] (.node [v14,v167,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v14,v171,v0,v1,v2,v3,v4] .nil .nil)) (.node [v14,v183,v0,v1,v2,v3,v4] (.node [v14,v163,v0,v1,v2,v3,v4] (.node [v14,v55,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v14,v173,v0,v1,v2,v3,v4] .nil .nil))) (.node [v14,v344,v0,v1,v2,v3,v4] (.node [v14,v77,v0,v1,v2,v3,v4] (.node [v14,v174,v0,v1,v2,v3,v4] (.node [v14,v173,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v14,v83,v0,v1,v2,v3,v4] .nil .nil)) (.node [v14,v0,v123,v1,v2,v3,v4] (.node [v14,v149,v0,v1,v2,v3,v4] .nil .nil) (.node [v14,v0,v165,v1,v2,v3,v4] .nil .nil)))) (.node [v14,v0,v12,v2,v3,v4,v5] (.node [v14,v0,v87,v1,v2,v3,v4] (.node [v14,v0,v63,v1,v2,v3,v4] (.node [v14,v0,v172,v1,v2,v3,v4] (.node [v14,v0,v145,v1,v2,v3,v4] .nil .nil) .nil) (.node [v14,v0,v81,v1,v2,v3,v4] .nil .nil)) (.node [v14,v0,v12,v1,v2,v3,v4] (.node [v14,v0,v85,v1,v2,v3,v4] .nil .nil) (.node [v14,v0,v12,v2,v3,v4] .nil .nil))) (.node [v14,v0,v1,v108,v2,v3,v4] (.node [v14,v0,v1,v21,v2,v3,v4] (.node [v14,v0,v1,v23,v2,v3,v4] (.node [v14,v0,v1,v1,v2,v3,v4] .nil .nil) .nil) (.node [v14,v0,v1,v284,v2,v3,v4] .nil .nil)) (.node [v14,v0,v1,v2,v179,v3,v4] (.node [v14,v0,v1,v2,v150,v3,v4] .nil .nil) (.node [v14,v0,v1,v2,v8,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v14,v0,v1,v2,v3,v4,v269] (.node [v14,v0,v1,v2,v3,v4,v152] (.node [v14,v0,v1,v2,v3,v187,v4] (.node [v14,v0,v1,v2,v3,v178,v4] (.node [v14,v0,v1,v2,v3,v153,v4] (.node [v14,v0,v1,v2,v131,v3,v4] .nil .nil) .nil) (.node [v14,v0,v1,v2,v3,v176,v4] .nil .nil)) (.node [v14,v0,v1,v2,v3,v112,v4] (.node [v14,v0,v1,v2,v3,v248,v4] .nil .nil) (.node [v14,v0,v1,v2,v3,v4] .nil .nil))) (.node [v14,v0,v1,v2,v3,v4,v5] (.node [v14,v0,v1,v2,v3,v4,v184] (.node [v14,v0,v1,v2,v3,v4,v180] (.node [v14,v0,v1,v2,v3,v4,v177] .nil .nil) .nil) (.node [v14,v0,v1,v2,v3,v4,v107] .nil .nil)) (.node [v14,v0,v1,v2,v3,v4,v334] (.node [v14,v0,v1,v2,v3,v4,v347] .nil .nil) (.node [v14,v0,v1,v2,v3,v4,v290] .nil .nil)))) (.node [v201,v344,v0,v1,v2,v3,v4] (.node [v685,v0,v1,v2,v3,v4,v5] (.node [v14,v0,v1,v2,v3,v4,v168] (.node [v14,v0,v1,v2,v3,v4,v157] (.node [v14,v0,v1,v2,v3,v4,v247] .nil .nil) .nil) (.node [v686,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v201,v206,v0,v1,v3,v4] (.node [v201,v206,v0,v1,v2,v3,v4] .nil .nil) (.node [v201,v206,v0,v1,v3,v4,v5] .nil .nil))) (.node [v27,v0,v1,v2,v179,v3,v4] (.node [v201,v0,v1,v2,v3,v4,v5] (.node [v201,v0,v1,v284,v3,v4,v5] (.node [v201,v0,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v201,v0,v1,v2,v3,v4,v290] .nil .nil)) (.node [v27,v0,v1,v2,v3,v4,v5] (.node [v27,v0,v1,v2,v3,v4] .nil .nil) (.node [v687,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v14,v0,v1,v2,v267,v3,v4] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v14,v51,v0,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v26,v0,v1,v2,v3,v4,v5] (.node [v212,v215,v0,v1,v2,v3] (.node [v200,v0,v1,v2,v3,v4,v5] (.node [v200,v0,v12,v1,v2,v3,v4] (.node [v200,v211,v0,v1,v2,v4,v5] (.node [v200,v211,v0,v1,v2,v4] .nil .nil) .nil) (.node [v200,v0,v1,v2,v267,v4,v5] .nil .nil)) (.node [v30,v0,v1,v2,v3,v4] (.node [v30,v0,v1,v2,v3,v176,v4] (.node [v200,v0,v1,v2,v3,v4,v269] .nil .nil) .nil) (.node [v30,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v212,v0,v1,v2,v3,v4,v5] (.node [v212,v0,v12,v1,v2,v3,v4] (.node [v212,v215,v0,v1,v2,v3,v5] (.node [v212,v215,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v212,v0,v1,v2,v3,v248,v5] .nil .nil)) (.node [v26,v0,v1,v2,v3,v4] (.node [v212,v0,v1,v2,v3,v4,v247] .nil .nil) (.node [v26,v0,v1,v2,v3,v4,v180] .nil .nil)))) (.node [v32,v0,v1,v2,v3,v4] (.node [v688,v0,v1,v2,v3,v4,v5] (.node [v689,v0,v1,v2,v3,v4,v5] (.node [v690,v0,v1,v2,v3,v4,v5] (.node [v691,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v692,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v33,v0,v1,v2,v3,v4,v5] (.node [v33,v0,v1,v2,v3,v4] .nil .nil) (.node [v33,v0,v1,v2,v3,v4,v157] .nil .nil))) (.node [v693,v0,v1,v2,v3,v4,v5] (.node [v220,v0,v1,v2,v3,v4,v5] (.node [v32,v0,v1,v2,v3,v4,v168] (.node [v32,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v694,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v695,v0,v1,v2,v3,v4,v5] (.node [v696,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v229,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v155,v0,v1,v2,v3,v177,v5] (.node [v697,v0,v1,v2,v3,v4,v5] (.node [v698,v0,v1,v2,v3,v4,v5] (.node [v699,v0,v1,v2,v3,v4,v5] (.node [v700,v0,v1,v2,v3,v4,v5] (.node [v701,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v702,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v703,v0,v1,v2,v3,v4,v5] (.node [v704,v0,v1,v2,v3,v4,v5] (.node [v705,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v706,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v155,v0,v85,v1,v2,v3,v5] (.node [v155,v83,v1,v2,v3,v4,v5] (.node [v155,v160,v0,v1,v2,v3,v5] (.node [v155,v182,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v155,v0,v156,v1,v2,v3,v5] .nil .nil)) (.node [v155,v0,v1,v21,v2,v3,v5] (.node [v155,v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v155,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v707,v0,v1,v2,v3,v4,v5] (.node [v708,v0,v1,v2,v3,v4,v5] (.node [v709,v0,v1,v2,v3,v4,v5] (.node [v155,v156,v1,v2,v3,v5] (.node [v155,v156,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v710,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v711,v0,v1,v2,v3,v4,v5] (.node [v712,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v713,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v182,v183,v0,v2,v3,v5] (.node [v182,v183,v0,v1,v2,v3,v5] (.node [v240,v0,v1,v2,v3,v4,v5] (.node [v240,v0,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v182,v183,v0,v2,v3,v4,v5] .nil .nil)) (.node [v182,v0,v85,v2,v3,v4,v5] (.node [v182,v83,v0,v1,v2,v3,v5] .nil .nil) (.node [v182,v0,v12,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v714,v0,v1,v2,v3,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v158,v159,v0,v1,v2,v5] (.node [v160,v0,v12,v1,v2,v3,v4] (.node [v160,v158,v0,v1,v2,v3,v5] (.node [v715,v0,v1,v2,v3,v4,v5] (.node [v231,v0,v1,v2,v3,v4,v5] (.node [v182,v0,v1,v2,v3,v180,v5] .nil .nil) .nil) (.node [v716,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v160,v161,v0,v1,v3,v5] (.node [v160,v161,v0,v1,v3,v4,v5] (.node [v160,v161,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v160,v83,v0,v1,v2,v3,v5] .nil .nil))) (.node [v717,v0,v1,v2,v3,v4,v5] (.node [v160,v0,v1,v2,v3,v4,v5] (.node [v160,v0,v1,v2,v8,v3,v5] (.node [v160,v0,v1,v21,v3,v4,v5] .nil .nil) .nil) (.node [v160,v0,v1,v2,v3,v184,v5] .nil .nil)) (.node [v158,v159,v0,v1,v2,v3,v5] (.node [v718,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v158,v159,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v31,v0,v1,v2,v3,v5] (.node [v158,v0,v1,v2,v3,v107,v5] (.node [v158,v0,v1,v2,v8,v4,v5] (.node [v158,v0,v1,v21,v2,v3,v5] (.node [v158,v0,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v158,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v31,v0,v1,v2,v3,v187,v5] (.node [v719,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v31,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v215,v0,v1,v2,v3,v4,v269] (.node [v215,v0,v1,v2,v3,v248,v4] (.node [v215,v0,v12,v1,v2,v3,v4] (.node [v215,v211,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v215,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v720,v0,v1,v2,v3,v4,v5] (.node [v215,v0,v1,v2,v3,v5,v247] .nil .nil) (.node [v721,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v722,v0,v1,v2,v3,v4,v5] (.node [v723,v0,v1,v2,v3,v4,v5] (.node [v34,v0,v1,v2,v3,v5,v157] (.node [v34,v0,v1,v2,v3,v4,v5] (.node [v724,v0,v1,v2,v3,v4,v5] (.node [v725,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v34,v0,v1,v2,v3,v5] .nil .nil)) (.node [v11,v0,v1,v2,v3,v5] (.node [v11,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v11,v0,v1,v2,v3,v5,v168] .nil .nil))) (.node [v726,v0,v1,v2,v3,v4,v5] (.node [v727,v0,v1,v2,v3,v4,v5] (.node [v249,v0,v1,v2,v3,v4,v5] (.node [v728,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v729,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v730,v0,v1,v2,v3,v4,v5] (.node [v731,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v732,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v164,v0,v87,v1,v2,v4,v5] (.node [v164,v162,v0,v1,v2,v4,v5] (.node [v733,v0,v1,v2,v3,v4,v5] (.node [v734,v0,v1,v2,v3,v4,v5] (.node [v735,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v736,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v164,v77,v1,v2,v3,v4,v5] (.node [v164,v166,v0,v1,v2,v4,v5] .nil .nil) (.node [v164,v0,v165,v1,v2,v4,v5] .nil .nil))) (.node [v164,v165,v1,v2,v3,v4,v5] (.node [v164,v0,v1,v2,v3,v4,v5] (.node [v164,v0,v1,v23,v2,v4,v5] (.node [v164,v0,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v164,v0,v1,v2,v178,v4,v5] .nil .nil)) (.node [v737,v0,v1,v2,v3,v4,v5] (.node [v164,v165,v1,v2,v4,v5] .nil .nil) (.node [v738,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v739,v0,v1,v2,v3,v4,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v182,v0,v1,v2,v3,v4,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v200,v211,v0,v1,v2,v3,v4] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v740,v0,v1,v2,v3,v4,v5] (.node [v162,v163,v0,v2,v4,v5] (.node [v741,v0,v1,v2,v3,v4,v5] (.node [v742,v0,v1,v2,v3,v4,v5] (.node [v743,v0,v1,v2,v3,v4,v5] (.node [v744,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v745,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v162,v163,v0,v1,v2,v4,v5] (.node [v251,v0,v1,v2,v3,v4,v5] (.node [v251,v0,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v162,v163,v0,v2,v3,v4,v5] .nil .nil))) (.node [v162,v0,v1,v2,v176,v4,v5] (.node [v162,v0,v12,v1,v2,v3,v4] (.node [v162,v0,v87,v2,v3,v4,v5] (.node [v162,v77,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v162,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v746,v0,v1,v2,v3,v4,v5] (.node [v254,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v747,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v166,v0,v1,v2,v3,v4,v5] (.node [v166,v77,v0,v1,v2,v4,v5] (.node [v166,v167,v0,v1,v3,v4,v5] (.node [v166,v167,v0,v1,v2,v4,v5] (.node [v166,v159,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v166,v167,v0,v1,v4,v5] .nil .nil)) (.node [v166,v0,v1,v23,v3,v4,v5] (.node [v166,v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v166,v0,v1,v2,v8,v4,v5] .nil .nil))) (.node [v159,v0,v12,v1,v2,v3,v4] (.node [v748,v0,v1,v2,v3,v4,v5] (.node [v749,v0,v1,v2,v3,v4,v5] (.node [v166,v0,v1,v2,v187,v4,v5] .nil .nil) .nil) (.node [v750,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v159,v0,v1,v2,v8,v3,v5] (.node [v159,v0,v1,v23,v2,v4,v5] .nil .nil) (.node [v159,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v35,v0,v1,v2,v4,v5,v168] (.node [v751,v0,v1,v2,v3,v4,v5] (.node [v211,v0,v12,v1,v2,v3,v4] (.node [v41,v0,v1,v2,v4,v184,v5] (.node [v41,v0,v1,v2,v3,v4,v5] (.node [v752,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v41,v0,v1,v2,v4,v5] .nil .nil)) (.node [v211,v0,v1,v2,v3,v4,v247] (.node [v211,v0,v1,v2,v3,v4,v5] (.node [v211,v0,v1,v2,v267,v3,v4] .nil .nil) .nil) (.node [v211,v0,v1,v2,v4,v5,v269] .nil .nil))) (.node [v40,v0,v1,v2,v4,v5] (.node [v753,v0,v1,v2,v3,v4,v5] (.node [v754,v0,v1,v2,v3,v4,v5] (.node [v755,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v40,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v35,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v4,v5,v157] .nil .nil) (.node [v35,v0,v1,v2,v4,v5] .nil .nil)))) (.node [v756,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v3,v4] (.node [v757,v0,v1,v2,v3,v4,v5] (.node [v758,v0,v1,v2,v3,v4,v5] (.node [v759,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v47,v0,v1,v2,v8,v3,v4] .nil .nil)) (.node [v760,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v761,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v762,v0,v1,v2,v3,v4,v5] (.node [v763,v0,v1,v2,v3,v4,v5] (.node [v764,v0,v1,v2,v3,v4,v5] (.node [v273,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v765,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v271,v0,v1,v2,v3,v4,v5] (.node [v271,v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v766,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v159,v0,v1,v2,v4,v107,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v51,v1,v2,v3,v4,v5,v168] (.node [v282,v0,v12,v1,v2,v3,v4] (.node [v169,v0,v81,v2,v3,v4,v5] (.node [v169,v170,v0,v3,v4,v5] (.node [v169,v170,v0,v2,v3,v4,v5] (.node [v169,v170,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v169,v55,v0,v1,v3,v4,v5] .nil .nil)) (.node [v169,v0,v1,v179,v3,v4,v5] (.node [v169,v0,v1,v2,v3,v4,v5] (.node [v169,v0,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v275,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v51,v0,v81,v2,v3,v4,v5] (.node [v51,v174,v1,v2,v3,v4,v5] (.node [v51,v170,v0,v2,v3,v4,v5] (.node [v282,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v51,v0,v63,v2,v3,v4,v5] .nil .nil)) (.node [v51,v0,v1,v2,v3,v4,v5] (.node [v51,v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v51,v0,v2,v3,v4,v5,v168] .nil .nil)))) (.node [v767,v0,v1,v2,v3,v4,v5] (.node [v768,v0,v1,v2,v3,v4,v5] (.node [v276,v0,v1,v2,v3,v4,v5] (.node [v769,v0,v1,v2,v3,v4,v5] (.node [v51,v2,v3,v4,v5,v168] .nil .nil) .nil) (.node [v277,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v770,v0,v1,v2,v3,v4,v5] (.node [v771,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v772,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v167,v161,v0,v1,v3,v4,v5] (.node [v773,v0,v1,v2,v3,v4,v5] (.node [v774,v0,v1,v2,v3,v4,v5] (.node [v775,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v776,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v167,v0,v1,v23,v2,v4,v5] (.node [v167,v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v167,v0,v1,v21,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v206,v0,v1,v2,v3,v4,v5] (.node [v161,v0,v1,v2,v3,v4,v5] (.node [v777,v0,v1,v2,v3,v4,v5] (.node [v778,v0,v1,v2,v3,v4,v5] (.node [v779,v0,v1,v2,v3,v4,v5] (.node [v167,v0,v1,v3,v187,v4,v5] .nil .nil) .nil) (.node [v780,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v161,v0,v1,v23,v3,v4,v5] (.node [v161,v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v161,v0,v1,v21,v2,v3,v5] .nil .nil))) (.node [v43,v0,v1,v3,v4,v5] (.node [v43,v0,v1,v2,v3,v4,v5] (.node [v781,v0,v1,v2,v3,v4,v5] (.node [v161,v0,v1,v3,v4,v184,v5] .nil .nil) .nil) (.node [v43,v0,v1,v3,v4,v107,v5] .nil .nil)) (.node [v206,v0,v12,v1,v2,v3,v4] (.node [v782,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v206,v0,v1,v284,v2,v3,v4] .nil .nil)))) (.node [v171,v172,v1,v2,v3,v4,v5] (.node [v171,v0,v81,v1,v3,v4,v5] (.node [v171,v55,v1,v2,v3,v4,v5] (.node [v783,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v1,v3,v4,v5,v290] .nil .nil) .nil) (.node [v171,v0,v172,v1,v3,v4,v5] .nil .nil)) (.node [v171,v0,v1,v2,v3,v4,v5] (.node [v171,v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v171,v0,v1,v3,v4,v5,v157] .nil .nil))) (.node [v50,v0,v1,v3,v4,v5] (.node [v784,v0,v1,v2,v3,v4,v5] (.node [v785,v0,v1,v2,v3,v4,v5] (.node [v171,v172,v1,v3,v4,v5] .nil .nil) .nil) (.node [v50,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v786,v0,v1,v2,v3,v4,v5] (.node [v50,v0,v1,v3,v4,v5,v168] .nil .nil) (.node [v787,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v167,v0,v1,v2,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v169,v171,v0,v1,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v170,v0,v12,v1,v2,v3,v4] (.node [v294,v0,v1,v2,v3,v4,v5] (.node [v788,v0,v1,v2,v3,v4,v5] (.node [v789,v0,v1,v2,v3,v4,v5] (.node [v790,v0,v1,v2,v3,v4,v5] (.node [v791,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v792,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v793,v0,v1,v2,v3,v4,v5] (.node [v794,v0,v1,v2,v3,v4,v5] (.node [v795,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v796,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v797,v0,v1,v2,v3,v4,v5] (.node [v798,v0,v1,v2,v3,v4,v5] (.node [v293,v0,v1,v2,v3,v4,v5] (.node [v799,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v800,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v170,v174,v0,v2,v3,v4,v5] (.node [v170,v173,v0,v2,v3,v4,v5] .nil .nil) (.node [v170,v0,v81,v1,v3,v4,v5] .nil .nil)))) (.node [v801,v0,v1,v2,v3,v4,v5] (.node [v170,v0,v1,v2,v3,v4,v80] (.node [v170,v0,v1,v72,v2,v3,v4] (.node [v170,v0,v12,v2,v3,v4,v5] (.node [v170,v0,v12,v2,v3,v4] .nil .nil) .nil) (.node [v170,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v272,v0,v12,v1,v2,v3,v4] (.node [v170,v0,v2,v179,v3,v4,v5] .nil .nil) (.node [v272,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v55,v0,v1,v3,v4,v5,v157] (.node [v55,v0,v12,v1,v2,v3,v4] (.node [v55,v0,v81,v1,v3,v4,v5] (.node [v55,v0,v172,v1,v3,v4,v5] .nil .nil) .nil) (.node [v55,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v55,v1,v3,v4,v5,v157] (.node [v55,v1,v2,v3,v4,v5,v157] .nil .nil) (.node [v299,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v163,v0,v1,v2,v3,v4,v69] (.node [v802,v0,v1,v2,v3,v4,v5] (.node [v803,v0,v1,v2,v3,v4,v5] (.node [v295,v0,v1,v2,v3,v4,v5] (.node [v804,v0,v1,v2,v3,v4,v5] (.node [v805,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v806,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v807,v0,v1,v2,v3,v4,v5] (.node [v302,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v301,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v163,v0,v12,v2,v3,v4] (.node [v163,v0,v87,v1,v2,v4,v5] (.node [v163,v173,v0,v2,v3,v4,v5] (.node [v808,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v163,v0,v12,v1,v2,v3,v4] .nil .nil)) (.node [v163,v0,v1,v71,v2,v3,v4] (.node [v163,v0,v12,v2,v3,v4,v5] .nil .nil) (.node [v163,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v183,v0,v12,v1,v2,v3,v4] (.node [v809,v0,v1,v2,v3,v4,v5] (.node [v252,v0,v1,v2,v3,v4,v5] (.node [v252,v0,v12,v1,v2,v3,v4] (.node [v163,v0,v2,v3,v176,v4,v5] .nil .nil) .nil) (.node [v305,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v183,v173,v0,v2,v3,v4,v5] (.node [v810,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v183,v0,v85,v1,v2,v3,v5] .nil .nil))) (.node [v183,v0,v1,v2,v3,v4,v68] (.node [v183,v0,v1,v67,v2,v3,v4] (.node [v183,v0,v12,v2,v3,v4,v5] (.node [v183,v0,v12,v2,v3,v4] .nil .nil) .nil) (.node [v183,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v237,v0,v12,v1,v2,v3,v4] (.node [v183,v0,v2,v3,v4,v180,v5] .nil .nil) (.node [v237,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v811,v0,v1,v2,v3,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v174,v0,v81,v2,v3,v4,v5] (.node [v54,v0,v2,v3,v4,v5] (.node [v173,v0,v12,v1,v2,v3,v4] (.node [v173,v0,v87,v2,v3,v4,v5] (.node [v173,v0,v81,v2,v3,v4,v5] (.node [v173,v0,v63,v2,v3,v4,v5] .nil .nil) .nil) (.node [v173,v0,v85,v2,v3,v4,v5] .nil .nil)) (.node [v173,v0,v2,v3,v4,v5,v168] (.node [v173,v0,v2,v3,v4,v5,v334] (.node [v173,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v54,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v37,v0,v1,v2,v3,v4,v5] (.node [v46,v0,v2,v3,v4,v5] (.node [v46,v0,v1,v2,v3,v4,v5] (.node [v54,v0,v2,v3,v4,v5,v290] .nil .nil) .nil) (.node [v46,v0,v2,v3,v4,v5,v269] .nil .nil)) (.node [v37,v0,v2,v3,v4,v5,v247] (.node [v37,v0,v2,v3,v4,v5] .nil .nil) (.node [v174,v0,v63,v2,v3,v4,v5] .nil .nil)))) (.node [v318,v0,v1,v2,v3,v4,v5] (.node [v174,v0,v2,v3,v4,v5,v168] (.node [v174,v0,v1,v2,v3,v4,v5] (.node [v174,v0,v105,v1,v2,v3,v4] (.node [v174,v0,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v174,v0,v1,v2,v3,v4,v130] .nil .nil)) (.node [v174,v63,v2,v3,v4,v5] (.node [v174,v63,v1,v2,v3,v4,v5] .nil .nil) (.node [v317,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v315,v0,v1,v2,v3,v4,v5] (.node [v49,v0,v2,v3,v4,v5,v157] (.node [v49,v0,v2,v3,v4,v5] (.node [v49,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v321,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v175,v0,v1,v2,v3,v4,v5] (.node [v325,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v330,v0,v12,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v77,v1,v2,v178,v4,v5] (.node [v812,v0,v1,v2,v3,v4,v5] (.node [v335,v0,v1,v2,v3,v4,v5] (.node [v813,v0,v1,v2,v3,v4,v5] (.node [v814,v0,v1,v2,v3,v4,v5] (.node [v815,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v816,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v336,v0,v1,v2,v3,v4,v5] (.node [v817,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v818,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v77,v0,v1,v23,v2,v4,v5] (.node [v77,v0,v87,v1,v2,v4,v5] (.node [v77,v0,v165,v1,v2,v4,v5] (.node [v338,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v77,v0,v12,v1,v2,v3,v4] .nil .nil)) (.node [v77,v0,v1,v2,v178,v4,v5] (.node [v77,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v77,v1,v2,v3,v178,v4,v5] .nil .nil)))) (.node [v819,v0,v1,v2,v3,v4,v5] (.node [v820,v0,v1,v2,v3,v4,v5] (.node [v821,v0,v1,v2,v3,v4,v5] (.node [v822,v0,v1,v2,v3,v4,v5] (.node [v361,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v823,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v824,v0,v1,v2,v3,v4,v5] (.node [v825,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v826,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v83,v0,v85,v1,v2,v3,v5] (.node [v341,v0,v1,v2,v3,v4,v5] (.node [v827,v0,v1,v2,v3,v4,v5] (.node [v828,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v83,v0,v156,v1,v2,v3,v5] .nil .nil)) (.node [v83,v0,v1,v21,v2,v3,v5] (.node [v83,v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v83,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v330,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v829,v0,v1,v2,v3,v4,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v830,v0,v1,v2,v3,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v831,v0,v1,v2,v3,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v344,v0,v1,v2,v3,v4,v347] (.node [v832,v0,v1,v2,v3,v4,v5] (.node [v833,v0,v1,v2,v3,v4,v5] (.node [v345,v0,v1,v2,v3,v4,v5] (.node [v83,v1,v2,v3,v177,v5] (.node [v83,v1,v2,v3,v4,v177,v5] .nil .nil) .nil) (.node [v834,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v835,v0,v1,v2,v3,v4,v5] (.node [v836,v0,v1,v2,v3,v4,v5] (.node [v837,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v838,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v344,v0,v145,v1,v2,v3,v4] (.node [v839,v0,v1,v2,v3,v4,v5] (.node [v840,v0,v1,v2,v3,v4,v5] (.node [v841,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v842,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v344,v0,v1,v284,v2,v3,v4] (.node [v344,v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v344,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v843,v0,v1,v2,v3,v4,v5] (.node [v844,v0,v1,v2,v3,v4,v5] (.node [v845,v0,v1,v2,v3,v4,v5] (.node [v344,v1,v2,v3,v4,v347] (.node [v344,v1,v2,v3,v4,v5,v347] .nil .nil) .nil) (.node [v846,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v847,v0,v1,v2,v3,v4,v5] (.node [v848,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v849,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v316,v1,v2,v3,v4,v5] (.node [v850,v0,v1,v2,v3,v4,v5] (.node [v851,v0,v1,v2,v3,v4,v5] (.node [v149,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v354,v1,v2,v3,v4,v5] (.node [v0,v353,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v852,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v0,v853,v1,v2,v3,v4,v5] (.node [v0,v854,v1,v2,v3,v4,v5] (.node [v0,v855,v1,v2,v3,v4,v5] (.node [v0,v856,v1,v2,v3,v4,v5] (.node [v0,v857,v1,v2,v3,v4,v5] (.node [v0,v858,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v859,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v860,v1,v2,v3,v4,v5] (.node [v0,v123,v1,v2,v3,v4,v5] (.node [v0,v144,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v861,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v862,v1,v2,v3,v4,v5] (.node [v0,v863,v1,v2,v3,v4,v5] (.node [v0,v228,v1,v2,v3,v4,v5] (.node [v0,v230,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v864,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v250,v1,v2,v3,v4,v5] (.node [v0,v865,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v246,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v866,v1,v2,v3,v4,v5] (.node [v0,v165,v1,v2,v3,v4,v5] (.node [v0,v358,v1,v2,v3,v4,v5] (.node [v0,v867,v1,v2,v3,v4,v5] (.node [v0,v868,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v165,v12,v1,v2,v3,v4] .nil .nil)) (.node [v0,v869,v1,v2,v3,v4,v5] (.node [v0,v355,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v870,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v360,v1,v2,v3,v4,v5] (.node [v0,v156,v12,v1,v2,v3,v4] (.node [v0,v359,v1,v2,v3,v4,v5] (.node [v0,v871,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v156,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v872,v1,v2,v3,v4,v5] (.node [v0,v873,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v331,v12,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v0,v281,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v365,v1,v2,v3,v4,v5] (.node [v0,v874,v1,v2,v3,v4,v5] (.node [v0,v172,v1,v2,v3,v4,v5] (.node [v0,v363,v1,v2,v3,v4,v5] (.node [v0,v145,v1,v2,v3,v4,v5] (.node [v0,v145,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v172,v12,v1,v2,v3,v4] .nil .nil)) (.node [v0,v63,v12,v2,v3,v4,v5] (.node [v0,v63,v12,v2,v3,v4] (.node [v0,v63,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v63,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v875,v1,v2,v3,v4,v5] (.node [v0,v876,v1,v2,v3,v4,v5] (.node [v0,v877,v1,v2,v3,v4,v5] (.node [v0,v878,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v879,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v880,v1,v2,v3,v4,v5] (.node [v0,v881,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v882,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v81,v1,v179,v3,v4,v5] (.node [v0,v81,v12,v1,v2,v3,v4] (.node [v0,v366,v12,v1,v2,v3,v4] (.node [v0,v883,v1,v2,v3,v4,v5] (.node [v0,v364,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v366,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v81,v12,v2,v3,v4,v5] (.node [v0,v81,v12,v2,v3,v4] .nil .nil) (.node [v0,v81,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v372,v1,v2,v3,v4,v5] (.node [v0,v884,v1,v2,v3,v4,v5] (.node [v0,v81,v179,v3,v4,v5] (.node [v0,v81,v2,v179,v3,v4,v5] .nil .nil) .nil) (.node [v0,v371,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v370,v1,v2,v3,v4,v5] (.node [v0,v885,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v374,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v87,v2,v176,v4,v5] (.node [v0,v381,v1,v2,v3,v4,v5] (.node [v0,v886,v1,v2,v3,v4,v5] (.node [v0,v375,v1,v2,v3,v4,v5] (.node [v0,v887,v1,v2,v3,v4,v5] (.node [v0,v373,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v369,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v888,v1,v2,v3,v4,v5] (.node [v0,v378,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v889,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v87,v12,v2,v3,v4,v5] (.node [v0,v87,v12,v1,v2,v3,v4] (.node [v0,v383,v1,v2,v3,v4,v5] (.node [v0,v383,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v87,v12,v2,v3,v4] .nil .nil)) (.node [v0,v87,v1,v2,v176,v4,v5] (.node [v0,v87,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v87,v2,v3,v176,v4,v5] .nil .nil)))) (.node [v0,v391,v1,v2,v3,v4,v5] (.node [v0,v388,v1,v2,v3,v4,v5] (.node [v0,v890,v1,v2,v3,v4,v5] (.node [v0,v387,v1,v2,v3,v4,v5] (.node [v0,v891,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v386,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v390,v1,v2,v3,v4,v5] (.node [v0,v385,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v389,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v85,v12,v2,v3,v4,v5] (.node [v0,v85,v12,v1,v2,v3,v4] (.node [v0,v382,v1,v2,v3,v4,v5] (.node [v0,v382,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v85,v12,v2,v3,v4] .nil .nil)) (.node [v0,v85,v1,v2,v3,v180,v5] (.node [v0,v85,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v85,v2,v3,v4,v180,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v892,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v0,v331,v1,v2,v3,v4,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v12,v1,v2,v267,v3,v4] (.node [v0,v428,v1,v2,v3,v4,v5] (.node [v0,v396,v1,v2,v3,v4,v5] (.node [v0,v893,v1,v2,v3,v4,v5] (.node [v0,v395,v1,v2,v3,v4,v5] (.node [v0,v894,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v394,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v397,v1,v2,v3,v4,v5] (.node [v0,v398,v1,v2,v3,v4,v5] (.node [v0,v393,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v399,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v12,v1,v284,v2,v3,v4] (.node [v0,v12,v1,v23,v2,v3,v4] (.node [v0,v12,v1,v1,v2,v3,v4] (.node [v0,v12,v12,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v12,v1,v21,v2,v3,v4] .nil .nil)) (.node [v0,v12,v1,v2,v179,v3,v4] (.node [v0,v12,v1,v2,v367,v3,v4] .nil .nil) (.node [v0,v12,v1,v2,v8,v3,v4] .nil .nil)))) (.node [v0,v12,v1,v2,v3,v4,v180] (.node [v0,v12,v1,v2,v3,v248,v4] (.node [v0,v12,v1,v2,v3,v176,v4] (.node [v0,v12,v1,v2,v3,v117,v4] (.node [v0,v12,v1,v2,v3,v178,v4] .nil .nil) .nil) (.node [v0,v12,v1,v2,v3,v187,v4] .nil .nil)) (.node [v0,v12,v1,v2,v3,v4,v177] (.node [v0,v12,v1,v2,v3,v4] .nil .nil) (.node [v0,v12,v1,v2,v3,v4,v122] .nil .nil))) (.node [v0,v12,v1,v2,v3,v4,v347] (.node [v0,v12,v1,v2,v3,v4,v5] (.node [v0,v12,v1,v2,v3,v4,v107] (.node [v0,v12,v1,v2,v3,v4,v184] .nil .nil) .nil) (.node [v0,v12,v1,v2,v3,v4,v283] .nil .nil)) (.node [v0,v12,v1,v2,v3,v4,v290] (.node [v0,v12,v1,v2,v3,v4,v334] .nil .nil) (.node [v0,v12,v1,v2,v3,v4,v269] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v45,v1,v2,v3,v4,v5] (.node [v0,v181,v1,v2,v3,v4,v5] (.node [v0,v12,v2,v3,v4,v334] (.node [v0,v12,v2,v3,v4,v5,v334] (.node [v0,v12,v1,v2,v3,v4,v168] (.node [v0,v12,v1,v2,v3,v4,v157] .nil .nil) .nil) (.node [v0,v12,v2,v3,v4,v5,v168] .nil .nil)) (.node [v0,v105,v1,v2,v3,v4] (.node [v0,v12,v2,v3,v4,v168] .nil .nil) (.node [v0,v105,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v124,v2,v3,v4,v5] (.node [v0,v185,v1,v2,v3,v4,v5] (.node [v0,v186,v1,v2,v3,v4,v5] (.node [v0,v219,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v124,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v53,v2,v3,v4,v5] (.node [v0,v53,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v53,v2,v3,v4,v5,v290] .nil .nil)))) (.node [v0,v1,v1,v2,v3,v4,v5] (.node [v0,v39,v2,v3,v4,v5,v247] (.node [v0,v39,v1,v2,v3,v4,v5] (.node [v0,v45,v2,v3,v4,v5,v269] (.node [v0,v45,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v39,v2,v3,v4,v5] .nil .nil)) (.node [v0,v59,v2,v3,v4,v5] (.node [v0,v59,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v59,v2,v3,v4,v5,v157] .nil .nil))) (.node [v0,v1,v190,v2,v3,v4,v5] (.node [v0,v1,v895,v2,v3,v4,v5] (.node [v0,v1,v896,v2,v3,v4,v5] (.node [v0,v1,v897,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v412,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v191,v2,v3,v4,v5] (.node [v0,v1,v189,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v127,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v12,v1,v2,v3,v4,v247] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v72,v2,v3,v4,v5] (.node [v0,v1,v419,v2,v3,v4,v5] (.node [v0,v1,v232,v2,v3,v4,v5] (.node [v0,v1,v417,v2,v3,v4,v5] (.node [v0,v1,v418,v2,v3,v4,v5] (.node [v0,v1,v67,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v416,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v71,v2,v3,v4,v5] (.node [v0,v1,v71,v2,v3,v4] (.node [v0,v1,v415,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v420,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v898,v2,v3,v4,v5] (.node [v0,v1,v899,v2,v3,v4,v5] (.node [v0,v1,v414,v2,v3,v4,v5] (.node [v0,v1,v255,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v423,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v900,v2,v3,v4,v5] (.node [v0,v1,v422,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v72,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v23,v2,v3,v4,v5] (.node [v0,v1,v901,v2,v3,v4,v5] (.node [v0,v1,v425,v2,v3,v4,v5] (.node [v0,v1,v421,v2,v3,v4,v5] (.node [v0,v1,v424,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v274,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v23,v21,v3,v4,v5] (.node [v0,v1,v902,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v23,v2,v8,v4,v5] .nil .nil))) (.node [v0,v1,v903,v2,v3,v4,v5] (.node [v0,v1,v23,v187,v4,v5] (.node [v0,v1,v23,v3,v187,v4,v5] (.node [v0,v1,v23,v2,v187,v4,v5] .nil .nil) .nil) (.node [v0,v1,v904,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v905,v2,v3,v4,v5] (.node [v0,v1,v906,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v907,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v908,v2,v3,v4,v5] (.node [v0,v1,v21,v3,v184,v5] (.node [v0,v1,v21,v2,v8,v3,v5] (.node [v0,v1,v909,v2,v3,v4,v5] (.node [v0,v1,v910,v2,v3,v4,v5] (.node [v0,v1,v911,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v912,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v21,v2,v3,v184,v5] (.node [v0,v1,v21,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v21,v3,v4,v184,v5] .nil .nil))) (.node [v0,v1,v913,v2,v3,v4,v5] (.node [v0,v1,v914,v2,v3,v4,v5] (.node [v0,v1,v915,v2,v3,v4,v5] (.node [v0,v1,v916,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v917,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v918,v2,v3,v4,v5] (.node [v0,v1,v919,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v920,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v921,v2,v3,v4,v5] (.node [v0,v1,v284,v2,v3,v4,v290] (.node [v0,v1,v7,v3,v4,v5] (.node [v0,v1,v7,v3,v4,v107,v5] (.node [v0,v1,v7,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v284,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v284,v3,v4,v290] (.node [v0,v1,v284,v3,v4,v5,v290] .nil .nil) (.node [v0,v1,v922,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v413,v2,v3,v4,v5] (.node [v0,v1,v923,v2,v3,v4,v5] (.node [v0,v1,v108,v2,v3,v4,v5] (.node [v0,v1,v924,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v925,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v926,v2,v3,v4,v5] (.node [v0,v1,v927,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v13,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v928,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v67,v2,v3,v4] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v85,v2,v3,v180,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v929,v3,v4,v5] (.node [v0,v1,v2,v202,v3,v4,v5] (.node [v0,v1,v2,v930,v3,v4,v5] (.node [v0,v1,v2,v931,v3,v4,v5] (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v13,v3,v4,v5,v168] .nil .nil) .nil) (.node [v0,v1,v2,v932,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v933,v3,v4,v5] (.node [v0,v1,v2,v150,v3,v4,v5] (.node [v0,v1,v2,v934,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v935,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v936,v3,v4,v5] (.node [v0,v1,v2,v937,v3,v4,v5] (.node [v0,v1,v2,v938,v3,v4,v5] (.node [v0,v1,v2,v234,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v233,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v258,v3,v4,v5] (.node [v0,v1,v2,v939,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v940,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v297,v3,v4,v5] (.node [v0,v1,v2,v941,v3,v4,v5] (.node [v0,v1,v2,v942,v3,v4,v5] (.node [v0,v1,v2,v943,v3,v4,v5] (.node [v0,v1,v2,v257,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v944,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v945,v3,v4,v5] (.node [v0,v1,v2,v946,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v947,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v948,v3,v4,v5] (.node [v0,v1,v2,v296,v3,v4,v5] (.node [v0,v1,v2,v949,v3,v4,v5] (.node [v0,v1,v2,v950,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v951,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v952,v3,v4,v5] (.node [v0,v1,v2,v953,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v954,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v955,v3,v4,v5] (.node [v0,v1,v2,v8,v3,v4,v5] (.node [v0,v1,v2,v367,v3,v4,v5] (.node [v0,v1,v2,v74,v3,v4,v5] (.node [v0,v1,v2,v74,v3,v4] (.node [v0,v1,v2,v74,v179,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v426,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v179,v3,v4,v5] (.node [v0,v1,v2,v362,v3,v4,v5] (.node [v0,v1,v2,v368,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v956,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v262,v3,v4,v5] (.node [v0,v1,v2,v8,v4,v107,v5] (.node [v0,v1,v2,v8,v3,v107,v5] (.node [v0,v1,v2,v8,v3,v4,v48] .nil .nil) .nil) (.node [v0,v1,v2,v8,v107,v5] .nil .nil)) (.node [v0,v1,v2,v957,v3,v4,v5] (.node [v0,v1,v2,v239,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v958,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v267,v4,v269] (.node [v0,v1,v2,v22,v4,v5] (.node [v0,v1,v2,v22,v3,v4,v5] (.node [v0,v1,v2,v959,v3,v4,v5] (.node [v0,v1,v2,v960,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v22,v4,v184,v5] .nil .nil)) (.node [v0,v1,v2,v267,v3,v4,v269] (.node [v0,v1,v2,v267,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v267,v4,v5,v269] .nil .nil))) (.node [v0,v1,v2,v961,v3,v4,v5] (.node [v0,v1,v2,v131,v3,v4,v5] (.node [v0,v1,v2,v962,v3,v4,v5] (.node [v0,v1,v2,v963,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v964,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v965,v3,v4,v5] (.node [v0,v1,v2,v427,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v527,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v966,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v967,v4,v5] (.node [v0,v1,v2,v3,v968,v4,v5] (.node [v0,v1,v2,v38,v4,v5,v168] (.node [v0,v1,v2,v38,v3,v4,v5] (.node [v0,v1,v2,v57,v4,v5,v157] (.node [v0,v1,v2,v57,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v38,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v969,v4,v5] (.node [v0,v1,v2,v3,v153,v4,v5] (.node [v0,v1,v2,v3,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v970,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v971,v4,v5] (.node [v0,v1,v2,v3,v972,v4,v5] (.node [v0,v1,v2,v3,v973,v4,v5] (.node [v0,v1,v2,v3,v236,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v974,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v278,v4,v5] (.node [v0,v1,v2,v3,v975,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v976,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v977,v4,v5] (.node [v0,v1,v2,v3,v978,v4,v5] (.node [v0,v1,v2,v3,v979,v4,v5] (.node [v0,v1,v2,v3,v980,v4,v5] (.node [v0,v1,v2,v3,v981,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v982,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v983,v4,v5] (.node [v0,v1,v2,v3,v300,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v984,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v985,v4,v5] (.node [v0,v1,v2,v3,v986,v4,v5] (.node [v0,v1,v2,v3,v987,v4,v5] (.node [v0,v1,v2,v3,v988,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v989,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v990,v4,v5] (.node [v0,v1,v2,v3,v991,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v339,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v176,v4,v5] (.node [v0,v1,v2,v3,v992,v4,v5] (.node [v0,v1,v2,v3,v993,v4,v5] (.node [v0,v1,v2,v3,v994,v4,v5] (.node [v0,v1,v2,v3,v995,v4,v5] (.node [v0,v1,v2,v3,v178,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v996,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v997,v4,v5] (.node [v0,v1,v2,v3,v998,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v999,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v70,v4,v5] (.node [v0,v1,v2,v3,v70,v176,v4] (.node [v0,v1,v2,v3,v1000,v4,v5] (.node [v0,v1,v2,v3,v1001,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v70,v4] .nil .nil)) (.node [v0,v1,v2,v3,v117,v4,v5] (.node [v0,v1,v2,v3,v500,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v384,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v496,v4,v5] (.node [v0,v1,v2,v3,v498,v4,v5] (.node [v0,v1,v2,v3,v24,v5] (.node [v0,v1,v2,v3,v24,v4,v5] (.node [v0,v1,v2,v3,v24,v187,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v497,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1002,v4,v5] (.node [v0,v1,v2,v3,v1003,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1004,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v248,v247] (.node [v0,v1,v2,v3,v248,v4,v247] (.node [v0,v1,v2,v3,v248,v4,v5] (.node [v0,v1,v2,v3,v187,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v248,v5,v247] .nil .nil)) (.node [v0,v1,v2,v3,v1005,v4,v5] (.node [v0,v1,v2,v3,v1006,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v112,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v78,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v57,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1007,v5] (.node [v0,v1,v2,v3,v42,v5,v168] (.node [v0,v1,v2,v3,v60,v4,v5] (.node [v0,v1,v2,v3,v1008,v4,v5] (.node [v0,v1,v2,v3,v430,v4,v5] (.node [v0,v1,v2,v3,v1009,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v546,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v42,v4,v5] (.node [v0,v1,v2,v3,v60,v5,v157] (.node [v0,v1,v2,v3,v60,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v42,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1010,v5] (.node [v0,v1,v2,v3,v4,v1011,v5] (.node [v0,v1,v2,v3,v4,v152,v5] (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1012,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1013,v5] (.node [v0,v1,v2,v3,v4,v260,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1014,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v308,v5] (.node [v0,v1,v2,v3,v4,v1015,v5] (.node [v0,v1,v2,v3,v4,v1016,v5] (.node [v0,v1,v2,v3,v4,v280,v5] (.node [v0,v1,v2,v3,v4,v1017,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1018,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1019,v5] (.node [v0,v1,v2,v3,v4,v1020,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1021,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1022,v5] (.node [v0,v1,v2,v3,v4,v1023,v5] (.node [v0,v1,v2,v3,v4,v1024,v5] (.node [v0,v1,v2,v3,v4,v1025,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1026,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1027,v5] (.node [v0,v1,v2,v3,v4,v1028,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1029,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1030,v5] (.node [v0,v1,v2,v3,v4,v1031,v5] (.node [v0,v1,v2,v3,v4,v1032,v5] (.node [v0,v1,v2,v3,v4,v1033,v5] (.node [v0,v1,v2,v3,v4,v177,v5] (.node [v0,v1,v2,v3,v4,v84,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1034,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1035,v5] (.node [v0,v1,v2,v3,v4,v1036,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1037,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v122,v5] (.node [v0,v1,v2,v3,v4,v66,v5] (.node [v0,v1,v2,v3,v4,v66,v180] (.node [v0,v1,v2,v3,v4,v66] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v431,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v180,v5] (.node [v0,v1,v2,v3,v4,v392,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v523,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1038,v5] (.node [v0,v1,v2,v3,v4,v1039,v5] (.node [v0,v1,v2,v3,v4,v502,v5] (.node [v0,v1,v2,v3,v4,v1040,v5] (.node [v0,v1,v2,v3,v4,v1041,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v184,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1042,v5] (.node [v0,v1,v2,v3,v4,v1043,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v107,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v129,v5] (.node [v0,v1,v2,v3,v4,v58,v157] (.node [v0,v1,v2,v3,v4,v58,v5] (.node [v0,v1,v2,v3,v4,v58] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v129] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v129,v168] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v343,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1044] (.node [v0,v1,v2,v3,v4,v5,v1045] (.node [v0,v1,v2,v3,v4,v5,v1046] (.node [v0,v1,v2,v3,v4,v5,v1047] (.node [v0,v1,v2,v3,v4,v5,v1048] (.node [v0,v1,v2,v3,v4,v5,v1049] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1050] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1051] (.node [v0,v1,v2,v3,v4,v5,v1052] (.node [v0,v1,v2,v3,v4,v5,v1053] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1054] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v69] (.node [v0,v1,v2,v3,v4,v5,v80] (.node [v0,v1,v2,v3,v4,v5,v1055] (.node [v0,v1,v2,v3,v4,v5,v1056] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1057] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v130] (.node [v0,v1,v2,v3,v4,v5,v68] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1058] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v429] (.node [v0,v1,v2,v3,v4,v5,v1059] (.node [v0,v1,v2,v3,v4,v5,v347] (.node [v0,v1,v2,v3,v4,v5,v283] (.node [v0,v1,v2,v3,v4,v5,v346] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1060] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v432] (.node [v0,v1,v2,v3,v4,v5,v1061] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v433] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1062] (.node [v0,v1,v2,v3,v4,v5,v334] (.node [v0,v1,v2,v3,v4,v5,v435] (.node [v0,v1,v2,v3,v4,v5,v436] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1063] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v290] (.node [v0,v1,v2,v3,v4,v5,v505] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1064] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1065] (.node [v0,v1,v2,v3,v4,v5,v1066] (.node [v0,v1,v2,v3,v4,v5,v56] (.node [v0,v1,v2,v3,v4,v5,v247] (.node [v0,v1,v2,v3,v4,v5,v1067] (.node [v0,v1,v2,v3,v4,v5,v269] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1068] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v168] (.node [v0,v1,v2,v3,v4,v5,v157] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1069] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1070] (.node [v0,v1,v2,v3,v4,v5,v1071] (.node [v0,v1,v2,v3,v4,v5,v1072] (.node [v0,v1,v2,v3,v4,v5,v1073] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1074] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1075] (.node [v0,v1,v2,v3,v4,v5,v1076] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1077] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v130] (.node [v0,v1,v2,v3,v4,v5,v437] (.node [v0,v1,v2,v3,v4,v5,v1078] (.node [v0,v1,v2,v3,v4,v5,v1079] (.node [v0,v1,v2,v3,v4,v5,v1080] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1081] .nil .nil)) (.node [v0,v1,v2,v3,v4,v69] (.node [v0,v1,v2,v3,v4,v80] .nil .nil) (.node [v0,v1,v2,v3,v4,v68] .nil .nil))) (.node [v156,v1,v2,v3,v4,v177,v5] (.node [v0,v127,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v269,v247] (.node [v0,v1,v2,v3,v4,v48] .nil .nil) .nil) (.node [v165,v1,v2,v3,v178,v4,v5] .nil .nil)) (.node [v172,v1,v2,v3,v4,v5,v157] (.node [v145,v1,v2,v3,v4,v5,v347] .nil .nil) (.node [v63,v1,v2,v3,v4,v5,v168] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v48] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1082] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1083,v4,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v13,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v83,v0,v1,v2,v3,v177,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v211,v0,v1,v2,v3,v4,v5] (.node [v182,v0,v1,v2,v3,v4,v5] (.node [v201,v0,v1,v2,v3,v4,v5] (.node [v14,v0,v1,v2,v3,v4] (.node [v132,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v14,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v212,v0,v1,v2,v3,v4,v5] (.node [v200,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v155,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v164,v0,v1,v2,v3,v4,v5] (.node [v158,v0,v1,v2,v3,v4,v5] (.node [v160,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v215,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v166,v0,v1,v2,v3,v4,v5] (.node [v162,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v159,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v55,v0,v1,v2,v3,v4,v5] (.node [v161,v0,v1,v2,v3,v4,v5] (.node [v51,v0,v1,v2,v3,v4,v5] (.node [v169,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v167,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v171,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v170,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v174,v0,v1,v2,v3,v4,v5] (.node [v183,v0,v1,v2,v3,v4,v5] (.node [v163,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v173,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v83,v0,v1,v2,v3,v4,v5] (.node [v77,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v344,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v178,v4,v5] (.node [v0,v12,v1,v2,v3,v4] (.node [v0,v63,v1,v2,v3,v4,v5] (.node [v0,v145,v1,v2,v3,v4,v5] (.node [v0,v156,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v172,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v87,v1,v2,v3,v4,v5] (.node [v0,v81,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v85,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v284,v2,v3,v4,v5] (.node [v0,v1,v23,v2,v3,v4,v5] (.node [v0,v12,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v21,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v8,v3,v4,v5] (.node [v0,v1,v2,v179,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v267,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v347] (.node [v0,v1,v2,v3,v4,v177,v5] (.node [v0,v1,v2,v3,v187,v4,v5] (.node [v0,v1,v2,v3,v176,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v248,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v184,v5] (.node [v0,v1,v2,v3,v4,v180,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v107,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v247] (.node [v0,v1,v2,v3,v4,v5,v290] (.node [v0,v1,v2,v3,v4,v5,v334] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v269] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v168] (.node [v0,v1,v2,v3,v4,v5,v157] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v165,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [9, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3941132424 * 2 ^ 32 + 3936395264) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_89812

open PEqualNP.Outside.L_meta_89812 in
theorem PEqualNP.Outside.L_meta_89812 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132424 * 2 ^ 32 + 3936395264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132424 * 2 ^ 32 + 3936395264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3941132424 * 2 ^ 32 + 3936395264) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

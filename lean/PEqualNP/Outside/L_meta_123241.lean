import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123241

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

def v0 : W := 0x63c71ffef1f8c723461b6cd1b8c6
def v1 : W := 0xbc78e3f11e3fff3870c2f01c36b5
def v2 : W := 0xc07ffc7fe03ff8c02db45be02de8
def v3 : W := 0xff80ff81ffc0ffd6807d81ab405b
def v4 : W := 0xffff0001ffff00eddf000176db00
def v5 : W := 0xfffffffe000000fffbefb6000000
def v6 : W := 0xff80e381ffc0ffd48040812a4011
def v7 : W := 0xffff1fffffffc72b520b24141200
def v8 : W := 0xbc78e3811e3fff385040801c1211
def v9 : W := 0xfffffc7ffffff8c4a9a413224000
def v10 : W := 0xfffffc7ffffff8c4adb45be26de8
def v11 : W := 0xffffffffffc000fffbefb7224000
def v12 : W := 0xc07ffc7f003ff8c029a412000000
def v13 : W := 0xff800001ffc000c4800001224000
def v14 : W := 0x63c71ffef1c0c723420b24000000
def v15 : W := 0xbc7800011e3f0028500000141200
def v16 : W := 0xfffffc7fffc000c4a9a413224000
def v17 : W := 0xffff1fffffffc72b561b6cd5bac6
def v18 : W := 0xffffffff1e3f00fffbefb6141200
def v19 : W := 0xffff1fff1e3f002b520b24141200
def v20 : W := 0xf1f8c700041048d1b8c6
def v21 : W := 0xdfbffc0fefc7381b36d99ccd8e73
def v22 : W := 0x7c071f8efe0007f85d76abfc1b5d
def v23 : W := 0x3fff03fe1fff0716adc9da4b6db3
def v24 : W := 0x7fff80003fff3b5f7d80dd9b5b
def v25 : W := 0xe038c000041048c028c0
def v26 : W := 0xa3b8e38111c73fe36baf3731952e
def v27 : W := 0x3f80fc7e1fc0f82df2b45a96f6e8
def v28 : W := 0x43f81c70e1ff00eef0bf71b776ee
def v29 : W := 0x4387e3f0e1c0ffd5afc2f16aedb5
def v30 : W := 0x9c381fff0e07c7ce991b6da763c6
def v31 : W := 0xbc00e3811e00ff10004080080011
def v32 : W := 0xfff80001ffff00ecd00001365200
def v33 : W := 0x9c47e07f0e3838f5c666ed7af89d
def v34 : W := 0x1e03ff800041049e02de8
def v35 : W := 0x7f007fffc0ff297b9237ab405b
def v36 : W := 0x63c71ffef1c0c723421b24810042
def v37 : W := 0xfff00000ff1220fff08924ff
def v38 : W := 0x1fffff800041049f6ffe8
def v39 : W := 0x1fff8ff00041049fbf8df
def v40 : W := 0x1fe3fff00041049fc3ffd
def v41 : W := 0x1ffffc700041049f7fbc6
def v42 : W := 0x1ffffff00041049eb6dfb
def v43 : W := 0x1ffffff00041048ddbef7
def v44 : W := 0x7fffe000000132befb6000000
def v45 : W := 0xfffe0000ff1220fdda8924fb
def v46 : W := 0xfffe0000ff1220dbfc8924f7
def v47 : W := 0xffffffff001224efb776db00
def v48 : W := 0x7f007e003f002976827c54bea4
def v49 : W := 0x7f0070003f00297f827054bfa4
def v50 : W := 0x7ffffe0000003b7befb6000000
def v51 : W := 0x7ffc7e003ff8002db45ac02de8
def v52 : W := 0x9c38e0010e0038dcb9e4932a4019
def v53 : W := 0x7f1c7e0000002b7baf36000000
def v54 : W := 0x63c71ffef1c00723420b24119006
def v55 : W := 0xc07ffc7e000000c029a412000000
def v56 : W := 0x63c71ffe00000023420b24000000
def v57 : W := 0x43871c00e1c000c78f3d01e3c94a
def v58 : W := 0x1f1ffff00041049f1bdee
def v59 : W := 0x3f80fc7fffff002df6a41376db00
def v60 : W := 0x3f800381e03ff83fd65bede02de8
def v61 : W := 0x23800380f1f8c723461b6cd1b8c6
def v62 : W := 0x8038e001e03ff8c02db45be02de8
def v63 : W := 0x204003f01038c720400260103084
def v64 : W := 0xc07ffc7fe03ff800249058c02ce0
def v65 : W := 0xff80ff81ffc0ff12005980890053
def v66 : W := 0xffff0001ffff0029560000549a00
def v67 : W := 0x3f8003801fc0073b524ba41d9217
def v68 : W := 0x3f8003801e00073fd24ba41c1215
def v69 : W := 0x43871c0f1e3fffc78b2d461c36b5
def v70 : W := 0xfffffc7e000000edfba412000000
def v71 : W := 0xc07ffffe000000d229efb6000000
def v72 : W := 0xfffffffe1fc000fffbefb616d200
def v73 : W := 0xffff0001ffff00c48d0001624900
def v74 : W := 0xbc78e3f11e3fff1020c0d00824b1
def v75 : W := 0x43871c0ee1c000c68d3d0be3494a
def v76 : W := 0x63c71ffef1f8c702041948c128c2
def v77 : W := 0xc07ffc7e000000e97ba636000000
def v78 : W := 0x9c38e0010e0738d4a9e4932a4539
def v79 : W := 0xfffffffe000000d6a9ed92000000
def v80 : W := 0xfffffffe1fc007fffbefb60b4013
def v81 : W := 0x40471c7e00000000000000000000
def v82 : W := 0x3fff03ffffc0ff16a9d993ab405b
def v83 : W := 0x43871ffee1c0c703061b6cc1a8c6
def v84 : W := 0xc07ffc7f003f38c029a413200528
def v85 : W := 0x43871c7e000000c7abaf36000000
def v86 : W := 0xc07ffc7f003ff8c029a4520024a0
def v87 : W := 0x40471c7ee038c000041048c028c0
def v88 : W := 0xe3ffffff11c73fe36baf3731952e
def v89 : W := 0x4387fffe000000d7abefb6000000
def v90 : W := 0xffffffff1e00fffffbefb6080011
def v91 : W := 0x43ff1c7e000000effbaf36000000
def v92 : W := 0x63801f80f1c0c702001900810042
def v93 : W := 0xffc7ffff1e00ff33424ba4080011
def v94 : W := 0x5c471c7e0000001c904080000000
def v95 : W := 0xffc7ffff0e0038f7c26fa52a4019
def v96 : W := 0xa3b8e381f1ffffe36fbf7ff1bdee
def v97 : W := 0x63c71ffe11c00723420b24119006
def v98 : W := 0xc07ffc7f000738c029a413200528
def v99 : W := 0x63c71ffe000000e7cb2f26000000
def v100 : W := 0x63c71ffef1c00723420b24010002
def v101 : W := 0x63c71ffef1c00723461b2cd19846
def v102 : W := 0xc000fc01e000f8c0003401a00048
def v103 : W := 0xff80ff810e0038d6806d812a4019
def v104 : W := 0xc07ffc7f003f38c02da45b602da8
def v105 : W := 0xff80ff811e00ffd6806d80080011
def v106 : W := 0xfc7ffffe000000f879e6b2000000
def v107 : W := 0xc3fffc7e000000c7abad16000000
def v108 : W := 0xfffffffe1e0007fffbefb61c1215
def v109 : W := 0xff80e381ffc0ff10004080080011
def v110 : W := 0xfff80001ffff0028500000141200
def v111 : W := 0x9c47e07fffc0fff5c276a5ab405b
def v112 : W := 0x8078e071003ff8002080500024a0
def v113 : W := 0xfc7fffff1e00ffd029e492080011
def v114 : W := 0xfc7ffffe1e0007f879e6b21c1215
def v115 : W := 0x9c381fffffff00ce9d0b2576db00
def v116 : W := 0xa3b8e381e03ff8e36fbf7fe02de8
def v117 : W := 0xffffffffffff00fffbefb7365200
def v118 : W := 0xfff80001ffff00c4800001224000
def v119 : W := 0xbc07e3811e00ff110f4080488911
def v120 : W := 0xbc781c011e3f002a503d0095124a
def v121 : W := 0xffffffffffc0fffffbefb72a4011
def v122 : W := 0xbc78e3811e3fff10004080080011
def v123 : W := 0xffffffff1e3ffffffbefb61c1211
def v124 : W := 0xbc78e3f0fe00073874d2b9fc1b5d
def v125 : W := 0xbc78e3f01e00073870c2b01c1215
def v126 : W := 0x7c071f8f1e3ffff85966e21c36b5
def v127 : W := 0xfffffc01ffff00eddf240176db00
def v128 : W := 0xffffffffffc0ffd6a9fd93ab405b
def v129 : W := 0xc07ffc7f11c73fc029a41331952e
def v130 : W := 0xc07ffc7f003f38c029a412000420
def v131 : W := 0xc07ffc7e1e0007c029a4121c1215
def v132 : W := 0xffff00001fc0f8eddb104896f6e8
def v133 : W := 0xff80ff801fff07d6846dc84b6db3
def v134 : W := 0xff800071ffc000c4a082712264a4
def v135 : W := 0xff80ff810e3838d6846dc97af89d
def v136 : W := 0xffc7ffffffc0ffd6807d81ab405b
def v137 : W := 0xffff1c7fffff00eddf000176db00
def v138 : W := 0xffff00010e07c7eddb1049a763c6
def v139 : W := 0xfc7fffff1e3fff3870c2f01c36b5
def v140 : W := 0xbc78e3f1efc7383874d2b8cd8e73
def v141 : W := 0xfffffc7fffff00edffa41376db00
def v142 : W := 0xffffff81ffc0ffd6897d81ab405b
def v143 : W := 0xffffff81ffffffffdf7d81ffdb5b
def v144 : W := 0xdfbffc0f1e3fff1b32c9d41c36b5
def v145 : W := 0x63c71fff0e003823420b252a4019
def v146 : W := 0xffffe3f1fffffffdffc2f17effb5
def v147 : W := 0xffff03f1ffff00eddf022176db00
def v148 : W := 0xffffffff1e3fff3b72cbf41c36b5
def v149 : W := 0xffff1fffffff00efdf0b2576db00
def v150 : W := 0xffffe3f11e3fff3972c2f01c36b5
def v151 : W := 0x63c7fffe0000003362efb6000000
def v152 : W := 0x63c71fff11c73f23420b2531952e
def v153 : W := 0xe3fffffe000000e36baf36000000
def v154 : W := 0x7fc71ffe0000003fd24ba4000000
def v155 : W := 0xffff1ffe000000efdb0b24000000
def v156 : W := 0x9c38e000f1f8c7dcbdf4dad1b8c6
def v157 : W := 0xffffffff0e0700fffbefb7264300
def v158 : W := 0xa3b8e380f1f8c7e36fbf7ed1b8c6
def v159 : W := 0xffc7fffe000000f7c26fa4000000
def v160 : W := 0xffffffff0e0038fffbefb72a4019
def v161 : W := 0xdc7ffc7e000000dcb9e492000000
def v162 : W := 0xffffffff11c73ffffbefb731952e
def v163 : W := 0xfffffffe11c007fffbefb6119006
def v164 : W := 0xffffffff000738fffbefb7200528
def v165 : W := 0xfffffffe0000003b72cbb4000000
def v166 : W := 0xffffffff0e0738fffbefb60c0631
def v167 : W := 0x63ff1ffe0000002b7b8b36000000
def v168 : W := 0xbc78e3f11e00ff3870c2b0080011
def v169 : W := 0xe03fc000041048c02de0
def v170 : W := 0xe000f800041049e02de8
def v171 : W := 0x3ff800041048c02de8
def v172 : W := 0x38000004004850b884
def v173 : W := 0xf8000010488024e8
def v174 : W := 0xffff00001fc000eddb000016d200
def v175 : W := 0xc7000010488120c6
def v176 : W := 0xffff00010e0700eddb0001264300
def v177 : W := 0x3f0000040048402da0
def v178 : W := 0xff80ff801fc007d6806d800b4013
def v179 : W := 0x38c700041048d1b8c6
def v180 : W := 0x11c00700000000119006
def v181 : W := 0x1038c700000040103084
def v182 : W := 0xbc78e3f1ffffff3874d2f8ddbef7
def v183 : W := 0xe0000000041009e00948
def v184 : W := 0x1e0007000000001c1215
def v185 : W := 0x63c71ffff1ffff23461b6df1bdee
def v186 : W := 0xe3fffffff1ffffe36fbf7ff1bdee
def v187 : W := 0xc07ffc7ff1ffffc02db45bf1bdee
def v188 : W := 0xe038c700041048c128c6
def v189 : W := 0xe038c000041049e029c8
def v190 : W := 0xe038c000041048d0b8c4
def v191 : W := 0xe03f0000041049e02de8
def v192 : W := 0xe038f800041048c02ce8
def v193 : W := 0xf1f8c700041048c128c2
def v194 : W := 0xf038c700041048d038c4
def v195 : W := 0xe1c0c700041048c1a8c6
def v196 : W := 0xe1c00000041008c18842
def v197 : W := 0xbc78e3f10e07383870c2b00c0631
def v198 : W := 0xe1f8c000041048c1a8c2
def v199 : W := 0xe1f80000041048d1b8c6
def v200 : W := 0xf1c0c700001000810042
def v201 : W := 0xff80ff81fff8ffd6847dc9fbf8df
def v202 : W := 0xf1f8c000041048d0b8c0
def v203 : W := 0xf1f80000040000509800
def v204 : W := 0xffff0001ffffc7eddf1049f7fbc6
def v205 : W := 0xe3f00000ff1020c2f00824b5
def v206 : W := 0x43870000e1c000c58f000162c900
def v207 : W := 0x1ffe0000c702001b6c8120c6
def v208 : W := 0x9c3800010e0700cc990001264300
def v209 : W := 0xff800000ff12007d8089005b
def v210 : W := 0x7f0000003f00295f0000549b00
def v211 : W := 0xfc7e0000f80020b45a8024e8
def v212 : W := 0x3f8000001fc0002dd2000016d200
def v213 : W := 0x47007e0038002146026c50b884
def v214 : W := 0x9c00e0010e0038d48064812a4019
def v215 : W := 0x780070003f00287082701436a4
def v216 : W := 0x43801c00e1c000c6803d01a3404a
def v217 : W := 0x63c71ffef1f80023460b24509800
def v218 : W := 0x3c0003801e0007385042a01c1215
def v219 : W := 0x40071c0ee00000c00d340be00948
def v220 : W := 0x7f007e003f00002d805a402da0
def v221 : W := 0x3f8003801fc007168049800b4013
def v222 : W := 0x2380038011c00723420b24119006
def v223 : W := 0x8038e001000738c029a413200528
def v224 : W := 0xffffffffffffff3b76dbfcddbef7
def v225 : W := 0x43871c0ee1c0000306190cc18842
def v226 : W := 0x9c38e0010e07381830c0900c0631
def v227 : W := 0x63c71ffe00380023460b6c50b884
def v228 : W := 0x63c70000f1f80021460000509800
def v229 : W := 0xffff1fffffffc7efdf1b6df7fbc6
def v230 : W := 0xffc7fffffff8fff7c67fedfbf8df
def v231 : W := 0x63c71ffe0000c723421b6c8120c6
def v232 : W := 0x63c71ffee038c023461b6cc028c0
def v233 : W := 0x63c71ffe1038c723420b64103084
def v234 : W := 0x63c71ffee1c00023461b2cc18842
def v235 : W := 0xc07ffc7fe03f38c02da413600d28
def v236 : W := 0xfff8fff1fffffffef0fff1bf76ff
def v237 : W := 0xfc7ffffffe3ffff87df6fbfc3ffd
def v238 : W := 0xc07f0001e03f00c00d0001600900
def v239 : W := 0xfffffc7ffffff8edffb45bf6ffe8
def v240 : W := 0xffffffffffffffd6adfddbeb6dfb
def v241 : W := 0xc07ffc7f003ff8c029a4532025a8
def v242 : W := 0xc07ffc7fe03fffc02db45be12dee
def v243 : W := 0xc07ffc7fe1fff8c02db45be1adea
def v244 : W := 0xfff8c700041048d7fac6
def v245 : W := 0x9c38e0010e0738dcb9e4920c0631
def v246 : W := 0x9c38e000000000dcb9e492000000
def v247 : W := 0x63c71ffffff8ff23461b6dfbf8df
def v248 : W := 0x63c71fffffffff23461b6cddbef7
def v249 : W := 0x63c71fffffffc723461b6df7fbc6
def v250 : W := 0x9c38e001000738dcb9e493200528
def v251 : W := 0x9c38e0010e0700dcb9e493264300
def v252 : W := 0xf1f8ff00041048d1bcee
def v253 : W := 0xf1f8c700041049f3f8ce
def v254 : W := 0xf1f8c700041049f1b9ce
def v255 : W := 0xf1f8c72146126cd1b8c6
def v256 : W := 0xf1f8c700041049f3f9c6
def v257 : W := 0xf1ffc700041048d1bde6
def v258 : W := 0xf1f8ff00041048d9bcf7
def v259 : W := 0xf1f8ff00041048d9b8df
def v260 : W := 0xf1ffc700041048d5bee6
def v261 : W := 0xf1ffc700041048d5bbc6
def v262 : W := 0x11e3fff000000401c36b5
def v263 : W := 0x1003ff8000000400024a0
def v264 : W := 0xbc78e3f1fe3fff3874d2f9fc3ffd
def v265 : W := 0x100073800000001200528
def v266 : W := 0xfff8c700041048ddbad7
def v267 : W := 0xfff8c700041048dbf8d7
def v268 : W := 0x43871c0e000000c78b2d06000000
def v269 : W := 0x10e0038000000012a4019
def v270 : W := 0x1e03ff800041048c02ce0
def v271 : W := 0x1e03f0000040001600900
def v272 : W := 0xffff0001fffff8eddf1049f6ffe8
def v273 : W := 0x1e038f800041049e028c8
def v274 : W := 0x1e000f800001001a00048
def v275 : W := 0xff80ff81ffffffd6847dc9eb6dfb
def v276 : W := 0x1e03fc000041049e029c0
def v277 : W := 0x3f8003800000003fd24ba4000000
def v278 : W := 0x3f8003801fc0003fd24ba416d200
def v279 : W := 0x3f80038011c0073fd24ba4119006
def v280 : W := 0x3f8003801fc0073fd24ba40b4013
def v281 : W := 0x63c71ffef1f80723460b24519806
def v282 : W := 0x63c71ffef1c0c723421b24919046
def v283 : W := 0xc07ffc7ee00000c02db41be00948
def v284 : W := 0xc07ffc7e003f00c02da45a402da0
def v285 : W := 0xc07ffc7e0000f8c029b45a8024e8
def v286 : W := 0xc07ffc7ee038c0c02db45ac028c0
def v287 : W := 0xc07ffc7fe000f8c029b413a00048
def v288 : W := 0xc07ffc7ff1ffffc02db45be12dea
def v289 : W := 0x1e03fff00041049e12dee
def v290 : W := 0xc07ffc7fffffffc02db45beb6dfb
def v291 : W := 0xc07ffc7ffffff8c02db45bf6ffe8
def v292 : W := 0xc07ffc7ffe3fffc02db45bfc3ffd
def v293 : W := 0x63c71ffef1ffc723461b6cd1bde6
def v294 : W := 0x63c71ffef1f8ff23461b6cd1bcee
def v295 : W := 0x63c71ffff1ffff23461b6cd1bce6
def v296 : W := 0x1e03ff800041049f43fec
def v297 : W := 0x1e03ff800041049f0bdec
def v298 : W := 0x1e03ff8c00d344be02de8
def v299 : W := 0x1e03ff800041049f4bfe8
def v300 : W := 0x1f1fff800041049f0bde8
def v301 : W := 0x1ee3ff800041049e66fe8
def v302 : W := 0x1e1fff800041049e1adea
def v303 : W := 0x1e03fff00041049e92dfb
def v304 : W := 0x1e03fff00041049e82dfd
def v305 : W := 0x1e1fff800041049e36dea
def v306 : W := 0x1e1fff800041049e2ede8
def v307 : W := 0x1f03fff00041049f03dec
def v308 : W := 0x1ee3ff800041049ec2ff9
def v309 : W := 0x1ee3ff800041049ea6df9
def v310 : W := 0x1f1ffc700041049f1b9c6
def v311 : W := 0x1f1f8ff00041049f1b8ce
def v312 : W := 0x1fe3fff00041048dc3ef5
def v313 : W := 0x1f1ffff00041049e12dea
def v314 : W := 0x1f1ffff00041048d1bce6
def v315 : W := 0x1fe3ff800041049f43fe8
def v316 : W := 0x1fe3fff00041049e82df9
def v317 : W := 0x1ffc0ff00001001ab405b
def v318 : W := 0x7f007e000000297b8236000000
def v319 : W := 0x1ffff000004000176db00
def v320 : W := 0x1fff8ff00041049eb68db
def v321 : W := 0x1fff8ff00041048d9b8d7
def v322 : W := 0x1fff8c700041049f3f8c6
def v323 : W := 0xfffe0000001220efb6000000
def v324 : W := 0x1fffff800041049e26de8
def v325 : W := 0x1ffffc700041048d5bac6
def v326 : W := 0x1ffffc000041049f6fbc0
def v327 : W := 0x1ffffff00041049fefffd
def v328 : W := 0x1ffffff00041049f7ffee
def v329 : W := 0x1ffffff00041049fdbfff
def v330 : W := 0x1ffffff00041049fbfdff
def v331 : W := 0x1ffffff00041049fffeff
def v332 : W := 0x1ffffff00041049fffbdf
def v333 : W := 0x1ffffff00041049ff7fff
def v334 : W := 0x1ffffff00041049fffff7
def v335 : W := 0xfc7e0000000020a412000000
def v336 : W := 0x3f800001ffff002dd6000176db00
def v337 : W := 0xbc7800011e3f00ecd90001365300
def v338 : W := 0x1c0000000002003d0081004a
def v339 : W := 0x380f1f8c702041b6cd1b8c6
def v340 : W := 0x70000000002082700024a4
def v341 : W := 0x1ffe00000002000b24000000
def v342 : W := 0x9c380001ffff00cc9d000176db00
def v343 : W := 0x63c7fffef1f8ff3366dbfcd9bcf7
def v344 : W := 0x1ffef1f8c702041b6cd1b8c6
def v345 : W := 0xe001e03ff80024b45be02de8
def v346 : W := 0xbc78ffff1e3fff3a70dbfc9d36f7
def v347 : W := 0xbc78fff11e3fff3a70fff09d36ff
def v348 : W := 0xff800001ffc000edd2000136d200
def v349 : W := 0xc07fffffe03fffd22dfddbe92dfb
def v350 : W := 0xfc7fe03ff80024b45be02de8
def v351 : W := 0xff80ffffffc0ffd6a0fddbab64fb
def v352 : W := 0xff80fff1ffc0ffd6a0fff1ab64ff
def v353 : W := 0xfff00000ff1220fdd08924fb
def v354 : W := 0xfff00000ff1220dbf08924f7
def v355 : W := 0xbc780001ffff002854000176db00
def v356 : W := 0xff800001ffff00c484000176db00
def v357 : W := 0xfffe0000ff1220fffc8924ff
def v358 : W := 0xfffe0000ff1220fffa8924ff
def v359 : W := 0xfffe0000ff1220fff68924ff
def v360 : W := 0xfffe0000ff1220fffe8924ff
def v361 : W := 0xfffe0000ff1220fffe8924fb
def v362 : W := 0xfffe0000ff1220fffe8924f7
def v363 : W := 0xffff0000000000eddb0000000000
def v364 : W := 0x380001e03ff8002d905be02de8
def v365 : W := 0x70000000000010f0000408900
def v366 : W := 0xffffffffffff00ffffefb776db00
def v367 : W := 0x47007e00000021420224000000
def v368 : W := 0x9c00e001ffc0ffd4807481ab405b
def v369 : W := 0x63ff1ffef1ffc72b769b7cd5bee6
def v370 : W := 0x1ffffff00041049fffffb
def v371 : W := 0xc07ffc7fe03f00c02da413600900
def v372 : W := 0x47fffe0000003362efb6000000
def v373 : W := 0x471ffe00000023420b24000000
def v374 : W := 0x47007ef1f8c72146126cd1b8c6
def v375 : W := 0x7f0070003f002976827054bea4
def v376 : W := 0xbc7fe3ff1e3fff3976c2fc5cbeb5
def v377 : W := 0xbc7fe3f11e3fff397fc2f05cbfb5
def v378 : W := 0xffff0071ffff00edff827176ffa4
def v379 : W := 0x7f007e00000000298012000000
def v380 : W := 0x3f800381ffc0ff16805981ab405b
def v381 : W := 0xbc00e381ffc0ff10005081ab405b
def v382 : W := 0xff800001ffc0ffc4801001ab405b
def v383 : W := 0xff800381ffc007d68049812b4013
def v384 : W := 0x7f007e003f00297f827654bfa4
def v385 : W := 0x7f1ffe0000002b7b8b36000000
def v386 : W := 0x7f007e003f00297f827e54bfa4
def v387 : W := 0x7f007e003f00297f827e54bea4
def v388 : W := 0x7f007e003f00297f827c54bfa4
def v389 : W := 0xff80ff80000000d6806d80000000
def v390 : W := 0x7f007fe03ff8002d905be02de8
def v391 : W := 0xffffffffffc0fffffbffb7ab405b
def v392 : W := 0x7ffc7e000000297ba636000000
def v393 : W := 0x7ffc7e0000000029a412000000
def v394 : W := 0x7ffc7fe03ff8002db45be02de8
def v395 : W := 0x204003f000000020400220000000
def v396 : W := 0x7ffffe0000001229efb6000000
def v397 : W := 0x20000380f1f8c700041048d1b8c6
def v398 : W := 0x3800000f1f8c70306194cd1b8c6
def v399 : W := 0x20400000f1f8c720441048d1b8c6
def v400 : W := 0x20000380f1f8c720441268d1b8c6
def v401 : W := 0x204003f0f1f8c720441268d1b8c6
def v402 : W := 0x7f007e003f00297f827a54bfa4
def v403 : W := 0x7fc71ffefff8c73b565becddbad7
def v404 : W := 0x2380038000000023420b24000000
def v405 : W := 0x23800380f1f8c702041948d1b8c6
def v406 : W := 0x8038e000000000c029a412000000
def v407 : W := 0x23800381f1ffff23461b6df1bdee
def v408 : W := 0x3c0003811e3fff385042e01c36b5
def v409 : W := 0x3c000380fff8c7385452e8ddbad7
def v410 : W := 0xbff8e3f11fffff3b72cbf41db6b7
def v411 : W := 0xbff8e3f11e3fff3ff2cbf41c36b5
def v412 : W := 0x40071c0e000000c0092402000000
def v413 : W := 0x3c000381fe3fff385452e9fc3ffd
def v414 : W := 0x3f800000fff8c72dd61048d7fac6
def v415 : W := 0x3f8003801fc0073fd24ba41d9217
def v416 : W := 0x3f8003801e00073b524ba41c1215
def v417 : W := 0xbc78e3f00000003870c2b0000000
def v418 : W := 0xffffffff1e3ffffffbeff61c36b5
def v419 : W := 0xc07ffc7e000000c4a9a412000000
def v420 : W := 0x3f8003801fc0073ed04ba01f5217
def v421 : W := 0x3f8003801fc0073dd242a01ed215
def v422 : W := 0xfffffffe1fc007fffbefb61d9217
def v423 : W := 0x3f8003801fc0073fd249801fd213
def v424 : W := 0x3f800381fff8ff37c65bedfbf8df
def v425 : W := 0x3f800380fff8c7168459c8dbf8d7
def v426 : W := 0x3f8003801fc0073fd24ba41fd213
def v427 : W := 0x3f8003801fc0073fd24ba41f5217
def v428 : W := 0x3f8003801fc0073fd24ba41ed215
def v429 : W := 0x3f800380f1f8c73fd65becd1b8c6
def v430 : W := 0x3f8003801fc0073fd24ba41fd217
def v431 : W := 0xffffffffe03ff8ffffffffe02de8
def v432 : W := 0x3f800381ffffff3b565becddbef7
def v433 : W := 0x3f800381ffffff168459c9eb6dfb
def v434 : W := 0x3f800381ffffc72fd61b6df7fbc6
def v435 : W := 0x3f80ff81ffc0ff16807d81ab405b
def v436 : W := 0x3f800001fffff82dd61049f6ffe8
def v437 : W := 0x23800000f1f8c721461048d1b8c6
def v438 : W := 0x4007fffe000000d229efb6000000
def v439 : W := 0x3fff0001ffff002ddf000176db00
def v440 : W := 0xc3fffc7fe1fff8c6adbd5be36dea
def v441 : W := 0x3ffffffe0000003ffbefb6000000
def v442 : W := 0x4007fc7e000000c029a412000000
def v443 : W := 0x40071c0fe03ff8c00d344be02de8
def v444 : W := 0xbf80e381ffc0ffd6807d81ab405b
def v445 : W := 0xbc38e3811e3fff3870c2f01c36b5
def v446 : W := 0xbfb80001ffff00eddf000176db00
def v447 : W := 0xe3ffffffe03ff8e36fbf7fe02de8
def v448 : W := 0xe3fffffff1ffff23669b7cd1bce6
def v449 : W := 0x40471c7e00000021420224000000
def v450 : W := 0xe3fffffef1f8c7e36fbf7ed1b8c6
def v451 : W := 0x40471c7e000000c0092402000000
def v452 : W := 0x4047fc7e0000000020a412000000
def v453 : W := 0x40471c7ef1f8c700041048d1b8c6
def v454 : W := 0xe3fffffff1ffffc22dbd5be12dea
def v455 : W := 0x40471ffe00000002000b24000000
def v456 : W := 0x40471c7fe03ff800041049e02de8
def v457 : W := 0x407f1c7e000000297b8236000000
def v458 : W := 0x407f1c7e00000000298012000000
def v459 : W := 0x4047fffe0000001220efb6000000
def v460 : W := 0x407f1c7e000000c029a412000000
def v461 : W := 0xff87ff81ffc0ffd78f7d81ebc95b
def v462 : W := 0x407ffc7ee03ff8c02db45be02de8
def v463 : W := 0x407ffc7ee03ff8002db45ac02de8
def v464 : W := 0xff87ff8fffc0ffd68d7d8beb495b
def v465 : W := 0x43871c00e1c000c68d3d01e3494a
def v466 : W := 0xffff1c01ffff00efdf3d01f7db4a
def v467 : W := 0x43871c0e00000003020904000000
def v468 : W := 0x9c38e0011e3fff1830c0d01c36b5
def v469 : W := 0xbc7800011e3fff285000401c36b5
def v470 : W := 0xbc00e3811e3fff100040c01c36b5
def v471 : W := 0xbc78e0011e3f383870c0901c1631
def v472 : W := 0x43871c0ee1c000c78f3d0fe3494a
def v473 : W := 0x43871c0ee1c000c78f3d07e3c94a
def v474 : W := 0x43871c0ee1c000c78f3d0de3c94a
def v475 : W := 0x43871c0ee1c000c78f3d0be3c94a
def v476 : W := 0x43871c0ef1f8c70306194cd1b8c6
def v477 : W := 0x43871c0ee1c000c78f3d0fe3c94a
def v478 : W := 0x407f1c7e000000e97ba636000000
def v479 : W := 0x43871ffe00000003020b24000000
def v480 : W := 0x43871ffe000000c78b2f26000000
def v481 : W := 0x43871ffef1f8c703061b6cd1b8c6
def v482 : W := 0x4387fffe0000001322efb6000000
def v483 : W := 0x4387fc7e000000c7abad16000000
def v484 : W := 0x43ff1c7e0000002b7b8b36000000
def v485 : W := 0x43c71ffee1f8c723461b6cd1b8c6
def v486 : W := 0x43c71c7e000000c78b2d06000000
def v487 : W := 0x43c71c7e00000023420b24000000
def v488 : W := 0x43c71c7e00000003020904000000
def v489 : W := 0x43c71ffee1f8c703061b6cc1a8c6
def v490 : W := 0x43c71c7e000000e7cb2f26000000
def v491 : W := 0x63800000f1f8c700041048d1b8c6
def v492 : W := 0x43ff1c7e000000c7abad16000000
def v493 : W := 0x60471ffe00000020400220000000
def v494 : W := 0x43fffffe000000fffbefb6000000
def v495 : W := 0x63801f8000000002000900000000
def v496 : W := 0xffc7ffffffc0fff7c27fa5ab405b
def v497 : W := 0xffc7fffffff8ffd6847dc9eb68db
def v498 : W := 0xffc7fffffff8ff33465becd9b8d7
def v499 : W := 0x63871f8ef1c0c70306190cc18842
def v500 : W := 0x63801f80f1f8c702041948d1b8c6
def v501 : W := 0x63801f80f1c0c723421b24919046
def v502 : W := 0x63871f8ef1c00723461b2cd19846
def v503 : W := 0x63801ffef1c0c702001b6c8120c6
def v504 : W := 0x63c01ff0f1f8c722401b609130c6
def v505 : W := 0x63871ffef1c0c723461b6cd1b8c6
def v506 : W := 0x63871ffef1c0c703061b6cc1a8c6
def v507 : W := 0x63c7000000000021420000000000
def v508 : W := 0x63c71ffe00000002000900000000
def v509 : W := 0x63c703f0f1f8c72146026050b884
def v510 : W := 0x63c70380f1f80723460b24519806
def v511 : W := 0x63c70000f1f8c721461048d1b8c6
def v512 : W := 0x63c71f80f1f8c723461900d19842
def v513 : W := 0x63c71c7e00000021420000000000
def v514 : W := 0x9c38e3f11e3fff1830c2f01c36b5
def v515 : W := 0xbc38e3811e3fff1830c0d01c36b5
def v516 : W := 0xffb80001ffff00cc9d000176db00
def v517 : W := 0xc07ffc7f003ff8002080500024a0
def v518 : W := 0xdfbf0001ffff00cd9f000176db00
def v519 : W := 0xffff007fffff00eddf022576db00
def v520 : W := 0xbc7fe3ff1e3fff3972c2f41c36b5
def v521 : W := 0x63ff1ffef1ffc72b5f1b6cd5bbc6
def v522 : W := 0x63c7fffef1f8ff2366bf7ed1bcee
def v523 : W := 0x63c7fffef1f8c73366fffed1b8c6
def v524 : W := 0x63c71ffef1f8c7e7cf3f6ed1b8c6
def v525 : W := 0x63ff1ffef1ffc7236f9b7ed1bde6
def v526 : W := 0x63ff1ffef1f8c72b7f9b7ed1b8c6
def v527 : W := 0x7fc71ffef1f8c73fd65becd1b8c6
def v528 : W := 0xff80ff80f1c0c7d6807d80810042
def v529 : W := 0x9c38e0010e0738dcb9c0912e4731
def v530 : W := 0x9c38e0010e0738dcb0e4912e4639
def v531 : W := 0x9c38e0010e0738dc9964812e4319
def v532 : W := 0xffc7fffef1f8c7f7c67fecd1b8c6
def v533 : W := 0xffff1ffef1f8c7efdf1b6cd1b8c6
def v534 : W := 0x63c71ffe00000033424ba4000000
def v535 : W := 0x63c71ffe00000023422f26000000
def v536 : W := 0xfffffffef1f8c7fffffffed1b8c6
def v537 : W := 0xfffffffef1f8c73b76dbfcd1b8c6
def v538 : W := 0xfffffffef1c0c7fffbffb6810042
def v539 : W := 0x63c71ffe00000023420b24109004
def v540 : W := 0x63c71ffe00000027c20b24000000
def v541 : W := 0x63c71ffe00000023628b36000000
def v542 : W := 0x63c71ffe000000234b0b26000000
def v543 : W := 0x63c71ffe0000002b520b24000000
def v544 : W := 0x63c71ffe01c00023420b24018002
def v545 : W := 0x63c71ffe000000e7cb0b24000000
def v546 : W := 0x63c71ffe000000e7c22f24000000
def v547 : W := 0x63c71ffe000000e34b2f26000000
def v548 : W := 0x63c71ffe00000723420b24010006
def v549 : W := 0x63c71ffe10380023420b24101000
def v550 : W := 0x63c71ffe1000c723420b24000000
def v551 : W := 0x63c71ffe10000723420b24101004
def v552 : W := 0x63c71ffe11c00723420b24010002
def v553 : W := 0x63c71ffe11c00023420b24109000
def v554 : W := 0x63c71ffee1c0c723461b6cc1a8c6
def v555 : W := 0x63c71ffef1c0c702001900810042
def v556 : W := 0x63c71ffef1c00023420b24000000
def v557 : W := 0x63c71ffef1c0c723421b6c8120c6
def v558 : W := 0x63c71ffef1f80723461b6cd1b8c6
def v559 : W := 0x63c71ffef1c0c723461b2cc18842
def v560 : W := 0x63ff1ffe000000effbaf36000000
def v561 : W := 0x63c71ffef1f8c723461948d1b8c2
def v562 : W := 0x63c71ffef1f8c702041b6cc128c6
def v563 : W := 0x63c71ffef1f8c702041948d1b8c6
def v564 : W := 0x63c71ffef1f8c722441b68d138c6
def v565 : W := 0x63c71ffef1f8c721461268d0b8c4
def v566 : W := 0x63c71ffef1f8c70306194cc1a8c2
def v567 : W := 0x63c71ffef1f8c723460b6450b884
def v568 : W := 0x63c71ffef1f8c723421b649130c6
def v569 : W := 0x63c7fffe0000002362af36000000
def v570 : W := 0x63c71ffef1f8c723461b6cc128c2
def v571 : W := 0x63c71ffef1f8c723461b24d19842
def v572 : W := 0x63c7fffe0000003362cbb4000000
def v573 : W := 0x63c7fffe00000033426fa4000000
def v574 : W := 0x63ff1ffe0000002b5b0b24000000
def v575 : W := 0x63ff1ffe000000236b8b36000000
def v576 : W := 0x63c7fffe000000f7ebefb6000000
def v577 : W := 0x63ff1ffe0000002b728b34000000
def v578 : W := 0x7fc71ffe0000003b524ba4000000
def v579 : W := 0x63fffffe0000003b7befb6000000
def v580 : W := 0x7f87fffe000000fffbefb6000000
def v581 : W := 0x7f80ff80ffc0ffd6807d81ab405b
def v582 : W := 0x7f80ff80ffc0ff16807d808b405b
def v583 : W := 0x7fc71ffe00000037c24ba4000000
def v584 : W := 0x7fc71ffe0000002fd20b24000000
def v585 : W := 0x7fc7fffe0000003ff2efb6000000
def v586 : W := 0x7fc71ffe1e00073b524ba41c1215
def v587 : W := 0x7fc71ffe000000ffdb6fa6000000
def v588 : W := 0x7fc71ffe1fc00737c24ba40b4013
def v589 : W := 0x7fc71ffe1fc0002fd20b2416d200
def v590 : W := 0x7fff1ffe0000003ffbcbb6000000
def v591 : W := 0x7fff0000ffff00eddf000176db00
def v592 : W := 0x7fff0000ffff002ddf000056db00
def v593 : W := 0x7fff1ffe000000fffbefb6000000
def v594 : W := 0x8078fc7f003ff80020b45a8024e8
def v595 : W := 0x8038e001f1ffffc02db45bf1bdee
def v596 : W := 0x8038e001e03ff800249059e02de8
def v597 : W := 0x80380001e03ff8c00d1049e02de8
def v598 : W := 0x8000e001e03ff8c0043449e02de8
def v599 : W := 0x8078e07000000000208010000000
def v600 : W := 0xfc7fffff1e3ffff879e6f21c36b5
def v601 : W := 0x80780001e03ff800041049e02de8
def v602 : W := 0xfc7ffffffe3fff3874d2f8dc3ef5
def v603 : W := 0x8078e071003ff8c029a4532025a8
def v604 : W := 0xfc7ffffffe3fffd02df4dbe82df9
def v605 : W := 0x8078e071e03ff800249059e02de8
def v606 : W := 0x9c38e001ee3ff81834d0d9ec2ff9
def v607 : W := 0x9c00e001fff8ffd48474c9fbf8df
def v608 : W := 0x807ffc7f003ff8002db45ac02de8
def v609 : W := 0x807fe07f003ff8002d805a402da0
def v610 : W := 0x807fe07f003f38c02da45b602da8
def v611 : W := 0x9c00e001ee3ff8d48474c9ea6df9
def v612 : W := 0x807ffc7f003ff8c02db45be02de8
def v613 : W := 0x9c380001ffffc7cc9d1049f7fbc6
def v614 : W := 0x9c380001ee3ff8cc9d1049e66fe8
def v615 : W := 0x9c38e001e03ff8dcbdf4dbe02de8
def v616 : W := 0x9c38e001ffffff1834d0d8ddbef7
def v617 : W := 0x9c38e001fffff8ccbdb45bf6ffe8
def v618 : W := 0x9c38e001fe3fffd83df4dbfc3ffd
def v619 : W := 0x9c38e001ffffffd4adf4dbeb6dfb
def v620 : W := 0x9c7ffffe000000fffbefb6000000
def v621 : W := 0x9c78e3f10e3fff3870c2f01c36b5
def v622 : W := 0x9c78e3f10e3fff1830c2f00c26b5
def v623 : W := 0x8000e001e03ff800041049e02de8
def v624 : W := 0xfff8e3f1fffffffcf0c2f13e76b5
def v625 : W := 0xfff8fff1ffffff3a70dbf09d36f7
def v626 : W := 0xfff8ff81fffffffed07d81bf525b
def v627 : W := 0xfff8fff1ffffffd6a0fdd1ab64fb
def v628 : W := 0xbc00e381fff8ff100450c8d9b8d7
def v629 : W := 0xbc00e381fe3fff100450c9e82df9
def v630 : W := 0xbc780001ffffc728541048d5bac6
def v631 : W := 0xffffe3f1ffffff3976c2f05cbeb5
def v632 : W := 0xffffe381fffffffddf40817edb11
def v633 : W := 0xbc780001fe3ff828541049f43fe8
def v634 : W := 0xbc78e3811e3fff3870c0901c1631
def v635 : W := 0xbc78e3811e3fff385042a01c1215
def v636 : W := 0xbc78e3811e3fff385040c01c36b5
def v637 : W := 0xbf80e381ffc0ff16805981ab405b
def v638 : W := 0xbc78e3f11e3fff1020c0d01c36b5
def v639 : W := 0xbc78e3f11e3f003870c2b0141200
def v640 : W := 0xbc78e3f1003ff83870c2f00024a0
def v641 : W := 0xbc78e3f11e3fff3870c0d01c36b1
def v642 : W := 0xbc78e3f11e3fff287082701436a4
def v643 : W := 0xbc78e3f11e3fff1830c0d00c26b1
def v644 : W := 0xbc78e3f11e3fff1020c2f00824b5
def v645 : W := 0xbc78e3f11e3fff385042e01c3295
def v646 : W := 0xbc78e3f11e3fff3060c2f01834b5
def v647 : W := 0xbc7ffffe0000003b7befb6000000
def v648 : W := 0xbc78e3f11e3fff3870c2f00824b1
def v649 : W := 0xbc78e3f11e3fff3870c2b01c1211
def v650 : W := 0xbff80001ffff002dd6000176db00
def v651 : W := 0xc000fc00000000c0002400000000
def v652 : W := 0xc0000001e03ff8c0041049e02de8
def v653 : W := 0xc078fc71e03ff8c020b451a024e8
def v654 : W := 0xc047fc7e000000c0002400000000
def v655 : W := 0xc000fc01e03ff8c0043449e02de8
def v656 : W := 0xc07f0000000000c0090000000000
def v657 : W := 0xc07f0001e03ff8c00d1049e02de8
def v658 : W := 0xc3fffc7fe03ff8c7afbd5fe02de8
def v659 : W := 0xc07ffc01e03ff8c00d3401e00948
def v660 : W := 0xc07fe071e03ff8c02d8051602da0
def v661 : W := 0xc07fe001e03f38c02da413600d28
def v662 : W := 0xc07ffc7e00000000208010000000
def v663 : W := 0xff87ff8fffc0ffd6897d83ab405b
def v664 : W := 0xffff1c0fffff00eddf240376db00
def v665 : W := 0xc07ffc7fe03ff8e97fb67fe02de8
def v666 : W := 0xc07fffffe03fffc22dbf7fe12dee
def v667 : W := 0xc07fffffe03ff8d22dffffe02de8
def v668 : W := 0xffffffff003ff8fffbeff60024a0
def v669 : W := 0xc3fffc7fe1fff8c5afb45be2ede8
def v670 : W := 0xc3fffc7fe1fff8c32fbd5fe1adea
def v671 : W := 0xdc7ffc7fe03ff8dcbdf4dbe02de8
def v672 : W := 0xfffffc7fe03ff8edffb45be02de8
def v673 : W := 0xfc7fffffe03ff8f87df6fbe02de8
def v674 : W := 0xc07ffc7e000000c229ad16000000
def v675 : W := 0xc07ffc7e000000c029a413200108
def v676 : W := 0xffffffffe03ff8d6adfddbe02de8
def v677 : W := 0xc07ffc7e000000c12ba416000000
def v678 : W := 0xc07ffc7e000000c029a636000000
def v679 : W := 0xc07ffc7e000000d029e492000000
def v680 : W := 0xc07ffc7e000000c839a412000000
def v681 : W := 0xc07ffc7e000000e16ba636000000
def v682 : W := 0xc07ffc7f000038c029a413200008
def v683 : W := 0xc07ffc7e000038c029a412000428
def v684 : W := 0xc07ffc7e000000e97ba412000000
def v685 : W := 0xc07ffc7e003ff8c02db45ac02de8
def v686 : W := 0xc07ffc7e000700c029a412000520
def v687 : W := 0xc07ffc7f000738c029a412000420
def v688 : W := 0xc07ffc7f000700c029a413200100
def v689 : W := 0xc07ffc7f0000f8c029a412000000
def v690 : W := 0xc07ffc7f003f00c029a412000000
def v691 : W := 0xc07ffc7f003ff8c02da45a402da0
def v692 : W := 0xc07ffc7f003ff8c029b45a8024e8
def v693 : W := 0xc07ffc7fe00000c029a413200000
def v694 : W := 0xc07ffc7fe03ff8c02d9059e02de0
def v695 : W := 0xc07ffc7fe03ff800249059e02de8
def v696 : W := 0xc07ffc7fe03f38c02db45be02de8
def v697 : W := 0xc07ffc7fe03ff8c00d3449e029c8
def v698 : W := 0xc07ffc7fe03ff8002d905ac02de0
def v699 : W := 0xc07ffc7fe03ff80024b45ac02ce8
def v700 : W := 0xc07ffc7fe03ff8c029b453a024e8
def v701 : W := 0xc07ffc7fe03ff8c024b459e02ce8
def v702 : W := 0xc07ffffe000000d229ed92000000
def v703 : W := 0xc07ffc7fe03ff8c02db45ac02ce0
def v704 : W := 0xc07ffc7fe03ff8c02db413e00948
def v705 : W := 0xc07ffc7fe03ff8c02da453602da0
def v706 : W := 0xc07ffffe000000d029e6b2000000
def v707 : W := 0xc07ffffe000000c229af36000000
def v708 : W := 0xc3fffc7e000000c32bad16000000
def v709 : W := 0xc07ffffe000000fb7befb6000000
def v710 : W := 0xc3fffc7e000000c5aba412000000
def v711 : W := 0xc07ffc7e000000e879a632000000
def v712 : W := 0xc07f1c7e000000c0090000000000
def v713 : W := 0xe3fffffe000000c229ad12000000
def v714 : W := 0xdc7ffffe000000deb9efb6000000
def v715 : W := 0xdc7ffc7e000000d839e492000000
def v716 : W := 0xc3fffffe000000d7abefb6000000
def v717 : W := 0xc3fffc7e000000effbaf36000000
def v718 : W := 0xdc7ffc7e000000d4a9e492000000
def v719 : W := 0xdc7ffc7e000000ccb9a412000000
def v720 : W := 0xdc7ffc7f0e0038d4a9e4932a4019
def v721 : W := 0xdc7ffc7e000000fdfbe6b6000000
def v722 : W := 0xdc7ffc7f0e0738d839e4920c0631
def v723 : W := 0xdc7ffc7f0e0700ccb9a413264300
def v724 : W := 0xdffffc7e000000fffbefb6000000
def v725 : W := 0xdfff0001efff00cd9f000166cb00
def v726 : W := 0xdfbffffe000000dfbbefb6000000
def v727 : W := 0xdffffc7e000000dfbbed96000000
def v728 : W := 0xdfff0001efff00eddf000176db00
def v729 : W := 0xe3ff1ffe000000e34b0b24000000
def v730 : W := 0xe3c7fffe000000e3422f24000000
def v731 : W := 0xe07ffffe000000e069a632000000
def v732 : W := 0xe3fffffe00000023628b34000000
def v733 : W := 0xe3fffc7e000000e16ba412000000
def v734 : W := 0xfc7ffffe000000f97be6b6000000
def v735 : W := 0xe3ffffff000738e36baf37200528
def v736 : W := 0xe3fffffe000000eb7baf36000000
def v737 : W := 0xe3fffffe000000e7ebaf36000000
def v738 : W := 0xe3fffffe11c007e36baf36119006
def v739 : W := 0xe3fffffe000000f36befb6000000
def v740 : W := 0xfc7ffffe0000003870c2b0000000
def v741 : W := 0xfc7ffc7f1e3f00e879a412141200
def v742 : W := 0xfc7ffc7e000000e879a412000000
def v743 : W := 0xfc7ffffe000000d029e492000000
def v744 : W := 0xfc7ffffe000000fcf9e6b2000000
def v745 : W := 0xfc7ffffe000000fa79efb6000000
def v746 : W := 0xfc7fffff0e0738f879e6b32c0739
def v747 : W := 0xffffff81ffffffd68d7d81eb495b
def v748 : W := 0xff80ff81ffc0ffd6805981ab4053
def v749 : W := 0xff80e381ffc0ffd48064812a4019
def v750 : W := 0xff800001fffff8c4841049e26de8
def v751 : W := 0xff80e381ffc0ffd4805081ab405b
def v752 : W := 0xff80e381ffc0ffd68049812b4013
def v753 : W := 0xff80ff81ffc0ff12005981ab405b
def v754 : W := 0xff80ff81ffc000d6806d81224000
def v755 : W := 0xff80ff81ffc0ffc6803d01a3404a
def v756 : W := 0xff80ff81ffc0ff168059808b4053
def v757 : W := 0xff80ff81ffc0ff12007d8089005b
def v758 : W := 0xff80ff81ffc0ffd4807481aa4059
def v759 : W := 0xff80ff81ffc0ffd2007d81a9005b
def v760 : W := 0xffc7fffe000000ffd26fa4000000
def v761 : W := 0xffc71fffffc000e7c20b25224000
def v762 : W := 0xff87fffe000000d7abefb6000000
def v763 : W := 0xff80ff81ffc0ffd6807d80890053
def v764 : W := 0xff80ff81ffc0ffd6806d812a4011
def v765 : W := 0xffc71ffe000000e7c20b24000000
def v766 : W := 0xffc7fffe000000d6806d80000000
def v767 : W := 0xffc7fffe00000033424ba4000000
def v768 : W := 0xffc7fffe000000f7e2efb6000000
def v769 : W := 0xffc7fffe000000f7cb6fa6000000
def v770 : W := 0xffc7fffe1fc007f7c26fa41bd017
def v771 : W := 0xfff80001ffff00ecd90001365300
def v772 : W := 0xfff80001ffff00ecd4000176db00
def v773 : W := 0xfff80001ffff00edd2000136d200
def v774 : W := 0xff800001fff8c7c4841049f3f8c6
def v775 : W := 0xffff1c7e000000eddb0000000000
def v776 : W := 0xffff0001ffc000eddb0001224000
def v777 : W := 0xffff00011e3f00eddb0000141200
def v778 : W := 0xffff0001ffff002956000176db00
def v779 : W := 0xffff0001ffff002dd6000056da00
def v780 : W := 0xffff0001ffff00295f0000549b00
def v781 : W := 0xffff0001ffff00e95f0001749b00
def v782 : W := 0xffff0001ffff00c58f000162c900
def v783 : W := 0xffff0001ffff00c48d000176db00
def v784 : W := 0xffff0001ffff00e5cf000172d900
def v785 : W := 0xffff0001ffff00cc9d0001664b00
def v786 : W := 0xffff0001ffff00eddb0001365200
def v787 : W := 0xffff0001ffff00edd6000176da00
def v788 : W := 0xffff0001ffff00ecdd0001765b00
def v789 : W := 0xffff0001ffff00eddf0001624900
def v790 : W := 0xffff0001ffff00eddf0000549a00
def v791 : W := 0xfffffc7e000000edfba636000000
def v792 : W := 0xffff1ffe000000ffdb4ba4000000
def v793 : W := 0xffff1ffe0000002b520b24000000
def v794 : W := 0xffff1c7e000000effbaf36000000
def v795 : W := 0xffff1ffe000000effb8b36000000
def v796 : W := 0xffff1ffe000000efdb2f26000000
def v797 : W := 0xffff1fff0e0700efdb0b25264300
def v798 : W := 0xffff1ffe1fc007efdb0b2417d206
def v799 : W := 0xfffffc7e000000c4a9a412000000
def v800 : W := 0xfffffc7e1fc000edfba41216d200
def v801 : W := 0xfffffc7e000000fdfbe492000000
def v802 : W := 0xfffffc7e000000effbad16000000
def v803 : W := 0xfffffc7f0e0738edfba413264728
def v804 : W := 0xfffffffe0000003ff2cbb4000000
def v805 : W := 0xfffffffe0000003b7bcbb6000000
def v806 : W := 0xfffffffe0000003b72efb6000000
def v807 : W := 0xfffffffe000038fffbefb6080019
def v808 : W := 0xfffffffe000000fdfbe6b2000000
def v809 : W := 0xfffffffe000000effbaf36000000
def v810 : W := 0xfffffffe000000deb9ed92000000
def v811 : W := 0xfffffffe000000d7abed96000000
def v812 : W := 0xfffffffe000000fb7befb6000000
def v813 : W := 0xfffffffe000000f7ebefb6000000
def v814 : W := 0xfffffffe000000fff2efb4000000
def v815 : W := 0xfffffffe000000ffdb6fa4000000
def v816 : W := 0xfffffffe000000fef9efb2000000
def v817 : W := 0xfffffffe000000fffbed92000000
def v818 : W := 0xfffffffe000000fffbcbb4000000
def v819 : W := 0xfffffffe000000fffbefb7224100
def v820 : W := 0xfffffffe000000fffbefb6149200
def v821 : W := 0xfffffffe000000fffbefb6141204
def v822 : W := 0xfffffffe000000fffbefb6109004
def v823 : W := 0xfffffffe000000fffbefb7224008
def v824 : W := 0xfffffffe000000fffbefb7200108
def v825 : W := 0xfffffffe000007fffbefb6090013
def v826 : W := 0xfffffffe000007fffbefb6080015
def v827 : W := 0xfffffffe000007fffbefb6010006
def v828 : W := 0xfffffffe000038fffbefb6000428
def v829 : W := 0xfffffffe0e0000fffbefb60c0211
def v830 : W := 0xfffffffe003f00fffbefb6141200
def v831 : W := 0xfffffffe000700fffbefb6000520
def v832 : W := 0xfffffffe0000fffffbefb6080011
def v833 : W := 0xfffffffe000038fffbefb6080431
def v834 : W := 0xfffffffe000700fffbefb6040620
def v835 : W := 0xfffffffe000700fffbefb6040300
def v836 : W := 0xfffffffe01c000fffbefb6034002
def v837 : W := 0xfffffffe01c000fffbefb602c000
def v838 : W := 0xfffffffe01c000fffbefb6018002
def v839 : W := 0xfffffffe0e0000fffbefb60a4011
def v840 : W := 0xfffffffe0e0000fffbefb6064200
def v841 : W := 0xfffffffe103800fffbefb6101000
def v842 : W := 0xfffffffe1000c7fffbefb6000000
def v843 : W := 0xfffffffe100007fffbefb6101004
def v844 : W := 0xfffffffe11c007fffbefb6010002
def v845 : W := 0xfffffffe11c000fffbefb6109000
def v846 : W := 0xfffffffe1e0007fffbefb6080011
def v847 : W := 0xfffffffe1e0000fffbefb6141200
def v848 : W := 0xfffffffe1fc000fffbefb6024000
def v849 : W := 0xfffffffe000000d6a9efb6000000
def v850 : W := 0xffffffff0e0738d6a9ed932a4539
def v851 : W := 0xffffffff000038fffbefb7200008
def v852 : W := 0xfffffffe1fc007d6a9ed920b4013
def v853 : W := 0xfffffffe1fc0073b72cbb41d9217
def v854 : W := 0xfffffffe1fc007fffbefb61bd017
def v855 : W := 0xfffffffe1fc007fffbefb617d206
def v856 : W := 0xfffffffe1fc007fffbefb61fd213
def v857 : W := 0xfffffffe1fc007fffbefb61f5217
def v858 : W := 0xfffffffe1fc007fffbefb61ed215
def v859 : W := 0xfffffffef1c000fffbefb6000000
def v860 : W := 0xfffffffee1c000fffbefb7224000
def v861 : W := 0xffffffff0e0000fffbefb7224000
def v862 : W := 0xffffffff000738fffbefb6000420
def v863 : W := 0xffffffff000700fffbefb7200100
def v864 : W := 0xffffffff0000f8fffbefb6000000
def v865 : W := 0xffffffff003f00fffbefb6000000
def v866 : W := 0xffffffff0e0700fffbefb6040200
def v867 : W := 0xffffffff0e0038fffbefb6080011
def v868 : W := 0xffffffff0e07383b72cbb40c0631
def v869 : W := 0xffffffff1e073ffffbefb61c1635
def v870 : W := 0xffffffff0e0738fffbefb72e4639
def v871 : W := 0xffffffff0e0738fffbefb72a4539
def v872 : W := 0xffffffff0e0738fffbefb7264728
def v873 : W := 0xffffffff0e0738fffbefb72e4319
def v874 : W := 0xffffffff0e0738fffbefb72c0739
def v875 : W := 0xffffffff1e0000fffbefb6000000
def v876 : W := 0xffffffff0e0738fffbefb72e4731
def v877 : W := 0xffffffff1e00fffffbefb72a4019
def v878 : W := 0xffffffff1e00fffffbefb61c1215
def v879 : W := 0xffffffff1e3f00fffbefb7365300
def v880 : W := 0xffffffff1e07fffffbefb60c0631
def v881 : W := 0xffffffff1e3f38fffbefb61c1631
def v882 : W := 0xffffffff1e3f07fffbefb61c1215
def v883 : W := 0xffffffff1fc700fffbefb736d300
def v884 : W := 0xffffffff1fc0fffffbefb60b4013
def v885 : W := 0xffffffff1fc03ffffbefb72b401b
def v886 : W := 0xffffffff1fff00fffbefb616d200
def v887 : W := 0xffffe001ffff38eddf240176db08
def v888 : W := 0xffff0001ffff00eddf240376db00
def v889 : W := 0xffffffffffc700fffbefb7264300
def v890 : W := 0xffffffffffc007fffbefb72b4013
def v891 : W := 0xffffffffffc000fffbefb736d200
def v892 : W := 0xffffffffffc038fffbefb72a4019
def v893 : W := 0xffff0001ffff00eddf022576db00
def v894 : W := 0xffff0001ffff00eddf022176db04
def v895 : W := 0xffff0001ffff00eddf240176db08
def v896 : W := 0xffff0001ffff00eddf022576db04
def v897 : W := 0xffff0381ffff07eddf022176db04
def v898 : W := 0xffff000fffff00eddf000b76db00
def v899 : W := 0xffff000fffff00eddf000776db00
def v900 : W := 0xffff0001ffff00eddf240376db08
def v901 : W := 0xffff000fffff00eddf000d76db00
def v902 : W := 0xffff0381ffffc7eddf000176db00
def v903 : W := 0xfff8ff81ffffffd6807d81ab405b
def v904 : W := 0xff80ff8fffc0ffd6807d87ab405b
def v905 : W := 0xff80ff81ffc0ffd6897d81ab415b
def v906 : W := 0xffffe001fffff8eddf000176db00
def v907 : W := 0xff80ff81ffc0ffd6897d83ab415b
def v908 : W := 0xff80ff81ffc0ffd6897d83ab405b
def v909 : W := 0xff80ff8fffc0ffd6807d8dab405b
def v910 : W := 0xff80ff8fffc0ffd6807d8bab405b
def v911 : W := 0xffb8ff81ffc7ffd6897d81ab415b
def v912 : W := 0xc07ffc7fe1fff8c02db45be2ede8
def v913 : W := 0xc07ffc7fe03ff8c4adb45be26de8
def v914 : W := 0xc07ffc7fe03ff8c4adb45be02de8
def v915 : W := 0xc07ffc7ffffff8c02db45be26de8
def v916 : W := 0xc07ffc7fe1fff8c02db45be36dea
def v917 : W := 0xc3fffc7fe1fff8c4adb45be26de8
def v918 : W := 0xffffffffe00000fffbefb7200000
def v919 : W := 0xbc78e3f11e3fff3972c2f01cb6b5
def v920 : W := 0xfc7ffc7ffe3ff8c02db45be02de8
def v921 : W := 0xe3fffc7ff1fff8c02db45be02de8
def v922 : W := 0xe07ffffff03fffc02db45be02de8
def v923 : W := 0xff80fc01ffc0f8c4803401a24048
def v924 : W := 0xfffffc7fe03ff8c4adb45be02de8
def v925 : W := 0xbc78e3ff1e3fff3870c2f61c36b5
def v926 : W := 0xbc78e3f11e3fff3972c2f41cb6b5
def v927 : W := 0xbc78e3f11e3fff3972c2f41c36b5
def v928 : W := 0xbc78e3ff1e3fff3870c2fc1c36b5
def v929 : W := 0xbc78e3ff1e3fff3870c2fa1c36b5
def v930 : W := 0xbff8e3f11fffff3972c2f01cb6b5
def v931 : W := 0xfff8e3f1ffffff3870c2f01c36b5
def v932 : W := 0x63c71ffef1ffc723461b6cd5bee6
def v933 : W := 0x63c71ffef1f8c72b561b6cd5bac6
def v934 : W := 0x63c71ffef1f8c72b561b6cd1b8c6
def v935 : W := 0x63c71ffef1ffc723461b6cd5bbc6
def v936 : W := 0x63ff1ffef1ffc72b561b6cd5bac6
def v937 : W := 0x63c71fffffffc723461b6cd5bac6
def v938 : W := 0x7fc71ffefff8c72b561b6cd5bac6
def v939 : W := 0xffb8ff81ffc0ffdeb9fd93ab405b
def v940 : W := 0xdc7ffc7fee3ff8d4adf4dbea6df9
def v941 : W := 0xffb8ff81ffc7ffd6a9fd93ab457b
def v942 : W := 0x9c38e0010e0738dcb9e4932e4731
def v943 : W := 0x9c38e0010e0038d4a9e4932a4019
def v944 : W := 0x9c38e0010e0738dcb9e4932e4319
def v945 : W := 0x9c38e0010e0738dcb9e4932a4539
def v946 : W := 0x9c38e0010e0738dcb9e4932e4639
def v947 : W := 0xe3c7fffff1f8ff23461b6cd1b8c6
def v948 : W := 0x9c38e0010e0738dcb9e4932e4739
def v949 : W := 0xbc7803f11e3fc728500260143284
def v950 : W := 0xffff1ffef1f8c72b561b6cd1b8c6
def v951 : W := 0xffc71ffffff8c723461b6cd1b8c6
def v952 : W := 0xe3ff1ffff1ffc723461b6cd1b8c6
def v953 : W := 0xdc7ffc7fee3ff8c4adb45be26de8
def v954 : W := 0xc3fffc7e000000c6a9ad12000000
def v955 : W := 0x3f00000000401436a4
def v956 : W := 0xc4802401224008
def v957 : W := 0x21420224109004
def v958 : W := 0x0
def v959 : W := 0x29520224000000
def v960 : W := 0x29520000149200
def v961 : W := 0x28500220141204
def v962 : W := 0xc0092403200108
def v963 : W := 0xc4892402000000
def v964 : W := 0xc4890001224100
def v965 : W := 0xff0000100089005b
def v966 : W := 0xff000000400824b5
def v967 : W := 0x3f0000040000549b00
def v968 : W := 0x1fc0000000000016d200
def v969 : W := 0x1fc007000000000b4013
def v970 : W := 0xe1c0000004000162c900
def v971 : W := 0xe1c00000001001a3404a
def v972 : W := 0x10e070000000001264300
def v973 : W := 0x11e3f0000000000141200
def v974 : W := 0x11e00ff00000000080011
def v975 : W := 0x10e0738000000000c0631
def v976 : W := 0x1ffc00000000001224000
def v977 : W := 0x1ffffff000400417effb5
def v978 : W := 0x1ffffff00001041bf76ff
def v979 : W := 0x1ffffff00041001ffdb5b
def v980 : W := 0x3f00000c700000260002084
def v981 : W := 0x7e00000000208236000000
def v982 : W := 0x7e0000000020805a0024a0
def v983 : W := 0x7e0000000000026c002084
def v984 : W := 0x380000007100042a0080015
def v985 : W := 0x38000000702000b24010006
def v986 : W := 0x38000000012004ba4000000
def v987 : W := 0x38000000712004980090013
def v988 : W := 0x1f800000c702001900810042
def v989 : W := 0x1c0e0000000200190c810042
def v990 : W := 0x1c0e0000000000340a800048
def v991 : W := 0x1c7e0000c0000010488020c0
def v992 : W := 0x1c0e00000002002d06000000
def v993 : W := 0xe0000000001020e492000000
def v994 : W := 0xe3800000ff10004080080011
def v995 : W := 0xe0000000381020c090080431
def v996 : W := 0xe00000003810006480080019
def v997 : W := 0xe0000000380020a412000428
def v998 : W := 0xe0700000f8002080500024a0
def v999 : W := 0xe3f00000001020c2b0000000
def v1000 : W := 0xfc000000f800003400800048
def v1001 : W := 0xe3f11e3fff1020c2f01c36b5
def v1002 : W := 0xff8000000012006d80000000
def v1003 : W := 0xff81ffc0ff12007d81ab405b
def v1004 : W := 0x7000e0000000106000c408800
def v1005 : W := 0xfffe0000ff12007fec8920df
def v1006 : W := 0xfffe0000ff0220bf7e8124ee
def v1007 : W := 0xfffe0000f81220fffe8024e8
def v1008 : W := 0xfffe0000c71220fffe8120c6
def v1009 : W := 0xfffe0000ff1020f6fa8824fd
def v1010 : W := 0xfffe0000ff1220eff60824b5
def v1011 : W := 0xfffe0000ff1220ffb689005b
def v1012 : W := 0x7000e000000000d000a400900
def v1013 : W := 0x47007e00380000040048402880
def v1014 : W := 0x40007000380020400260103084
def v1015 : W := 0x38000000070000298012000520
def v1016 : W := 0x38000000000008398012000000
def v1017 : W := 0x7000e000000010b0006000000
def v1018 : W := 0x38000000070008308010040620
def v1019 : W := 0x38000000070008190000040300
def v1020 : W := 0x47000000380021460000509800
def v1021 : W := 0x4000700038c000000040002080
def v1022 : W := 0x780000003f0028500000141200
def v1023 : W := 0x471ffe0038c723461b6cd1b8c6
def v1024 : W := 0x780070003f00002080500024a0
def v1025 : W := 0x78007000000028708230000000
def v1026 : W := 0x7800711e3fff287082701c36b5
def v1027 : W := 0x7f0000003f00000d0000400900
def v1028 : W := 0x7f0000000000295b0000000000
def v1029 : W := 0x78e3f0003fff3870c2f01c36b5
def v1030 : W := 0x7f0001ffff00295f000176db00
def v1031 : W := 0x7f007e003800297f827e50b884
def v1032 : W := 0x7f007e003f00287d827a543fa4
def v1033 : W := 0x7f007e003f00216f827e50bda4
def v1034 : W := 0x7f007e003f00295f026c54bb84
def v1035 : W := 0x7f007e003f00297f827e402da0
def v1036 : W := 0x7f007e003f00297b82761436a4
def v1037 : W := 0x7f007e003f00297f8236549b00
def v1038 : W := 0x7f007e003f00297f805a54bfa0
def v1039 : W := 0x2000038010000720400220101004
def v1040 : W := 0x380000001c00006800900034002
def v1041 : W := 0x380000000000007820904000000
def v1042 : W := 0x380000001c0000582000002c000
def v1043 : W := 0x380000001c00003020904018002
def v1044 : W := 0x1c0000000e0000148040800a4011
def v1045 : W := 0x1c0000000e00000c900000064200
def v1046 : W := 0x1c0000000000001c904080000000
def v1047 : W := 0x1c0000000e0000181040800c0211
def v1048 : W := 0x2040000010380020400000101000
def v1049 : W := 0x200003801000c700000000000000
def v1050 : W := 0x2040e3f01038ff3060c2f01834b5
def v1051 : W := 0x20401ffe1038c722401b6c9130c6
def v1052 : W := 0x204003f11e3fff204002601c36b5
def v1053 : W := 0x2380000011c00021420000109000
def v1054 : W := 0x207803f0103fc7287082701436a4
def v1055 : W := 0x204703fe1038c72146026c50b884
def v1056 : W := 0x2380038011c00702000900010002
def v1057 : W := 0x3c000380000000385042a0000000
def v1058 : W := 0x23c703fe11f80723460b6c51b886
def v1059 : W := 0x23c003f011f8c723420b6411b086
def v1060 : W := 0x23801ffe11c0c723421b6c91b0c6
def v1061 : W := 0x3c0000001e000028500000141200
def v1062 : W := 0x3c0003801e000710004080080011
def v1063 : W := 0x3f80038000000016804980000000
def v1064 : W := 0x3f8000000000002dd20000000000
def v1065 : W := 0x3c4003f01e38c7385042e01c3295
def v1066 : W := 0x3c00e3f01e00ff3870c2f01c36b5
def v1067 : W := 0x3c7803f01e3f073870c2f01c36b5
def v1068 : W := 0x3f8000001fc00004800000024000
def v1069 : W := 0x3f8003801fc00737c24ba41bd017
def v1070 : W := 0x3f8003801fc0072fd20b2417d206
def v1071 : W := 0x3fff03fe0000003ffbcbb6000000
def v1072 : W := 0x3f80fffe0000003ff2efb6000000
def v1073 : W := 0x3f80ff801fc0ff16807d808b405b
def v1074 : W := 0x3fff00001fff002ddf000056db00
def v1075 : W := 0x40070000e00000c00d0001600900
def v1076 : W := 0x40001c00e000c000001000800040
def v1077 : W := 0x40001c00e00000c0003401a00048
def v1078 : W := 0x40071c0ee0000000041008c00840
def v1079 : W := 0x40470000e0380000040000400800
def v1080 : W := 0x4007fc7ee000f8c02db45be02de8
def v1081 : W := 0x43870000000000c58b0000000000
def v1082 : W := 0x43801c00e1c00002001900810042
def v1083 : W := 0x4047fc7ee038f80024b45ac02ce8
def v1084 : W := 0x40471c7ee038c0c00d344be029c8
def v1085 : W := 0x40471c7ee038c02146126cd0b8c4
def v1086 : W := 0x40471ffee038c702041b6cc128c6
def v1087 : W := 0x43800000e1c000c4800001224000
def v1088 : W := 0x407f1c7ee03fc0002d905ac02de0
def v1089 : W := 0x407f1c7ee03f00c02db45be02de8
def v1090 : W := 0x43801c00000000c6802d00000000
def v1091 : W := 0x43801c01ffc0ffc6803d01ab405b
def v1092 : W := 0x4380ff80e1c0ffd6807d81ab405b
def v1093 : W := 0x43870000e1c00001060000408800
def v1094 : W := 0x43870001ffff00c58f000176db00
def v1095 : W := 0x43871c0ee1c000c30f3d0fe1894a
def v1096 : W := 0x43871c0ee1c000c58f340be2c948
def v1097 : W := 0x43871c0ee1c000c78f190de3c942
def v1098 : W := 0x43871c0ee1c000c7863d0de3c84a
def v1099 : W := 0x43871c0ee1c000c78b3d07a3404a
def v1100 : W := 0x43871c0ee1c000c78f3d0ec18842
def v1101 : W := 0x43871c0ee1c000c78f2d0762c900
def v1102 : W := 0x60471ffef038c720441268d038c4
def v1103 : W := 0x43c71c7ee1f8c00306194cc1a8c2
def v1104 : W := 0x43c71c7ee1f80023461b6cd1b8c6
def v1105 : W := 0x43ff0000e1ff00eddf000176db00
def v1106 : W := 0x63800000f1c00000000000000000
def v1107 : W := 0x43871c0ee00000c78f3d0fe00948
def v1108 : W := 0x6380ff80f1c0ff12007d8089005b
def v1109 : W := 0x63801f81ffc0ff02001901ab405b
def v1110 : W := 0x63801f80f1c0c7c6803d01a3404a
def v1111 : W := 0x63c7007ef1f8002146026c50b884
def v1112 : W := 0x63c70000f1f800e5cf000172d900
def v1113 : W := 0x63c70001ffff002146000176db00
def v1114 : W := 0x63c71c0ef1f8002346190cd19842
def v1115 : W := 0x63c71c7ef1f8c021461048d0b8c0
def v1116 : W := 0x63c71ffef1f8c7e7cf1b6df3f9c6
def v1117 : W := 0x63c71ffef1f8c7e7c63f6df3f8ce
def v1118 : W := 0x63c71ffef1f8c7e34f3f6ff1b9ce
def v1119 : W := 0x63c7fffef1f8ff33467fecd9b8df
def v1120 : W := 0x63ff0000f1ff00295f0000549b00
def v1121 : W := 0x7f871f8e000000ffdb6fa6000000
def v1122 : W := 0x7f801f80ffc0c7168059808b4053
def v1123 : W := 0x7f801f80ffc007d6807d81ab405b
def v1124 : W := 0x7f870000ffc000eddf000176db00
def v1125 : W := 0x7fc70000fff8002dd6000056da00
def v1126 : W := 0x80380001000700c0090001200100
def v1127 : W := 0x7fc71ffefff8c737c65becdbf8d7
def v1128 : W := 0x7fc71ffefff8c72fd61b6cd7fac6
def v1129 : W := 0x8000e0010000f800000000000000
def v1130 : W := 0x8000e001000038c0002401200008
def v1131 : W := 0x8038e00100073800208010000420
def v1132 : W := 0x80780001003f0000000000000000
def v1133 : W := 0x8038fc7f0007f8c029b45ba025e8
def v1134 : W := 0x8078e071003ff8287082701436a4
def v1135 : W := 0x8078e0711e3fff002080501c36b5
def v1136 : W := 0x8078e3f1003fff1020c2f00824b5
def v1137 : W := 0x9c00e0010e003810004080080011
def v1138 : W := 0x9c0000010e0000c4800001224000
def v1139 : W := 0x9c00e000000000d4806480000000
def v1140 : W := 0x9c3800010e070008100000040200
def v1141 : W := 0x9c380000000000cc990000000000
def v1142 : W := 0x9c38e0000000001830c090000000
def v1143 : W := 0x9c38e0010e0738ccb9a413264728
def v1144 : W := 0x9c38e0010e0738d839e4932c0739
def v1145 : W := 0x9c7f00010e3f00eddf000176db00
def v1146 : W := 0x9c38fffe000000deb9efb6000000
def v1147 : W := 0x9c38e3f10e07ff1830c2f00c26b5
def v1148 : W := 0x9c78e0710e3ff81830c0d00c26b1
def v1149 : W := 0x9c78e0710e3f383870c2f01c36b5
def v1150 : W := 0xbc0000011e000000000000000000
def v1151 : W := 0xa078e3f1103fff206082701034a4
def v1152 : W := 0x9c7fe07e000000fdfbe6b6000000
def v1153 : W := 0xbc00e38000000010004080000000
def v1154 : W := 0xbc00e3811e00ff385042a01c1215
def v1155 : W := 0xbc00e3811e00ffd48064812a4019
def v1156 : W := 0xbc40e3f11e38ff304042e0183095
def v1157 : W := 0xbc00ff811e00ff12007d8089005b
def v1158 : W := 0xbc00e3f11e00ff1020c2f00824b5
def v1159 : W := 0xbc38e3811e07ff1830c0900c0631
def v1160 : W := 0xbc38e3811e073f3870c2b01c1635
def v1161 : W := 0xbc78000000000028500000000000
def v1162 : W := 0xbc7803811e3f07385042a01c1215
def v1163 : W := 0xbc7800711e3f00287082701436a4
def v1164 : W := 0xbc78e3f00000ff3870c2f00824b5
def v1165 : W := 0xbc78e0711e3ff8287080501436a0
def v1166 : W := 0xbc78e3f0000000fcf9e6b2000000
def v1167 : W := 0xbc78e3f01038c73870c2f0103084
def v1168 : W := 0xbc78e3f0003f003870c2f01436a4
def v1169 : W := 0xbf80e3811fc0ff168049800b4013
def v1170 : W := 0xbc78fffe0000003a70efb6000000
def v1171 : W := 0xbc78e3f11e3ffffcf0e6f13e76bd
def v1172 : W := 0xbc78e3f11e3ffff879e6f33c37bd
def v1173 : W := 0xbc78e3f11e3ffffcf9e6f21c36b5
def v1174 : W := 0xbc78e3f11e3ffffcf9c2f13e77b5
def v1175 : W := 0xbc78e3f1ffffff3874c2f17effb5
def v1176 : W := 0xbc78e3f1ffffff3870d2f1bf76ff
def v1177 : W := 0xbc7fe3fe000000397bc2b6000000
def v1178 : W := 0xbc78ffff1e3fff3a70eff61c36b5
def v1179 : W := 0xbc78ffff1e3fff3870f6fa9c36fd
def v1180 : W := 0xbc7f00011e3f00295f0000549b00
def v1181 : W := 0xbc7fe3ff1e3fff397bc2f61c36b5
def v1182 : W := 0xbc7fe3ff1e3fff387dc2fa5c3fb5
def v1183 : W := 0xbf80e3811fc03fd6806d812b401b
def v1184 : W := 0xbff800011fff002dd2000016d200
def v1185 : W := 0xbfb8e380000000fffbefb6000000
def v1186 : W := 0xbfb800011fc700eddb000136d300
def v1187 : W := 0xbff8e3f00000003ff2cbb4000000
def v1188 : W := 0xc0000001e00000c0000001200000
def v1189 : W := 0xbff8e3f11fffff3ef0cbf01f76b7
def v1190 : W := 0xbff8e3f11fffff3df2c2f01ef6b5
def v1191 : W := 0xc000fc7fe000f8c020b45ba024e8
def v1192 : W := 0xc000fc01ffc0ffc0003401ab405b
def v1193 : W := 0xc000ff81e000ffd2007d81a9005b
def v1194 : W := 0xc047fc7fe038f8c0043449e028c8
def v1195 : W := 0xc03ffc0fe00738c02db41be00d68
def v1196 : W := 0xc038fc01e007f8c029b413a00568
def v1197 : W := 0xc07f007fe03f00c02d805b602da0
def v1198 : W := 0xc07f0001e03f00e95f0001749b00
def v1199 : W := 0xc07f0001ffff00c00d000176db00
def v1200 : W := 0xc07f1c7fe03fc0c00d1049e029c0
def v1201 : W := 0xc07f1c0fe03f00c00d340be00948
def v1202 : W := 0xc007fc0fe000f8c00d340be00948
def v1203 : W := 0x9c00ff810e00ffd6807d81ab405b
def v1204 : W := 0xc07ffc7fe03ff8e16fb67ff0bdec
def v1205 : W := 0xc07ffc7fe03ff8e97fb45bf4bfe8
def v1206 : W := 0xc07ffc7fe03ff8e87db67bf43fec
def v1207 : W := 0xc07fffffe03fffd02df6fbe82dfd
def v1208 : W := 0xc3ff0001e1ff00c58f000162c900
def v1209 : W := 0xc380fc01e1c0f8c6803d01a3404a
def v1210 : W := 0xdc7ffc7fee3ff8d83df4dbec2ff9
def v1211 : W := 0xdc7f0001ee3f00cc9d0001664b00
def v1212 : W := 0xdc00fc01ee00f8d4807481aa4059
def v1213 : W := 0xdc7ffc7fee3ff8ccbdb45be66fe8
def v1214 : W := 0xe380ff81f1c0ffc2003d01a1004a
def v1215 : W := 0xdfbffc0e000000dfbbed96000000
def v1216 : W := 0xdfbf0001efc700cd9f000166cb00
def v1217 : W := 0xdf80fc01efc038d6807d81ab405b
def v1218 : W := 0xe07ffffff03fffe06db67bf03dec
def v1219 : W := 0xe3ff1ffff1ffc7e34f1b6df1b9c6
def v1220 : W := 0xe3ff0001f1ff00e14f0001709900
def v1221 : W := 0xe3c7fffff1f8ffe3463f6df1b8ce
def v1222 : W := 0xe3fffc7ff1fff8e16fb45bf0bde8
def v1223 : W := 0xfc7fe3f1fe3ffff87dc2f17c3fb5
def v1224 : W := 0xfc78fff1fe3ffff870f6f1bc36fd
def v1225 : W := 0xfc00ff81fe00ffd0007481a80059
def v1226 : W := 0xfc7f0001fe3f00e85d0001741b00
def v1227 : W := 0xfc7ffc7ffe3ff8e87db45bf43fe8
def v1228 : W := 0xff80ff800000ffd6807d8089005b
def v1229 : W := 0xff801f81ffc0c7c6801901a34042
def v1230 : W := 0xff801c01ffc000c6803d01a3404a
def v1231 : W := 0xff80e001ffc038d48064812a4019
def v1232 : W := 0xff80ff80000000ffd26fa4000000
def v1233 : W := 0xff80ff81e000f8d6807d81a00048
def v1234 : W := 0xff80ff80e1c000d6807d81a3404a
def v1235 : W := 0xff80ff81ffc0ffffd27d81bfd25b
def v1236 : W := 0xff80ff81ffc0fffed07fa1bf525f
def v1237 : W := 0xff80ff81ffc0fff7c27fa5bbd05f
def v1238 : W := 0xff80ff81ffc0ffffd27fa5ab405b
def v1239 : W := 0xff80ff81ffffffd6847d81ffdb5b
def v1240 : W := 0xff80ff81ffffffd6807dc1bf76ff
def v1241 : W := 0xffb8ff80000000deb9ed92000000
def v1242 : W := 0xff87ff8e000000d78b6d86000000
def v1243 : W := 0xff80ffffffc0ffd6a0ffb7ab405b
def v1244 : W := 0xff80ffffffc0ffd6807fedab60df
def v1245 : W := 0xff870001ffc000c58f000162c900
def v1246 : W := 0xff87ff8fffc0ffd78b7d87ab405b
def v1247 : W := 0xff87ff8fffc0ffd7867d8debc85b
def v1248 : W := 0xffb80001ffc700cc990001264300
def v1249 : W := 0xffc0fff1fff8fff6c07fe1bb70df
def v1250 : W := 0xffb8ff81ffc7ffde997d81af435b
def v1251 : W := 0xffb8ff81ffc7ffdeb0fd91af467b
def v1252 : W := 0xffc7ff81fff8fff7c67d81fbd85b
def v1253 : W := 0xffc71ffffff8c7e7c61b6df3f8c6
def v1254 : W := 0xffc70001fff800e5c6000172d800
def v1255 : W := 0xfff8fff1ffc0fffef0ffb1ab405b
def v1256 : W := 0xfff8fff11e3ffffef0eff01c36b5
def v1257 : W := 0xfff8fff0000000fef0efb0000000
def v1258 : W := 0xff80fffe000000d6a0efb6000000
def v1259 : W := 0xff800000000000c4800000000000
def v1260 : W := 0xffff007fffff00eddf026d76fb84
def v1261 : W := 0xffff0000e1c000eddf000162c900
def v1262 : W := 0xffff0000003f00eddf0000549b00
def v1263 : W := 0xffff0000f1f800eddf0000509800
def v1264 : W := 0xffff0001e03f00eddf0001600900
def v1265 : W := 0xffff0001ffffffeddf1001ffdb5b
def v1266 : W := 0xffff0001ffffffeddf00417effb5
def v1267 : W := 0xffff007e000000edfb8236000000
def v1268 : W := 0xffff1c0fffff00eddf340bf6db48
def v1269 : W := 0xffff0381ffff07fddf42a17edb15
def v1270 : W := 0xffff0380000000ffdb4ba4000000
def v1271 : W := 0xffff007fffff00edff823776db00
def v1272 : W := 0xffff007fffff00edff805b76ffa0
def v1273 : W := 0xffff0381ffff07efdf0b2577db06
def v1274 : W := 0xffff0381ffff00ffdf4ba576db00
def v1275 : W := 0xffff03f1ffffc7eddf026176fb84
def v1276 : W := 0xffff0381ffff07ffdf49817fdb13
def v1277 : W := 0xffff1c0e000000efdb2d06000000
def v1278 : W := 0xffff1c7fffffc0eddf1049f6fbc0
def v1279 : W := 0xffff1c0fffff00efdf2d0776db00
def v1280 : W := 0xffff1c0fffff00efdf190df7db42
def v1281 : W := 0xffff1f81ffffc7efdf1901f7db42
def v1282 : W := 0xffffe3f1ffff00fdffc2b176db00
def v1283 : W := 0xffffe001ffff38fdffc0917edf31
def v1284 : W := 0xffffe001ffff00fdffe49376db00
def v1285 : W := 0xffffe000000000fdfbe492000000
def v1286 : W := 0xffffe001ffff38fddf64817edb19
def v1287 : W := 0xffffe001ffff38edffa41376df28
def v1288 : W := 0xffffe3f0000000fdfbc2b0000000
def v1289 : W := 0xffffe071fffff8edff805176ffa0
def v1290 : W := 0xffffe3f11e3ffffdfbc2f01c36b5
def v1291 : W := 0xfffffc01fffff8eddf3401f6db48
def v1292 : W := 0xfffffff1fffffffffffff1ffffff
def v1293 : W := 0xffffff81ffff00ffdf6d8176db00
def v1294 : W := 0xffffff81ffc0ffffdb7d81ab405b
def v1295 : W := 0xffffff80000000ffdb6d80000000
def v1296 : W := 0xfffffffe0000f8fffbfffe8024e8
def v1297 : W := 0xfffffffe0000c7fffbfffe8120c6
def v1298 : W := 0xfffffffe003800ffffeffe50b884
def v1299 : W := 0xfffffffe0000fffffbffb689005b
def v1300 : W := 0xfffffffe0000fffffbeff60824b5
def v1301 : W := 0xfffffffe003f00fffbeff61436a4
def v1302 : W := 0xfffffffee1c000ffffffbec18842
def v1303 : W := 0xfffffffe1038c7fffbeff6103084
def v1304 : W := 0xfffffffe003f00ffffeffe402da0
def v1305 : W := 0xfffffffee1c000fffbffb7a3404a
def v1306 : W := 0xfffffffee038c0fffffffec028c0
def v1307 : W := 0xfffffffee00000ffffffbfe00948
def v1308 : W := 0xfffffffee1c000ffffefb762c900
def v1309 : W := 0xfffffffef1f800ffffefb6509800
def v1310 : W := 0xffffffffe000f8fffbffb7a00048
def v1311 : W := 0xffffffffe03f00ffffefb7600900
def v1312 : W := 0xfffffffffe3ffffffffffffc3ffd
def v1313 : W := 0xfffffffff1fffffffffffff1bdee
def v1314 : W := 0xffffffffffffc7fffffffff7fbc6
def v1315 : W := 0xfffffffffff8fffffffffffbf8df
def v1316 : W := 0xfffffffffffff8fffffffff6ffe8
def v1317 : W := 0xfffffffffffffff7effffffbfdff
def v1318 : W := 0xffffffffffffffefffbf7ff7ffee
def v1319 : W := 0xfffffffffffffffb7ffffffdbfff
def v1320 : W := 0xffffffffffffffffffeff77effb5
def v1321 : W := 0xfffffffffffffffff6fffdfffeff
def v1322 : W := 0xffffffffffffffffdf7fedfffbdf
def v1323 : W := 0xfffffffffffffffefdfffbff7fff
def v1324 : W := 0xffffffffffffffffffdbfdfffff7
def v1325 : W := 0xfffffffffffffffffbfff7bf76ff
def v1326 : W := 0xfffffffffffffffffffffeddbef7
def v1327 : W := 0xffffffffffffffffffffb7ffdb5b
def v1328 : W := 0xfffffffffffffffffffddbfffffb
def v1329 : W := 0xffffffffffffffffffffffeb6dfb
def v1330 : W := 0xfffffffffffffffdfff6fbfefffd
def v1331 : W := 0xfffffffe003f00ffffefb6549b00

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_2 : BinaryTree (List W) := (.node [v2,v6,v7] (.node [v0,v8,v9] .nil .nil) .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_2 : everyKey (rowOK 1 tree_1) tree_2 = true := by decide +kernel
theorem closed_2 : Closed 2 tree_2 := closed_next 1 (by decide) tree_2 tree_1 closed_1 ok_tree_2
def tree_3 : BinaryTree (List W) := (.node [v0,v8,v10,v11] (.node [v0,v8,v12,v13] (.node [v14,v15,v2,v6] .nil .nil) (.node [v0,v8,v2,v16] .nil .nil)) (.node [v2,v6,v17,v18] (.node [v0,v2,v6,v19] .nil .nil) .nil))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4lll : BinaryTree (List W) := (.node [v20,v2,v21,v3,v4] (.node [v20,v0,v22,v3,v4] (.node [v20,v23,v0,v1,v4] (.node [v20,v24,v0,v1,v2] (.node [v25,v26,v1,v3,v4] .nil .nil) (.node [v20,v27,v0,v1,v3] .nil .nil)) (.node [v20,v28,v0,v2,v4] (.node [v20,v29,v0,v2,v3] .nil .nil) .nil)) (.node [v20,v30,v1,v2,v3] (.node [v20,v0,v15,v2,v6] (.node [v20,v0,v31,v2,v32] .nil .nil) (.node [v20,v0,v8,v2,v13] .nil .nil)) (.node [v20,v26,v1,v3,v4] (.node [v20,v33,v1,v2,v4] .nil .nil) .nil))) (.node [v34,v0,v31,v2,v32] (.node [v34,v29,v0,v2,v3] (.node [v34,v27,v0,v1,v3] (.node [v34,v24,v0,v1,v2] .nil .nil) (.node [v34,v23,v0,v1,v4] .nil .nil)) (.node [v34,v0,v22,v3,v4] (.node [v34,v28,v0,v2,v4] .nil .nil) .nil)) (.node [v34,v33,v1,v2,v4] (.node [v34,v0,v8,v2,v13] (.node [v34,v0,v15,v2,v6] .nil .nil) (.node [v34,v30,v1,v2,v3] .nil .nil)) (.node [v34,v2,v21,v3,v4] (.node [v34,v26,v1,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := (.node [v35,v36,v1,v2,v4] (.node [v37,v28,v0,v2,v5] (.node [v38,v27,v0,v1,v3] (.node [v39,v33,v1,v2,v4] (.node [v40,v0,v22,v3,v4] .nil .nil) (.node [v41,v30,v1,v2,v3] .nil .nil)) (.node [v42,v23,v0,v1,v4] (.node [v43,v2,v21,v3,v4] .nil .nil) .nil)) (.node [v44,v0,v31,v2,v32] (.node [v45,v23,v0,v1,v5] (.node [v46,v2,v21,v3,v5] .nil .nil) (.node [v47,v0,v1,v2,v3] .nil .nil)) (.node [v48,v2,v21,v4,v5] (.node [v49,v29,v0,v2,v5] .nil .nil) .nil))) (.node [v24,v50,v0,v1,v2] (.node [v51,v24,v0,v1,v5] (.node [v35,v52,v1,v2,v4] (.node [v35,v0,v1,v2,v4] .nil .nil) (.node [v53,v0,v15,v2,v6] .nil .nil)) (.node [v51,v0,v8,v13,v5] (.node [v51,v54,v1,v3,v4] .nil .nil) .nil)) (.node [v24,v0,v1,v55,v2] (.node [v24,v56,v0,v1,v2] (.node [v24,v57,v0,v2,v5] .nil .nil) (.node [v24,v0,v8,v2,v5] .nil .nil)) (.node [v24,v0,v1,v2,v11] (.node [v24,v0,v1,v2,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v58,v26,v1,v3,v4] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrl : BinaryTree (List W) := (.node [v59,v0,v1,v2,v3] (.node [v60,v0,v1,v3,v4] (.node [v61,v62,v1,v3,v4] (.node [v63,v64,v65,v4,v5] (.node [v50,v0,v8,v2,v13] .nil .nil) (.node [v63,v64,v3,v66,v5] .nil .nil)) (.node [v67,v21,v3,v4,v5] (.node [v68,v69,v0,v3,v4] .nil .nil) .nil)) (.node [v27,v0,v1,v3,v70] (.node [v27,v0,v1,v55,v3] (.node [v27,v56,v0,v1,v3] .nil .nil) (.node [v27,v0,v1,v71,v3] .nil .nil)) (.node [v27,v0,v1,v3,v72] (.node [v27,v0,v1,v3,v5] .nil .nil) .nil))) (.node [v23,v0,v1,v73,v5] (.node [v23,v0,v74,v4,v5] (.node [v23,v56,v0,v1,v4] (.node [v23,v75,v0,v4,v5] .nil .nil) (.node [v23,v76,v1,v4,v5] .nil .nil)) (.node [v23,v0,v1,v77,v4] (.node [v23,v0,v1,v55,v4] .nil .nil) .nil)) (.node [v23,v78,v1,v4,v5] (.node [v23,v0,v1,v4,v5] (.node [v23,v0,v1,v4,v79] .nil .nil) (.node [v23,v0,v1,v4,v80] .nil .nil)) (.node [v81,v26,v1,v3,v4] (.node [v82,v0,v1,v2,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := (.node [v29,v2,v3,v17,v5] (.node [v83,v1,v84,v3,v4] (.node [v85,v0,v8,v2,v13] (.node [v69,v0,v86,v3,v4] (.node [v87,v1,v88,v3,v4] .nil .nil) (.node [v69,v0,v2,v3,v4] .nil .nil)) (.node [v83,v15,v2,v6,v5] (.node [v83,v29,v2,v3,v5] .nil .nil) .nil)) (.node [v29,v0,v2,v6,v5] (.node [v29,v56,v0,v2,v3] (.node [v29,v89,v0,v2,v3] .nil .nil) (.node [v29,v0,v55,v2,v3] .nil .nil)) (.node [v29,v0,v2,v3,v18] (.node [v29,v0,v2,v3,v5] .nil .nil) .nil))) (.node [v28,v0,v2,v4,v90] (.node [v28,v0,v55,v2,v4] (.node [v28,v91,v0,v2,v4] (.node [v89,v0,v15,v2,v6] .nil .nil) (.node [v28,v56,v0,v2,v4] .nil .nil)) (.node [v28,v0,v2,v4,v5] (.node [v28,v0,v2,v32,v5] .nil .nil) .nil)) (.node [v92,v1,v2,v93,v4] (.node [v94,v26,v1,v3,v4] (.node [v91,v0,v31,v2,v32] .nil .nil) (.node [v92,v1,v2,v95,v4] .nil .nil)) (.node [v56,v0,v31,v2,v32] (.node [v56,v0,v22,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v87,v96,v1,v3,v4] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v24,v0,v1,v10,v5] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rll : BinaryTree (List W) := (.node [v14,v1,v2,v6,v4] (.node [v97,v1,v98,v3,v4] (.node [v56,v26,v1,v3,v4] (.node [v56,v30,v1,v2,v3] (.node [v56,v0,v8,v2,v13] .nil .nil) (.node [v56,v33,v1,v2,v4] .nil .nil)) (.node [v99,v2,v21,v3,v4] (.node [v56,v2,v21,v3,v4] .nil .nil) .nil)) (.node [v100,v1,v2,v3,v4] (.node [v97,v1,v2,v65,v4] (.node [v97,v1,v64,v3,v4] .nil .nil) (.node [v97,v1,v2,v3,v66] .nil .nil)) (.node [v101,v1,v86,v3,v4] (.node [v54,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v76,v1,v102,v73,v5] (.node [v36,v1,v2,v103,v4] (.node [v36,v1,v104,v3,v4] (.node [v14,v1,v2,v3,v4] .nil .nil) (.node [v36,v1,v86,v3,v4] .nil .nil)) (.node [v76,v74,v102,v4,v5] (.node [v36,v1,v2,v105,v4] .nil .nil) .nil)) (.node [v0,v22,v106,v3,v4] (.node [v0,v22,v55,v3,v4] (.node [v76,v1,v98,v3,v4] .nil .nil) (.node [v0,v22,v107,v3,v4] .nil .nil)) (.node [v0,v22,v3,v4,v108] (.node [v0,v22,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := (.node [v0,v15,v2,v109,v5] (.node [v0,v31,v2,v110,v5] (.node [v0,v111,v1,v2,v4] (.node [v0,v112,v113,v3,v4] (.node [v0,v112,v114,v3,v4] .nil .nil) (.node [v0,v115,v1,v2,v3] .nil .nil)) (.node [v0,v31,v55,v2,v32] (.node [v0,v116,v1,v3,v4] .nil .nil) .nil)) (.node [v0,v31,v2,v32,v117] (.node [v0,v31,v2,v32,v5] (.node [v0,v31,v2,v118,v5] .nil .nil) (.node [v0,v31,v2,v32,v90] .nil .nil)) (.node [v0,v15,v55,v2,v6] (.node [v0,v119,v2,v4,v5] .nil .nil) .nil))) (.node [v0,v8,v12,v3,v4] (.node [v0,v120,v2,v3,v5] (.node [v0,v15,v2,v6,v18] (.node [v0,v15,v2,v6,v5] .nil .nil) (.node [v0,v15,v2,v6,v121] .nil .nil)) (.node [v0,v8,v55,v2,v13] (.node [v0,v122,v2,v13,v5] .nil .nil) .nil)) (.node [v0,v8,v13,v10,v5] (.node [v0,v8,v2,v13,v123] (.node [v0,v8,v2,v13,v5] .nil .nil) (.node [v0,v8,v2,v13,v11] .nil .nil)) (.node [v0,v124,v2,v3,v4] (.node [v0,v125,v86,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v0,v126,v2,v3,v4] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrl : BinaryTree (List W) := (.node [v0,v1,v2,v127,v128] (.node [v0,v1,v129,v3,v4] (.node [v0,v1,v130,v3,v4] (.node [v0,v1,v131,v3,v4] (.node [v0,v74,v98,v3,v4] .nil .nil) (.node [v0,v1,v98,v3,v73] .nil .nil)) (.node [v0,v1,v12,v3,v4] (.node [v0,v1,v84,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v132] (.node [v0,v1,v2,v133,v4] (.node [v0,v1,v2,v134,v5] .nil .nil) (.node [v0,v1,v2,v135,v4] .nil .nil)) (.node [v0,v1,v2,v136,v137] (.node [v0,v1,v2,v3,v138] .nil .nil) .nil))) (.node [v0,v2,v139,v136,v4] (.node [v0,v140,v2,v3,v4] (.node [v0,v1,v2,v141,v142] (.node [v0,v1,v2,v16,v143] .nil .nil) (.node [v0,v1,v10,v143,v11] .nil .nil)) (.node [v0,v2,v139,v3,v137] (.node [v0,v2,v144,v3,v4] .nil .nil) .nil)) (.node [v145,v1,v2,v3,v4] (.node [v0,v2,v3,v19,v146] (.node [v0,v2,v3,v147,v148] .nil .nil) (.node [v0,v2,v3,v149,v150] .nil .nil)) (.node [v151,v30,v1,v2,v3] (.node [v152,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := (.node [v26,v1,v153,v3,v4] (.node [v33,v1,v55,v2,v4] (.node [v30,v1,v2,v3,v5] (.node [v30,v1,v55,v2,v3] (.node [v154,v26,v1,v3,v4] .nil .nil) (.node [v30,v1,v2,v3,v155] .nil .nil)) (.node [v156,v1,v2,v3,v4] (.node [v30,v1,v2,v3,v157] .nil .nil) .nil)) (.node [v158,v1,v2,v3,v4] (.node [v33,v1,v2,v4,v5] (.node [v33,v1,v2,v159,v4] .nil .nil) (.node [v33,v1,v2,v4,v160] .nil .nil)) (.node [v26,v1,v161,v3,v4] (.node [v26,v1,v55,v3,v4] .nil .nil) .nil))) (.node [v64,v21,v3,v4,v5] (.node [v26,v1,v3,v4,v162] (.node [v26,v1,v3,v4,v163] (.node [v26,v1,v3,v4,v5] .nil .nil) (.node [v26,v1,v3,v4,v164] .nil .nil)) (.node [v55,v2,v21,v3,v4] (.node [v15,v2,v6,v17,v5] .nil .nil) .nil)) (.node [v2,v21,v3,v4,v5] (.node [v2,v21,v3,v66,v5] (.node [v2,v21,v65,v4,v5] .nil .nil) (.node [v2,v21,v3,v4,v165] .nil .nil)) (.node [v2,v3,v17,v146,v18] (.node [v2,v21,v3,v4,v166] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v167,v33,v1,v2,v4] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v168,v86,v3,v4] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v56,v0,v15,v2,v6] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lllll : BinaryTree (List W) := (.node [v169,v0,v1,v2,v3,v4] (.node [v170,v0,v1,v2,v3,v4] (.node [v171,v51,v0,v1,v3,v4] (.node [v172,v0,v1,v2,v103,v4] (.node [v173,v0,v1,v2,v3,v174] (.node [v175,v0,v1,v2,v3,v176] .nil .nil) .nil) (.node [v177,v0,v1,v2,v178,v4] (.node [v179,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v180,v0,v1,v98,v3,v4] (.node [v181,v0,v182,v2,v3,v4] (.node [v171,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v183,v0,v125,v2,v3,v4] (.node [v184,v0,v1,v55,v3,v4] .nil .nil) .nil))) (.node [v25,v185,v1,v2,v3,v4] (.node [v25,v0,v1,v98,v3,v4] (.node [v25,v97,v1,v2,v3,v4] (.node [v25,v87,v1,v186,v3,v4] .nil .nil) .nil) (.node [v25,v0,v1,v187,v3,v4] (.node [v25,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v188,v0,v1,v2,v3,v4] (.node [v189,v0,v1,v2,v3,v4] (.node [v190,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v191,v0,v1,v2,v3,v4] (.node [v192,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v193,v76,v1,v2,v3,v4] (.node [v194,v0,v1,v2,v3,v4] (.node [v195,v0,v1,v2,v3,v4] (.node [v195,v83,v1,v2,v3,v4] (.node [v196,v0,v197,v2,v3,v4] .nil .nil) .nil) (.node [v198,v0,v1,v2,v3,v4] (.node [v199,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v200,v0,v1,v2,v201,v4] (.node [v200,v36,v1,v2,v3,v4] (.node [v200,v56,v1,v2,v3,v4] .nil .nil) .nil) (.node [v202,v0,v1,v2,v3,v4] (.node [v203,v0,v1,v2,v3,v204] .nil .nil) .nil))) (.node [v20,v37,v0,v1,v2,v3] (.node [v20,v205,v206,v0,v2,v3] (.node [v20,v207,v208,v1,v2,v3] (.node [v193,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v209,v210,v0,v1,v2] (.node [v20,v211,v212,v0,v1,v3] .nil .nil) .nil)) (.node [v20,v213,v214,v1,v2,v4] (.node [v20,v45,v0,v1,v2,v3] (.node [v20,v46,v0,v1,v2,v3] .nil .nil) .nil) (.node [v20,v215,v216,v0,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := (.node [v20,v217,v1,v2,v3,v4] (.node [v20,v75,v0,v2,v3,v4] (.node [v20,v218,v219,v0,v3,v4] (.node [v20,v51,v0,v1,v3,v4] (.node [v20,v48,v0,v1,v2,v4] (.node [v20,v220,v221,v0,v1,v4] .nil .nil) .nil) (.node [v20,v222,v223,v1,v3,v4] (.node [v20,v63,v2,v3,v4,v224] .nil .nil) .nil)) (.node [v20,v87,v1,v186,v3,v4] (.node [v20,v67,v0,v1,v3,v4] (.node [v20,v68,v0,v1,v3,v4] .nil .nil) .nil) (.node [v20,v225,v226,v2,v3,v4] (.node [v20,v57,v0,v2,v3,v4] .nil .nil) .nil))) (.node [v20,v227,v1,v2,v3,v4] (.node [v20,v228,v1,v2,v3,v229] (.node [v20,v92,v1,v2,v230,v4] (.node [v20,v83,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v231,v1,v2,v3,v4] (.node [v20,v56,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v20,v232,v1,v2,v3,v4] (.node [v20,v97,v1,v2,v3,v4] (.node [v20,v233,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v36,v1,v2,v3,v4] (.node [v20,v234,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v20,v0,v1,v235,v3,v4] (.node [v20,v0,v74,v2,v3,v4] (.node [v20,v0,v31,v2,v236,v4] (.node [v20,v0,v112,v237,v3,v4] (.node [v20,v76,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v0,v8,v2,v3,v4] (.node [v20,v0,v15,v2,v3,v146] .nil .nil) .nil)) (.node [v20,v0,v1,v104,v3,v4] (.node [v20,v0,v1,v238,v3,v239] (.node [v20,v0,v1,v102,v4,v240] .nil .nil) .nil) (.node [v20,v0,v1,v241,v3,v4] (.node [v20,v0,v1,v86,v3,v4] .nil .nil) .nil))) (.node [v20,v0,v1,v2,v3,v66] (.node [v20,v0,v1,v2,v6,v4] (.node [v20,v0,v1,v2,v13,v143] (.node [v20,v0,v1,v64,v3,v4] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v32] (.node [v20,v0,v1,v2,v65,v4] .nil .nil) .nil)) (.node [v20,v0,v1,v242,v3,v4] (.node [v20,v0,v1,v2,v3,v4] (.node [v20,v0,v1,v2,v3,v73] .nil .nil) .nil) (.node [v20,v0,v1,v243,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v20,v49,v0,v1,v2,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrl : BinaryTree (List W) := (.node [v244,v0,v1,v2,v3,v4] (.node [v20,v245,v1,v2,v3,v4] (.node [v20,v246,v1,v2,v3,v4] (.node [v20,v247,v1,v2,v3,v4] (.node [v20,v185,v1,v2,v3,v4] (.node [v20,v0,v1,v3,v4,v10] .nil .nil) .nil) (.node [v20,v248,v1,v2,v3,v4] (.node [v20,v249,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v20,v52,v1,v2,v3,v4] (.node [v20,v250,v1,v2,v3,v4] (.node [v20,v156,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v78,v1,v2,v3,v4] (.node [v20,v251,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v252,v0,v1,v2,v3,v4] (.node [v253,v0,v1,v2,v3,v4] (.node [v254,v0,v1,v2,v3,v4] (.node [v20,v1,v2,v3,v4,v17] .nil .nil) .nil) (.node [v255,v0,v1,v2,v3,v4] (.node [v256,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v257,v0,v1,v2,v3,v4] (.node [v258,v0,v1,v2,v3,v4] (.node [v259,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v260,v0,v1,v2,v3,v4] (.node [v261,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v262,v0,v182,v2,v3,v4] (.node [v263,v0,v264,v2,v3,v4] (.node [v265,v97,v1,v2,v3,v4] (.node [v266,v0,v1,v2,v3,v4] (.node [v267,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v263,v0,v1,v86,v3,v4] (.node [v263,v0,v1,v55,v3,v4] .nil .nil) .nil)) (.node [v262,v69,v0,v2,v3,v4] (.node [v262,v268,v0,v2,v3,v4] (.node [v269,v56,v1,v2,v3,v4] .nil .nil) .nil) (.node [v262,v0,v264,v2,v3,v4] (.node [v262,v0,v1,v86,v3,v4] .nil .nil) .nil))) (.node [v270,v0,v1,v2,v3,v4] (.node [v271,v0,v1,v2,v3,v272] (.node [v273,v0,v1,v2,v3,v4] (.node [v274,v0,v1,v2,v275,v4] .nil .nil) .nil) (.node [v270,v0,v1,v64,v3,v4] (.node [v276,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v34,v211,v212,v0,v1,v3] (.node [v34,v205,v206,v0,v2,v3] (.node [v34,v207,v208,v1,v2,v3] .nil .nil) .nil) (.node [v34,v209,v210,v0,v1,v2] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := (.node [v34,v83,v1,v2,v3,v4] (.node [v34,v277,v0,v1,v3,v4] (.node [v34,v220,v221,v0,v1,v4] (.node [v34,v213,v214,v1,v2,v4] (.node [v34,v45,v0,v1,v2,v3] (.node [v34,v46,v0,v1,v2,v3] .nil .nil) .nil) (.node [v34,v49,v0,v1,v2,v4] (.node [v34,v215,v216,v0,v2,v4] .nil .nil) .nil)) (.node [v34,v63,v2,v3,v4,v224] (.node [v34,v51,v0,v1,v3,v4] (.node [v34,v48,v0,v1,v2,v4] .nil .nil) .nil) (.node [v34,v218,v219,v0,v3,v4] (.node [v34,v222,v223,v1,v3,v4] .nil .nil) .nil))) (.node [v34,v60,v0,v1,v3,v4] (.node [v34,v278,v0,v1,v3,v4] (.node [v34,v68,v0,v1,v3,v4] (.node [v34,v279,v0,v1,v3,v4] .nil .nil) .nil) (.node [v34,v280,v0,v1,v3,v4] (.node [v34,v67,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v34,v225,v226,v2,v3,v4] (.node [v34,v57,v0,v2,v3,v4] (.node [v34,v87,v1,v186,v3,v4] .nil .nil) .nil) (.node [v34,v75,v0,v2,v3,v4] .nil .nil)))) (.node [v34,v0,v74,v2,v3,v4] (.node [v34,v281,v1,v2,v3,v4] (.node [v34,v101,v1,v2,v3,v4] (.node [v34,v228,v1,v2,v3,v229] (.node [v34,v92,v1,v2,v230,v4] .nil .nil) .nil) (.node [v34,v282,v1,v2,v3,v4] (.node [v34,v36,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v34,v0,v31,v2,v236,v4] (.node [v34,v0,v112,v237,v3,v4] (.node [v34,v76,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v0,v8,v2,v3,v4] (.node [v34,v0,v15,v2,v3,v146] .nil .nil) .nil))) (.node [v34,v0,v1,v283,v3,v4] (.node [v34,v0,v1,v55,v3,v4] (.node [v34,v0,v1,v238,v3,v239] (.node [v34,v0,v1,v102,v4,v240] .nil .nil) .nil) (.node [v34,v0,v1,v284,v3,v4] (.node [v34,v0,v1,v285,v3,v4] .nil .nil) .nil)) (.node [v34,v0,v1,v86,v3,v4] (.node [v34,v0,v1,v98,v3,v4] (.node [v34,v0,v1,v286,v3,v4] .nil .nil) .nil) (.node [v34,v0,v1,v287,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v34,v37,v0,v1,v2,v3] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v20,v0,v1,v288,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrll : BinaryTree (List W) := (.node [v289,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v290,v3,v4] (.node [v34,v0,v1,v2,v3,v66] (.node [v34,v0,v1,v2,v6,v4] (.node [v34,v0,v1,v2,v13,v143] (.node [v34,v0,v1,v64,v3,v4] .nil .nil) .nil) (.node [v34,v0,v1,v2,v3,v32] (.node [v34,v0,v1,v2,v65,v4] .nil .nil) .nil)) (.node [v34,v0,v1,v187,v3,v4] (.node [v34,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v2,v3,v73] .nil .nil) .nil) (.node [v34,v0,v1,v291,v3,v4] (.node [v34,v0,v1,v292,v3,v4] .nil .nil) .nil))) (.node [v34,v78,v1,v2,v3,v4] (.node [v34,v293,v1,v2,v3,v4] (.node [v34,v294,v1,v2,v3,v4] (.node [v34,v0,v1,v3,v4,v10] .nil .nil) .nil) (.node [v34,v52,v1,v2,v3,v4] (.node [v34,v295,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v296,v0,v1,v2,v3,v4] (.node [v297,v0,v1,v2,v3,v4] (.node [v34,v1,v2,v3,v4,v17] .nil .nil) .nil) (.node [v298,v0,v1,v2,v3,v4] (.node [v299,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v300,v0,v1,v2,v3,v4] (.node [v301,v0,v1,v2,v3,v4] (.node [v302,v0,v1,v2,v3,v4] (.node [v303,v0,v1,v2,v3,v4] (.node [v304,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v305,v0,v1,v2,v3,v4] (.node [v306,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v307,v0,v1,v2,v3,v4] (.node [v308,v0,v1,v2,v3,v4] (.node [v309,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v310,v0,v1,v2,v3,v4] (.node [v311,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v312,v0,v1,v2,v3,v4] (.node [v58,v87,v1,v186,v3,v4] (.node [v313,v0,v1,v2,v3,v4] (.node [v314,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v315,v0,v1,v2,v3,v4] (.node [v58,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v40,v0,v1,v2,v3,v4] (.node [v40,v0,v112,v237,v3,v4] (.node [v316,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v317,v318,v0,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := (.node [v43,v48,v0,v1,v2,v4] (.node [v319,v0,v1,v2,v3,v272] (.node [v320,v0,v1,v2,v3,v4] (.node [v317,v0,v1,v2,v275,v4] (.node [v317,v0,v1,v2,v201,v4] (.node [v317,v36,v1,v2,v3,v4] .nil .nil) .nil) (.node [v321,v0,v1,v2,v3,v4] (.node [v322,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v319,v323,v0,v1,v2,v3] (.node [v39,v0,v1,v2,v3,v4] (.node [v39,v92,v1,v2,v230,v4] .nil .nil) .nil) (.node [v319,v0,v1,v2,v3,v204] (.node [v319,v47,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v324,v0,v1,v2,v3,v4] (.node [v325,v1,v2,v3,v4,v17] (.node [v325,v0,v1,v2,v3,v4] (.node [v326,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v4] (.node [v41,v228,v1,v2,v3,v229] .nil .nil) .nil)) (.node [v38,v0,v1,v2,v3,v4] (.node [v38,v0,v1,v238,v3,v239] (.node [v324,v0,v1,v3,v4,v10] .nil .nil) .nil) (.node [v43,v46,v0,v1,v2,v3] .nil .nil)))) (.node [v42,v0,v1,v2,v3,v73] (.node [v43,v0,v1,v2,v3,v4] (.node [v43,v0,v1,v64,v3,v4] (.node [v43,v67,v0,v1,v3,v4] (.node [v43,v63,v2,v3,v4,v224] .nil .nil) .nil) (.node [v43,v0,v1,v2,v3,v66] (.node [v43,v0,v1,v2,v65,v4] .nil .nil) .nil)) (.node [v42,v76,v1,v2,v3,v4] (.node [v42,v75,v0,v2,v3,v4] (.node [v42,v45,v0,v1,v2,v3] .nil .nil) .nil) (.node [v42,v0,v1,v102,v4,v240] (.node [v42,v0,v74,v2,v3,v4] .nil .nil) .nil))) (.node [v327,v0,v1,v2,v3,v4] (.node [v328,v0,v1,v2,v3,v4] (.node [v42,v78,v1,v2,v3,v4] (.node [v42,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v329,v0,v1,v2,v3,v4] (.node [v330,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v331,v0,v1,v2,v3,v4] (.node [v332,v0,v1,v2,v3,v4] (.node [v333,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v334,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v317,v35,v0,v1,v2,v4] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrl : BinaryTree (List W) := (.node [v335,v336,v0,v1,v2,v3] (.node [v207,v337,v1,v2,v3,v5] (.node [v207,v151,v208,v1,v2,v3] (.node [v338,v0,v15,v2,v3,v5] (.node [v339,v0,v1,v2,v3,v4] (.node [v340,v0,v1,v2,v13,v5] .nil .nil) .nil) (.node [v207,v56,v208,v1,v2,v3] (.node [v341,v0,v342,v1,v2,v3] .nil .nil) .nil)) (.node [v207,v208,v1,v2,v3,v5] (.node [v207,v208,v1,v55,v2,v3] (.node [v207,v343,v1,v2,v3,v5] .nil .nil) .nil) (.node [v207,v30,v1,v2,v3,v5] (.node [v207,v208,v1,v2,v3,v157] .nil .nil) .nil))) (.node [v205,v206,v0,v55,v2,v3] (.node [v344,v56,v1,v2,v3,v4] (.node [v207,v1,v2,v3,v17,v5] (.node [v207,v1,v2,v3,v66,v5] .nil .nil) .nil) (.node [v205,v206,v56,v0,v2,v3] (.node [v345,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v205,v0,v1,v2,v6,v5] (.node [v205,v29,v0,v2,v3,v5] (.node [v205,v206,v0,v2,v3,v5] .nil .nil) .nil) (.node [v205,v0,v346,v2,v3,v5] (.node [v205,v0,v347,v2,v3,v5] .nil .nil) .nil)))) (.node [v209,v210,v56,v0,v1,v2] (.node [v211,v27,v0,v1,v3,v5] (.node [v211,v212,v0,v1,v71,v3] (.node [v211,v212,v0,v1,v55,v3] (.node [v211,v212,v56,v0,v1,v3] .nil .nil) .nil) (.node [v211,v212,v0,v1,v3,v72] (.node [v211,v212,v0,v1,v3,v5] .nil .nil) .nil)) (.node [v211,v0,v1,v3,v73,v5] (.node [v211,v0,v1,v348,v3,v5] (.node [v211,v0,v1,v349,v3,v5] .nil .nil) .nil) (.node [v350,v0,v1,v55,v3,v4] (.node [v211,v0,v1,v3,v10,v5] .nil .nil) .nil))) (.node [v209,v0,v1,v2,v351,v5] (.node [v209,v24,v0,v1,v2,v5] (.node [v209,v210,v0,v1,v2,v5] (.node [v209,v210,v0,v1,v55,v2] .nil .nil) .nil) (.node [v209,v0,v1,v2,v352,v5] (.node [v209,v0,v8,v2,v3,v5] .nil .nil) .nil)) (.node [v37,v56,v0,v1,v2,v3] (.node [v353,v0,v1,v2,v3,v5] (.node [v354,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v37,v0,v31,v2,v236,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := (.node [v45,v0,v1,v55,v2,v3] (.node [v46,v56,v0,v1,v2,v3] (.node [v323,v0,v355,v1,v2,v3] (.node [v323,v336,v0,v1,v2,v3] (.node [v323,v47,v0,v1,v2,v3] (.node [v37,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v323,v0,v342,v1,v2,v3] (.node [v323,v36,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v46,v48,v0,v1,v2,v5] (.node [v323,v0,v1,v2,v356,v3] (.node [v323,v0,v1,v86,v3,v4] .nil .nil) .nil) (.node [v46,v67,v0,v1,v3,v5] (.node [v46,v63,v2,v3,v5,v224] .nil .nil) .nil))) (.node [v45,v75,v0,v2,v3,v5] (.node [v46,v0,v1,v2,v65,v5] (.node [v46,v0,v1,v64,v3,v5] (.node [v46,v0,v1,v55,v2,v3] .nil .nil) .nil) (.node [v46,v0,v1,v2,v3,v5] (.node [v46,v0,v1,v2,v3,v165] .nil .nil) .nil)) (.node [v45,v0,v74,v2,v3,v5] (.node [v45,v76,v1,v2,v3,v5] (.node [v45,v56,v0,v1,v2,v3] .nil .nil) .nil) (.node [v45,v0,v1,v102,v5,v240] .nil .nil)))) (.node [v47,v0,v1,v2,v3,v4] (.node [v357,v0,v1,v2,v3,v5] (.node [v45,v78,v1,v2,v3,v5] (.node [v45,v0,v1,v2,v3,v5] (.node [v45,v0,v1,v2,v3,v79] .nil .nil) .nil) (.node [v358,v0,v1,v2,v3,v5] (.node [v359,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v360,v0,v1,v2,v3,v5] (.node [v361,v0,v1,v2,v3,v5] (.node [v362,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3,v363] (.node [v47,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v364,v0,v1,v2,v3,v4] (.node [v365,v0,v31,v2,v4,v5] (.node [v47,v0,v1,v2,v3,v366] (.node [v47,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v44,v0,v1,v2,v3,v4] (.node [v44,v0,v1,v2,v3,v32] .nil .nil) .nil)) (.node [v213,v167,v214,v1,v2,v4] (.node [v213,v56,v214,v1,v2,v4] (.node [v367,v0,v368,v1,v2,v4] .nil .nil) .nil) (.node [v213,v369,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v37,v0,v1,v55,v2,v3] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v370,v0,v1,v2,v3,v4] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v34,v0,v1,v371,v3,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrlll : BinaryTree (List W) := (.node [v318,v35,v0,v1,v2,v4] (.node [v215,v0,v1,v2,v32,v5] (.node [v372,v0,v1,v2,v3,v4] (.node [v213,v33,v1,v2,v4,v5] (.node [v213,v214,v1,v2,v4,v160] (.node [v213,v214,v1,v2,v4,v5] .nil .nil) .nil) (.node [v373,v0,v1,v2,v3,v4] (.node [v374,v56,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v215,v216,v0,v2,v4,v5] (.node [v215,v216,v0,v55,v2,v4] (.node [v215,v216,v56,v0,v2,v4] .nil .nil) .nil) (.node [v215,v92,v56,v1,v2,v4] (.node [v215,v28,v0,v2,v4,v5] .nil .nil) .nil))) (.node [v375,v0,v1,v2,v4,v5] (.node [v210,v24,v0,v1,v2,v5] (.node [v215,v0,v376,v2,v4,v5] (.node [v215,v0,v377,v2,v4,v5] .nil .nil) .nil) (.node [v210,v0,v1,v2,v378,v5] (.node [v210,v0,v8,v2,v4,v5] .nil .nil) .nil)) (.node [v49,v0,v1,v55,v2,v4] (.node [v49,v0,v15,v2,v146,v5] (.node [v49,v56,v0,v1,v2,v4] .nil .nil) .nil) (.node [v379,v380,v0,v1,v2,v4] (.node [v49,v0,v1,v2,v4,v5] .nil .nil) .nil)))) (.node [v220,v0,v1,v98,v3,v4] (.node [v220,v221,v56,v0,v1,v4] (.node [v318,v0,v381,v1,v2,v4] (.node [v318,v0,v368,v1,v2,v4] (.node [v318,v380,v0,v1,v2,v4] .nil .nil) .nil) (.node [v318,v0,v1,v2,v382,v4] (.node [v318,v0,v1,v86,v3,v4] .nil .nil) .nil)) (.node [v220,v221,v0,v1,v4,v5] (.node [v220,v221,v0,v1,v77,v4] (.node [v220,v221,v0,v1,v55,v4] .nil .nil) .nil) (.node [v220,v23,v0,v1,v4,v5] (.node [v220,v221,v0,v1,v4,v80] .nil .nil) .nil))) (.node [v48,v0,v1,v64,v4,v5] (.node [v48,v67,v0,v1,v4,v5] (.node [v48,v63,v2,v4,v5,v224] (.node [v220,v0,v1,v383,v4,v5] .nil .nil) .nil) (.node [v48,v0,v1,v55,v2,v4] (.node [v48,v56,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v48,v0,v1,v2,v4,v5] (.node [v48,v0,v1,v2,v4,v165] (.node [v48,v0,v1,v2,v66,v5] .nil .nil) .nil) (.node [v384,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := (.node [v24,v0,v1,v2,v3,v5] (.node [v385,v0,v1,v2,v3,v4] (.node [v35,v0,v1,v2,v3,v4] (.node [v386,v0,v1,v2,v4,v5] (.node [v387,v0,v1,v2,v4,v5] (.node [v388,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v35,v0,v1,v2,v389,v4] (.node [v390,v0,v1,v55,v3,v4] .nil .nil) .nil)) (.node [v35,v0,v1,v2,v4,v391] (.node [v35,v0,v1,v2,v4,v5] (.node [v35,v0,v1,v2,v4] .nil .nil) .nil) (.node [v53,v0,v1,v2,v3,v4] (.node [v53,v0,v1,v2,v6,v4] .nil .nil) .nil))) (.node [v51,v0,v1,v55,v3,v4] (.node [v392,v0,v1,v2,v3,v4] (.node [v393,v0,v1,v2,v3,v4] (.node [v393,v51,v0,v1,v3,v4] .nil .nil) .nil) (.node [v51,v56,v0,v1,v3,v4] (.node [v51,v50,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v51,v0,v1,v3,v4,v11] (.node [v51,v0,v1,v3,v4,v5] (.node [v51,v0,v1,v13,v143,v5] .nil .nil) .nil) (.node [v24,v0,v1,v2,v13,v5] (.node [v394,v0,v1,v3,v4,v5] .nil .nil) .nil)))) (.node [v395,v0,v2,v3,v4,v148] (.node [v50,v0,v1,v2,v3,v4] (.node [v24,v0,v1,v2,v5] (.node [v24,v0,v1,v2,v143,v5] (.node [v24,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v50,v0,v1,v2,v13,v143] (.node [v396,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v397,v0,v1,v2,v3,v4] (.node [v398,v0,v1,v2,v3,v4] (.node [v50,v0,v1,v3,v4,v10] .nil .nil) .nil) (.node [v399,v0,v1,v2,v3,v4] (.node [v400,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v63,v2,v65,v4,v5,v224] (.node [v63,v55,v2,v3,v4,v224] (.node [v63,v56,v2,v3,v4,v224] (.node [v63,v67,v3,v4,v5,v224] .nil .nil) .nil) (.node [v63,v2,v21,v3,v4,v5] (.node [v63,v64,v3,v4,v5,v224] .nil .nil) .nil)) (.node [v63,v2,v3,v4,v5,v224] (.node [v63,v2,v3,v4,v165,v224] (.node [v63,v2,v3,v66,v5,v224] .nil .nil) .nil) (.node [v401,v56,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v402,v0,v1,v2,v4,v5] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrl : BinaryTree (List W) := (.node [v218,v219,v56,v0,v3,v4] (.node [v222,v26,v1,v3,v4,v5] (.node [v222,v403,v1,v3,v4,v5] (.node [v222,v0,v62,v1,v3,v4] (.node [v222,v56,v223,v1,v3,v4] (.node [v404,v0,v62,v1,v3,v4] .nil .nil) .nil) (.node [v222,v154,v223,v1,v3,v4] (.node [v222,v0,v1,v98,v3,v4] .nil .nil) .nil)) (.node [v222,v223,v1,v3,v4,v5] (.node [v222,v223,v1,v161,v3,v4] (.node [v222,v223,v1,v55,v3,v4] .nil .nil) .nil) (.node [v222,v223,v1,v3,v4,v164] (.node [v222,v223,v1,v3,v4,v163] .nil .nil) .nil))) (.node [v61,v0,v112,v1,v3,v4] (.node [v61,v81,v1,v2,v3,v4] (.node [v61,v218,v0,v1,v3,v4] (.node [v405,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v61,v56,v1,v2,v3,v4] (.node [v61,v87,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v61,v223,v1,v2,v3,v4] (.node [v61,v406,v1,v2,v3,v4] (.node [v61,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v407,v0,v1,v2,v3,v4] (.node [v61,v246,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v218,v0,v1,v114,v3,v4] (.node [v218,v0,v22,v3,v4,v5] (.node [v218,v219,v0,v3,v4,v5] (.node [v218,v219,v0,v107,v3,v4] (.node [v218,v219,v0,v55,v3,v4] .nil .nil) .nil) (.node [v218,v81,v0,v1,v3,v4] (.node [v218,v219,v0,v3,v4,v108] .nil .nil) .nil)) (.node [v218,v0,v1,v98,v3,v4] (.node [v218,v0,v1,v55,v3,v4] (.node [v218,v0,v112,v55,v3,v4] .nil .nil) .nil) (.node [v218,v0,v1,v106,v3,v4] (.node [v218,v0,v1,v161,v3,v4] .nil .nil) .nil))) (.node [v408,v0,v112,v55,v3,v4] (.node [v409,v0,v1,v2,v3,v4] (.node [v218,v0,v410,v3,v4,v5] (.node [v218,v0,v411,v3,v4,v5] .nil .nil) .nil) (.node [v408,v268,v0,v2,v3,v4] (.node [v408,v412,v0,v2,v3,v4] .nil .nil) .nil)) (.node [v212,v0,v1,v98,v3,v4] (.node [v212,v27,v0,v1,v3,v5] (.node [v413,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v414,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := (.node [v415,v0,v1,v3,v4,v5] (.node [v67,v56,v0,v1,v3,v4] (.node [v68,v56,v0,v1,v3,v4] (.node [v277,v0,v1,v3,v4,v108] (.node [v277,v0,v62,v1,v3,v4] (.node [v277,v60,v0,v1,v3,v4] .nil .nil) .nil) (.node [v416,v0,v1,v3,v4,v5] (.node [v416,v56,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v68,v0,v1,v3,v4,v5] (.node [v68,v0,v1,v55,v3,v4] (.node [v68,v0,v417,v3,v4,v418] .nil .nil) .nil) (.node [v221,v23,v0,v1,v4,v5] (.node [v68,v0,v1,v3,v4,v108] .nil .nil) .nil))) (.node [v67,v0,v1,v3,v4,v5] (.node [v67,v0,v1,v65,v4,v5] (.node [v67,v0,v1,v419,v3,v4] (.node [v67,v0,v1,v55,v3,v4] .nil .nil) .nil) (.node [v67,v0,v1,v3,v4,v165] (.node [v67,v0,v1,v3,v66,v5] .nil .nil) .nil)) (.node [v420,v0,v1,v55,v3,v4] (.node [v421,v0,v1,v55,v3,v4] (.node [v67,v0,v1,v3,v4,v422] .nil .nil) .nil) (.node [v423,v0,v1,v55,v3,v4] .nil .nil)))) (.node [v424,v0,v1,v2,v3,v4] (.node [v425,v0,v1,v2,v3,v4] (.node [v426,v0,v1,v3,v4,v5] (.node [v427,v0,v1,v3,v4,v5] (.node [v428,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v429,v0,v1,v2,v3,v4] (.node [v430,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v60,v0,v1,v3,v4] (.node [v60,v0,v1,v2,v3,v4] (.node [v60,v0,v1,v55,v3,v4] .nil .nil) .nil) (.node [v60,v0,v1,v3,v4,v431] (.node [v60,v0,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v27,v0,v1,v3,v4,v5] (.node [v432,v0,v1,v2,v3,v4] (.node [v433,v0,v1,v2,v3,v4] (.node [v434,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v27,v0,v1,v2,v3,v5] (.node [v27,v0,v1,v238,v3,v5] .nil .nil) .nil)) (.node [v435,v0,v1,v55,v2,v4] (.node [v27,v0,v1,v3,v5] (.node [v27,v0,v1,v3,v239,v5] .nil .nil) .nil) (.node [v435,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v436,v0,v1,v2,v3,v4] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v437,v0,v1,v2,v3,v4] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrll : BinaryTree (List W) := (.node [v81,v0,v2,v139,v3,v4] (.node [v438,v0,v1,v2,v3,v4] (.node [v23,v0,v1,v4,v5,v240] (.node [v23,v0,v1,v2,v4,v5] (.node [v23,v0,v1,v102,v4,v5] (.node [v439,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v23,v0,v1,v4,v5] (.node [v23,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v219,v0,v440,v3,v4,v5] (.node [v219,v0,v22,v3,v4,v5] (.node [v441,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v442,v0,v1,v2,v3,v4] (.node [v443,v0,v1,v55,v3,v4] .nil .nil) .nil))) (.node [v81,v0,v1,v444,v2,v4] (.node [v81,v0,v62,v1,v3,v4] (.node [v81,v92,v1,v2,v3,v4] (.node [v81,v87,v1,v186,v3,v4] .nil .nil) .nil) (.node [v81,v0,v445,v2,v3,v4] (.node [v81,v0,v112,v1,v3,v4] .nil .nil) .nil)) (.node [v81,v0,v1,v2,v3,v137] (.node [v81,v0,v1,v2,v3,v4] (.node [v81,v0,v1,v446,v2,v3] .nil .nil) .nil) (.node [v81,v0,v1,v447,v3,v4] (.node [v81,v0,v1,v2,v136,v4] .nil .nil) .nil)))) (.node [v87,v1,v448,v3,v4,v5] (.node [v87,v97,v1,v2,v3,v4] (.node [v449,v0,v1,v2,v3,v4] (.node [v81,v1,v2,v450,v3,v4] (.node [v81,v214,v1,v2,v3,v4] .nil .nil) .nil) (.node [v87,v56,v1,v186,v3,v4] (.node [v451,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v87,v26,v1,v3,v4,v5] (.node [v87,v0,v1,v98,v3,v4] (.node [v87,v0,v62,v1,v3,v4] .nil .nil) .nil) (.node [v87,v1,v153,v186,v3,v4] (.node [v87,v1,v55,v186,v3,v4] .nil .nil) .nil))) (.node [v452,v0,v1,v2,v3,v4] (.node [v453,v56,v1,v2,v3,v4] (.node [v87,v1,v186,v3,v4,v5] (.node [v87,v1,v454,v3,v4,v5] .nil .nil) .nil) (.node [v455,v0,v1,v2,v3,v4] (.node [v456,v0,v1,v55,v3,v4] .nil .nil) .nil)) (.node [v457,v0,v1,v2,v3,v4] (.node [v458,v0,v1,v2,v3,v4] (.node [v459,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v460,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := (.node [v225,v99,v226,v2,v3,v4] (.node [v57,v56,v0,v2,v3,v4] (.node [v216,v0,v2,v461,v4,v5] (.node [v216,v28,v0,v2,v4,v5] (.node [v462,v0,v1,v3,v4,v5] (.node [v463,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v216,v0,v2,v3,v32,v5] (.node [v216,v0,v112,v55,v3,v4] .nil .nil) .nil)) (.node [v206,v0,v2,v6,v4,v5] (.node [v206,v29,v0,v2,v3,v5] (.node [v216,v0,v2,v464,v4,v5] .nil .nil) .nil) (.node [v465,v0,v2,v3,v4,v5] (.node [v206,v0,v2,v3,v466,v5] .nil .nil) .nil))) (.node [v268,v36,v1,v2,v3,v4] (.node [v57,v0,v2,v3,v4,v5] (.node [v57,v0,v2,v13,v143,v5] (.node [v57,v0,v55,v2,v3,v4] .nil .nil) .nil) (.node [v268,v69,v0,v2,v3,v4] (.node [v467,v0,v468,v2,v3,v4] .nil .nil) .nil)) (.node [v268,v0,v469,v2,v3,v4] (.node [v268,v0,v470,v2,v3,v4] (.node [v268,v0,v468,v2,v3,v4] .nil .nil) .nil) (.node [v225,v56,v226,v2,v3,v4] .nil .nil)))) (.node [v75,v0,v2,v3,v4,v79] (.node [v225,v2,v21,v3,v4,v5] (.node [v225,v226,v2,v3,v4,v5] (.node [v225,v226,v55,v2,v3,v4] (.node [v225,v97,v1,v2,v3,v4] .nil .nil) .nil) (.node [v225,v471,v2,v3,v4,v5] (.node [v225,v226,v2,v3,v4,v166] .nil .nil) .nil)) (.node [v75,v0,v102,v4,v5,v240] (.node [v75,v76,v2,v3,v4,v5] (.node [v75,v56,v0,v2,v3,v4] .nil .nil) .nil) (.node [v75,v0,v2,v3,v73,v5] (.node [v75,v0,v55,v2,v3,v4] .nil .nil) .nil))) (.node [v472,v0,v2,v3,v4,v5] (.node [v473,v0,v2,v3,v4,v5] (.node [v75,v78,v2,v3,v4,v5] (.node [v75,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v474,v0,v2,v3,v4,v5] (.node [v475,v0,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v69,v0,v417,v2,v3,v4] (.node [v476,v56,v1,v2,v3,v4] (.node [v477,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v69,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v478,v0,v1,v2,v3,v4] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrl : BinaryTree (List W) := (.node [v89,v1,v2,v3,v4,v17] (.node [v83,v1,v2,v3,v4,v5] (.node [v479,v0,v1,v2,v3,v4] (.node [v85,v0,v8,v2,v3,v4] (.node [v69,v0,v2,v3,v4,v418] (.node [v69,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v479,v83,v1,v2,v3,v4] (.node [v85,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v83,v56,v1,v2,v3,v4] (.node [v83,v89,v1,v2,v3,v4] (.node [v480,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v83,v1,v55,v2,v3,v4] (.node [v83,v15,v2,v3,v146,v5] .nil .nil) .nil))) (.node [v29,v0,v2,v3,v146,v5] (.node [v29,v0,v15,v2,v3,v5] (.node [v481,v1,v2,v3,v4,v5] (.node [v83,v1,v2,v3,v4,v18] .nil .nil) .nil) (.node [v29,v0,v2,v3,v4,v5] (.node [v29,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v482,v0,v1,v2,v3,v4] (.node [v483,v0,v1,v2,v3,v4] (.node [v29,v0,v2,v3,v5] .nil .nil) .nil) (.node [v89,v0,v1,v2,v3,v4] (.node [v89,v0,v15,v2,v3,v146] .nil .nil) .nil)))) (.node [v484,v0,v1,v2,v3,v4] (.node [v485,v1,v2,v3,v4,v5] (.node [v486,v0,v1,v2,v3,v4] (.node [v487,v0,v1,v2,v3,v4] (.node [v488,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v489,v1,v2,v3,v4,v5] (.node [v490,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v28,v0,v2,v3,v4,v5] (.node [v28,v0,v1,v2,v4,v5] (.node [v28,v0,v31,v2,v4,v5] .nil .nil) .nil) (.node [v28,v0,v2,v4,v5] (.node [v28,v0,v2,v236,v4,v5] .nil .nil) .nil))) (.node [v491,v0,v1,v2,v3,v4] (.node [v91,v0,v1,v2,v3,v4] (.node [v91,v0,v31,v2,v236,v4] (.node [v492,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v493,v0,v1,v2,v3,v4] (.node [v494,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v92,v56,v368,v1,v2,v4] (.node [v92,v56,v214,v1,v2,v4] (.node [v495,v0,v1,v2,v496,v4] .nil .nil) .nil) (.node [v92,v56,v31,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := (.node [v228,v56,v1,v2,v3,v229] (.node [v92,v1,v2,v497,v4,v5] (.node [v92,v33,v1,v2,v4,v5] (.node [v92,v97,v1,v2,v3,v4] (.node [v92,v56,v1,v2,v230,v4] (.node [v92,v56,v1,v2,v496,v4] .nil .nil) .nil) (.node [v92,v62,v1,v2,v3,v4] (.node [v92,v154,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v92,v1,v2,v159,v230,v4] (.node [v92,v1,v2,v3,v159,v4] (.node [v92,v1,v55,v2,v230,v4] .nil .nil) .nil) (.node [v92,v1,v2,v498,v4,v5] (.node [v92,v1,v2,v496,v4,v5] .nil .nil) .nil))) (.node [v499,v56,v1,v2,v3,v4] (.node [v500,v56,v1,v2,v3,v4] (.node [v501,v56,v1,v2,v3,v4] (.node [v92,v1,v2,v230,v4,v5] .nil .nil) .nil) (.node [v502,v56,v1,v2,v3,v4] (.node [v503,v56,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v504,v56,v1,v2,v3,v4] (.node [v505,v1,v2,v3,v4,v5] (.node [v506,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v507,v0,v1,v2,v3,v149] .nil .nil)))) (.node [v508,v76,v1,v2,v3,v4] (.node [v228,v1,v2,v3,v229,v5] (.node [v228,v1,v55,v2,v3,v229] (.node [v228,v30,v1,v2,v3,v5] (.node [v228,v97,v1,v2,v3,v4] .nil .nil) .nil) (.node [v228,v1,v2,v3,v17,v5] (.node [v228,v1,v2,v3,v155,v229] .nil .nil) .nil)) (.node [v509,v56,v1,v2,v3,v4] (.node [v510,v56,v1,v2,v3,v4] (.node [v511,v56,v1,v2,v3,v4] .nil .nil) .nil) (.node [v512,v56,v1,v2,v3,v4] (.node [v513,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v56,v0,v31,v2,v236,v4] (.node [v56,v76,v1,v2,v3,v4] (.node [v56,v36,v1,v2,v3,v4] (.node [v508,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v0,v514,v2,v3,v4] (.node [v56,v0,v112,v237,v3,v4] .nil .nil) .nil)) (.node [v56,v0,v15,v2,v3,v146] (.node [v56,v0,v445,v2,v3,v4] (.node [v56,v0,v515,v2,v3,v4] .nil .nil) .nil) (.node [v56,v0,v8,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v92,v56,v1,v2,v3,v4] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v69,v0,v2,v3,v4] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v439,v0,v1,v55,v2,v3] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v213,v214,v1,v55,v2,v4] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rllll : BinaryTree (List W) := (.node [v56,v0,v2,v3,v4,v150] (.node [v56,v0,v1,v2,v3,v516] (.node [v56,v0,v1,v86,v3,v4] (.node [v56,v0,v1,v102,v4,v240] (.node [v56,v0,v1,v446,v2,v3] (.node [v56,v0,v1,v444,v2,v4] .nil .nil) .nil) (.node [v56,v0,v1,v517,v3,v4] (.node [v56,v0,v1,v238,v3,v239] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v13,v143] (.node [v56,v0,v1,v2,v518,v3] (.node [v56,v0,v1,v64,v3,v4] .nil .nil) .nil) (.node [v56,v0,v1,v2,v65,v4] (.node [v56,v0,v1,v2,v6,v4] .nil .nil) .nil))) (.node [v56,v0,v1,v2,v3,v147] (.node [v56,v0,v1,v2,v3,v73] (.node [v56,v0,v1,v2,v3,v66] (.node [v56,v0,v1,v2,v3,v32] .nil .nil) .nil) (.node [v56,v0,v1,v2,v3,v519] (.node [v56,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v56,v0,v1,v3,v4,v10] (.node [v56,v0,v1,v2,v136,v4] (.node [v56,v0,v1,v2,v3,v137] .nil .nil) .nil) (.node [v56,v0,v2,v139,v3,v4] (.node [v56,v0,v520,v2,v3,v4] .nil .nil) .nil)))) (.node [v56,v78,v1,v2,v3,v4] (.node [v56,v521,v1,v2,v3,v4] (.node [v56,v522,v1,v2,v3,v4] (.node [v56,v523,v1,v2,v3,v4] (.node [v56,v524,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v525,v1,v2,v3,v4] (.node [v56,v526,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v56,v214,v1,v2,v3,v4] (.node [v56,v527,v1,v2,v3,v4] (.node [v56,v369,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v52,v1,v2,v3,v4] (.node [v56,v156,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v56,v1,v2,v528,v3,v4] (.node [v56,v529,v1,v2,v3,v4] (.node [v56,v530,v1,v2,v3,v4] (.node [v56,v531,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v1,v2,v448,v3,v4] (.node [v56,v1,v2,v450,v3,v4] .nil .nil) .nil)) (.node [v56,v1,v2,v3,v95,v4] (.node [v56,v1,v2,v3,v532,v4] (.node [v56,v1,v2,v103,v3,v4] .nil .nil) .nil) (.node [v56,v1,v2,v3,v4,v533] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := (.node [v97,v0,v1,v2,v3,v4] (.node [v534,v0,v1,v2,v3,v4] (.node [v535,v0,v1,v2,v3,v4] (.node [v56,v1,v2,v3,v4,v536] (.node [v56,v1,v2,v3,v4,v537] (.node [v56,v1,v2,v3,v4,v538] .nil .nil) .nil) (.node [v539,v0,v1,v2,v3,v4] (.node [v56,v1,v2,v3,v4,v160] .nil .nil) .nil)) (.node [v540,v0,v1,v2,v3,v4] (.node [v541,v0,v1,v2,v3,v4] (.node [v542,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v543,v78,v1,v2,v3,v4] (.node [v543,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v544,v0,v1,v2,v3,v4] (.node [v545,v0,v1,v2,v3,v4] (.node [v546,v0,v1,v2,v3,v4] (.node [v547,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v548,v0,v1,v2,v3,v4] (.node [v99,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v549,v0,v1,v2,v3,v4] (.node [v550,v0,v1,v2,v3,v4] (.node [v551,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v552,v0,v1,v2,v3,v4] (.node [v553,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v36,v1,v2,v389,v3,v4] (.node [v554,v1,v2,v3,v4,v5] (.node [v97,v208,v1,v2,v3,v4] (.node [v97,v214,v1,v2,v3,v4] (.node [v97,v223,v1,v2,v3,v4] .nil .nil) .nil) (.node [v97,v1,v2,v3,v4,v224] (.node [v97,v1,v2,v3,v4,v536] .nil .nil) .nil)) (.node [v555,v1,v55,v2,v3,v4] (.node [v101,v1,v2,v3,v4,v5] (.node [v556,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v36,v1,v55,v2,v3,v4] (.node [v555,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v557,v1,v2,v3,v4,v5] (.node [v36,v1,v2,v3,v4,v418] (.node [v36,v1,v2,v3,v4,v5] (.node [v36,v1,v2,v389,v4,v391] .nil .nil) .nil) (.node [v282,v1,v2,v3,v4,v5] (.node [v36,v1,v2,v3,v4,v366] .nil .nil) .nil)) (.node [v558,v1,v2,v3,v4,v5] (.node [v281,v1,v2,v3,v4,v5] (.node [v559,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v76,v74,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v56,v1,v2,v3,v4,v17] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrl : BinaryTree (List W) := (.node [v0,v560,v1,v2,v3,v4] (.node [v561,v1,v2,v3,v4,v5] (.node [v562,v1,v2,v3,v4,v5] (.node [v76,v1,v2,v3,v4,v79] (.node [v76,v1,v2,v3,v73,v5] (.node [v76,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v563,v1,v2,v3,v4,v5] (.node [v76,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v564,v1,v2,v3,v4,v5] (.node [v565,v1,v2,v3,v4,v5] (.node [v566,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v567,v1,v2,v3,v4,v5] (.node [v568,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v151,v1,v2,v3,v4] (.node [v0,v569,v1,v2,v3,v4] (.node [v570,v1,v2,v3,v4,v5] (.node [v571,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v572,v1,v2,v3,v4] (.node [v0,v573,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v574,v1,v2,v3,v4] (.node [v0,v575,v1,v2,v3,v4] (.node [v0,v576,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v167,v1,v2,v3,v4] (.node [v0,v577,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v0,v578,v1,v2,v3,v4] (.node [v0,v22,v3,v4,v5] (.node [v0,v22,v1,v3,v4,v5] (.node [v0,v22,v112,v3,v4,v5] (.node [v0,v579,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v22,v237,v3,v4,v5] (.node [v0,v22,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v580,v1,v2,v3,v4] (.node [v0,v581,v1,v2,v4,v5] (.node [v0,v582,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v583,v1,v2,v3,v4] (.node [v0,v584,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v585,v1,v2,v3,v4] (.node [v0,v586,v1,v2,v3,v4] (.node [v0,v587,v1,v2,v3,v4] (.node [v0,v154,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v588,v1,v2,v3,v4] (.node [v0,v589,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v590,v1,v2,v3,v4] (.node [v0,v591,v1,v2,v3,v5] (.node [v0,v592,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v593,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := (.node [v0,v594,v1,v55,v3,v4] (.node [v0,v112,v1,v161,v3,v4] (.node [v0,v595,v1,v2,v3,v4] (.node [v0,v596,v1,v2,v3,v4] (.node [v0,v597,v1,v2,v3,v4] (.node [v0,v598,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v62,v1,v2,v3,v4] (.node [v0,v62,v1,v55,v3,v4] .nil .nil) .nil)) (.node [v0,v112,v31,v55,v3,v4] (.node [v0,v599,v2,v600,v3,v4] (.node [v0,v601,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v112,v1,v98,v3,v4] (.node [v0,v112,v1,v55,v3,v4] .nil .nil) .nil))) (.node [v0,v112,v602,v3,v4,v5] (.node [v0,v112,v55,v237,v3,v4] (.node [v0,v112,v55,v600,v3,v4] (.node [v0,v112,v1,v106,v3,v4] .nil .nil) .nil) (.node [v0,v112,v600,v3,v4,v5] (.node [v0,v112,v106,v237,v3,v4] .nil .nil) .nil)) (.node [v0,v603,v1,v55,v3,v4] (.node [v0,v112,v237,v3,v4,v5] (.node [v0,v112,v604,v3,v4,v5] .nil .nil) .nil) (.node [v0,v605,v1,v55,v3,v4] .nil .nil)))) (.node [v0,v606,v1,v2,v3,v4] (.node [v0,v607,v1,v2,v3,v4] (.node [v0,v608,v1,v3,v4,v5] (.node [v0,v609,v1,v55,v3,v4] (.node [v0,v610,v1,v55,v3,v4] .nil .nil) .nil) (.node [v0,v611,v1,v2,v3,v4] (.node [v0,v612,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v30,v1,v2,v3,v5] (.node [v0,v613,v1,v2,v3,v4] (.node [v0,v614,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v615,v1,v2,v3,v4] (.node [v0,v156,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v33,v1,v2,v4,v5] (.node [v0,v616,v1,v2,v3,v4] (.node [v0,v617,v1,v2,v3,v4] (.node [v0,v618,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v514,v2,v3,v4,v5] (.node [v0,v619,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v620,v1,v2,v3,v4] (.node [v0,v621,v2,v3,v4,v5] (.node [v0,v622,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v26,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v623,v1,v2,v3,v4] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v76,v1,v102,v4,v5,v240] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrll : BinaryTree (List W) := (.node [v0,v15,v2,v3,v624,v5] (.node [v0,v31,v2,v236,v4,v90] (.node [v0,v31,v2,v32,v5] (.node [v0,v31,v2,v3,v32,v5] (.node [v0,v31,v55,v2,v236,v4] (.node [v0,v31,v1,v2,v32,v5] .nil .nil) .nil) (.node [v0,v31,v2,v32,v4,v5] (.node [v0,v31,v2,v32,v236,v5] .nil .nil) .nil)) (.node [v0,v31,v2,v625,v4,v5] (.node [v0,v31,v2,v626,v4,v5] (.node [v0,v31,v2,v624,v4,v5] .nil .nil) .nil) (.node [v0,v31,v2,v236,v4,v5] (.node [v0,v31,v2,v627,v4,v5] .nil .nil) .nil))) (.node [v0,v15,v1,v2,v6,v5] (.node [v0,v515,v2,v3,v4,v5] (.node [v0,v628,v1,v2,v3,v4] (.node [v0,v629,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v445,v2,v3,v4,v5] (.node [v0,v445,v55,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v15,v2,v6,v4,v5] (.node [v0,v15,v2,v6,v3,v5] (.node [v0,v15,v55,v2,v3,v146] .nil .nil) .nil) (.node [v0,v15,v2,v6,v5] (.node [v0,v15,v2,v6,v146,v5] .nil .nil) .nil)))) (.node [v0,v8,v2,v13,v143,v5] (.node [v0,v630,v1,v2,v3,v4] (.node [v0,v15,v2,v3,v146,v5] (.node [v0,v15,v2,v3,v631,v5] (.node [v0,v15,v2,v3,v632,v5] .nil .nil) .nil) (.node [v0,v633,v1,v2,v3,v4] (.node [v0,v15,v2,v3,v146,v18] .nil .nil) .nil)) (.node [v0,v8,v55,v2,v3,v4] (.node [v0,v8,v1,v2,v13,v5] (.node [v0,v122,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v8,v2,v13,v4,v5] (.node [v0,v8,v2,v13,v3,v5] .nil .nil) .nil))) (.node [v0,v634,v2,v3,v4,v5] (.node [v0,v8,v2,v3,v4,v123] (.node [v0,v8,v2,v3,v4,v5] (.node [v0,v8,v2,v13,v5] .nil .nil) .nil) (.node [v0,v635,v2,v3,v4,v5] (.node [v0,v636,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v417,v2,v600,v3,v4] (.node [v0,v417,v86,v3,v4,v418] (.node [v0,v417,v1,v86,v3,v4] .nil .nil) .nil) (.node [v0,v417,v2,v3,v4,v148] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := (.node [v0,v1,v637,v2,v4,v5] (.node [v0,v638,v2,v3,v4,v5] (.node [v0,v639,v2,v3,v4,v418] (.node [v0,v640,v1,v55,v3,v4] (.node [v0,v125,v2,v3,v4,v418] (.node [v0,v125,v1,v55,v3,v4] .nil .nil) .nil) (.node [v0,v168,v2,v3,v4,v418] (.node [v0,v197,v2,v3,v4,v418] .nil .nil) .nil)) (.node [v0,v74,v2,v3,v73,v5] (.node [v0,v74,v55,v2,v3,v4] (.node [v0,v74,v102,v4,v5,v240] .nil .nil) .nil) (.node [v0,v74,v2,v3,v4,v5] (.node [v0,v74,v2,v3,v4,v79] .nil .nil) .nil))) (.node [v0,v641,v2,v3,v4,v5] (.node [v0,v642,v2,v3,v4,v5] (.node [v0,v643,v2,v3,v4,v5] (.node [v0,v644,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v645,v2,v3,v4,v5] (.node [v0,v646,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v647,v2,v3,v4] (.node [v0,v648,v2,v3,v4,v5] (.node [v0,v649,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v637,v55,v2,v4] .nil .nil)))) (.node [v0,v1,v102,v4,v5,v240] (.node [v0,v1,v650,v2,v3,v5] (.node [v0,v1,v446,v55,v2,v3] (.node [v0,v1,v444,v2,v4,v5] (.node [v0,v1,v444,v55,v2,v4] .nil .nil) .nil) (.node [v0,v1,v650,v55,v2,v3] (.node [v0,v1,v446,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v102,v55,v4,v240] (.node [v0,v1,v651,v2,v4,v128] (.node [v0,v1,v652,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v102,v4,v79,v240] (.node [v0,v1,v102,v73,v5,v240] .nil .nil) .nil))) (.node [v0,v1,v238,v98,v3,v4] (.node [v0,v1,v653,v55,v3,v4] (.node [v0,v1,v654,v2,v3,v4] (.node [v0,v1,v655,v55,v3,v4] .nil .nil) .nil) (.node [v0,v1,v238,v55,v3,v239] (.node [v0,v1,v656,v2,v3,v141] .nil .nil) .nil)) (.node [v0,v1,v238,v3,v239,v5] (.node [v0,v1,v238,v3,v10,v5] (.node [v0,v1,v238,v3,v70,v239] .nil .nil) .nil) (.node [v0,v1,v657,v55,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v417,v2,v3,v4,v418] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrl : BinaryTree (List W) := (.node [v0,v1,v55,v658,v3,v4] (.node [v0,v1,v55,v2,v3,v66] (.node [v0,v1,v55,v86,v3,v4] (.node [v0,v1,v659,v55,v3,v4] (.node [v0,v1,v660,v55,v3,v4] (.node [v0,v1,v661,v55,v3,v4] .nil .nil) .nil) (.node [v0,v1,v662,v2,v3,v4] (.node [v0,v1,v662,v64,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v55,v2,v6,v4] (.node [v0,v1,v55,v2,v13,v143] (.node [v0,v1,v55,v64,v3,v4] .nil .nil) .nil) (.node [v0,v1,v55,v2,v3,v32] (.node [v0,v1,v55,v2,v65,v4] .nil .nil) .nil))) (.node [v0,v1,v55,v2,v663,v4] (.node [v0,v1,v55,v2,v3,v664] (.node [v0,v1,v55,v2,v3,v4] (.node [v0,v1,v55,v2,v3,v73] .nil .nil) .nil) (.node [v0,v1,v55,v2,v3,v127] (.node [v0,v1,v55,v2,v3,v137] .nil .nil) .nil)) (.node [v0,v1,v55,v665,v3,v4] (.node [v0,v1,v55,v2,v4,v142] (.node [v0,v1,v55,v2,v136,v4] .nil .nil) .nil) (.node [v0,v1,v55,v666,v3,v4] (.node [v0,v1,v55,v667,v3,v4] .nil .nil) .nil)))) (.node [v0,v1,v55,v3,v4,v668] (.node [v0,v1,v55,v454,v3,v4] (.node [v0,v1,v55,v440,v3,v4] (.node [v0,v1,v55,v669,v3,v4] (.node [v0,v1,v55,v670,v3,v4] .nil .nil) .nil) (.node [v0,v1,v55,v447,v3,v4] (.node [v0,v1,v55,v671,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v55,v3,v4,v672] (.node [v0,v1,v55,v673,v3,v4] (.node [v0,v1,v55,v114,v3,v4] .nil .nil) .nil) (.node [v0,v1,v55,v3,v4,v108] (.node [v0,v1,v55,v3,v4,v10] .nil .nil) .nil))) (.node [v0,v1,v674,v2,v3,v4] (.node [v0,v1,v675,v2,v3,v4] (.node [v0,v1,v55,v3,v4,v431] (.node [v0,v1,v55,v3,v4,v676] .nil .nil) .nil) (.node [v0,v1,v677,v2,v3,v4] (.node [v0,v1,v678,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v679,v2,v3,v4] (.node [v0,v1,v680,v2,v3,v4] (.node [v0,v1,v419,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v681,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := (.node [v0,v1,v235,v3,v4,v5] (.node [v0,v1,v98,v3,v4,v240] (.node [v0,v1,v682,v2,v3,v4] (.node [v0,v1,v683,v2,v3,v4] (.node [v0,v1,v77,v2,v3,v4] (.node [v0,v1,v684,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v685,v3,v4,v5] (.node [v0,v1,v686,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v687,v2,v3,v4] (.node [v0,v1,v688,v2,v3,v4] (.node [v0,v1,v689,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v98,v3,v4,v431] (.node [v0,v1,v98,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v86,v3,v4,v366] (.node [v0,v1,v517,v3,v4,v5] (.node [v0,v1,v104,v3,v4,v5] (.node [v0,v1,v690,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v86,v3,v4,v391] (.node [v0,v1,v86,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v691,v3,v4,v5] (.node [v0,v1,v692,v3,v4,v5] (.node [v0,v1,v241,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v693,v2,v3,v4] .nil .nil)))) (.node [v0,v1,v694,v3,v4,v5] (.node [v0,v1,v695,v3,v4,v5] (.node [v0,v1,v64,v3,v66,v5] (.node [v0,v1,v64,v65,v4,v5] (.node [v0,v1,v696,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v64,v3,v4,v5] (.node [v0,v1,v64,v3,v4,v165] .nil .nil) .nil)) (.node [v0,v1,v697,v3,v4,v5] (.node [v0,v1,v698,v3,v4,v5] (.node [v0,v1,v699,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v700,v3,v4,v5] (.node [v0,v1,v701,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v702,v3,v4] (.node [v0,v1,v703,v3,v4,v5] (.node [v0,v1,v704,v3,v4,v5] (.node [v0,v1,v705,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v706,v3,v4] (.node [v0,v1,v2,v707,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v708,v3,v4] (.node [v0,v1,v2,v709,v3,v4] (.node [v0,v1,v2,v71,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v710,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v711,v2,v3,v4] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v712,v2,v3,v4] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v31,v15,v2,v13,v5] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v713,v3,v4] (.node [v0,v1,v2,v714,v3,v4] (.node [v0,v1,v2,v715,v3,v4] (.node [v0,v1,v2,v716,v3,v4] (.node [v0,v1,v2,v717,v3,v4] (.node [v0,v1,v2,v107,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v718,v3,v4] (.node [v0,v1,v2,v719,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v720,v3,v4] (.node [v0,v1,v2,v721,v3,v4] (.node [v0,v1,v2,v161,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v722,v3,v4] (.node [v0,v1,v2,v723,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v724,v3,v4] (.node [v0,v1,v2,v725,v3,v5] (.node [v0,v1,v2,v726,v3,v4] (.node [v0,v1,v2,v518,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v727,v3,v4] (.node [v0,v1,v2,v728,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v729,v3,v4] (.node [v0,v1,v2,v730,v3,v4] (.node [v0,v1,v2,v731,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v732,v3,v4] (.node [v0,v1,v2,v733,v3,v4] .nil .nil) .nil)))) (.node [v0,v1,v2,v734,v3,v4] (.node [v0,v1,v2,v735,v3,v4] (.node [v0,v1,v2,v736,v3,v4] (.node [v0,v1,v2,v737,v3,v4] (.node [v0,v1,v2,v153,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v738,v3,v4] (.node [v0,v1,v2,v739,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v740,v3,v4] (.node [v0,v1,v2,v741,v3,v4] (.node [v0,v1,v2,v742,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v106,v3,v4] (.node [v0,v1,v2,v743,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v13,v626,v5] (.node [v0,v1,v2,v114,v3,v4] (.node [v0,v1,v2,v744,v3,v4] (.node [v0,v1,v2,v745,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v113,v3,v4] (.node [v0,v1,v2,v746,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v13,v143,v5] (.node [v0,v1,v2,v13,v747,v5] (.node [v0,v1,v2,v13,v632,v5] .nil .nil) .nil) (.node [v0,v1,v2,v13,v143,v11] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v748,v4,v5] (.node [v0,v1,v2,v103,v4,v391] (.node [v0,v1,v2,v749,v4,v5] (.node [v0,v1,v2,v6,v4,v5] (.node [v0,v1,v2,v109,v4,v5] (.node [v0,v1,v2,v750,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v751,v4,v5] (.node [v0,v1,v2,v6,v4,v121] .nil .nil) .nil)) (.node [v0,v1,v2,v389,v4,v128] (.node [v0,v1,v2,v389,v496,v4] (.node [v0,v1,v2,v752,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v178,v4,v391] (.node [v0,v1,v2,v389,v4,v391] .nil .nil) .nil))) (.node [v0,v1,v2,v753,v4,v5] (.node [v0,v1,v2,v65,v66,v5] (.node [v0,v1,v2,v754,v4,v391] (.node [v0,v1,v2,v105,v4,v391] .nil .nil) .nil) (.node [v0,v1,v2,v65,v4,v5] (.node [v0,v1,v2,v65,v4,v165] .nil .nil) .nil)) (.node [v0,v1,v2,v755,v4,v5] (.node [v0,v1,v2,v756,v4,v5] (.node [v0,v1,v2,v757,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v758,v4,v5] (.node [v0,v1,v2,v759,v4,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v760,v4] (.node [v0,v1,v2,v3,v761,v4] (.node [v0,v1,v2,v3,v762,v4] (.node [v0,v1,v2,v763,v4,v5] (.node [v0,v1,v2,v764,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v765,v4] (.node [v0,v1,v2,v3,v516,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v159,v4] (.node [v0,v1,v2,v3,v766,v4] (.node [v0,v1,v2,v3,v767,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v768,v4] (.node [v0,v1,v2,v3,v769,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v32,v5] (.node [v0,v1,v2,v3,v93,v4] (.node [v0,v1,v2,v3,v95,v4] (.node [v0,v1,v2,v3,v770,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v118,v5] (.node [v0,v1,v2,v3,v110,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v771,v5] (.node [v0,v1,v2,v3,v772,v5] (.node [v0,v1,v2,v3,v32,v117] .nil .nil) .nil) (.node [v0,v1,v2,v3,v773,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v774,v3,v4] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v775] (.node [v0,v1,v2,v3,v73,v79] (.node [v0,v1,v2,v3,v776,v366] (.node [v0,v1,v2,v3,v174,v366] (.node [v0,v1,v2,v3,v363,v366] (.node [v0,v1,v2,v3,v363,v141] .nil .nil) .nil) (.node [v0,v1,v2,v3,v777,v366] (.node [v0,v1,v2,v3,v176,v366] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v778,v5] (.node [v0,v1,v2,v3,v66,v5] (.node [v0,v1,v2,v3,v66,v165] .nil .nil) .nil) (.node [v0,v1,v2,v3,v779,v5] (.node [v0,v1,v2,v3,v780,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v781,v5] (.node [v0,v1,v2,v3,v782,v5] (.node [v0,v1,v2,v3,v783,v5] (.node [v0,v1,v2,v3,v73,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v784,v5] (.node [v0,v1,v2,v3,v785,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v786,v5] (.node [v0,v1,v2,v3,v787,v5] (.node [v0,v1,v2,v3,v788,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v789,v5] (.node [v0,v1,v2,v3,v790,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v791] (.node [v0,v1,v2,v3,v4,v792] (.node [v0,v1,v2,v3,v4,v155] (.node [v0,v1,v2,v3,v4,v793] (.node [v0,v1,v2,v3,v4,v794] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v795] (.node [v0,v1,v2,v3,v4,v796] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v19] (.node [v0,v1,v2,v3,v4,v797] (.node [v0,v1,v2,v3,v4,v798] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v70] (.node [v0,v1,v2,v3,v4,v799] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v165] (.node [v0,v1,v2,v3,v4,v800] (.node [v0,v1,v2,v3,v4,v801] (.node [v0,v1,v2,v3,v4,v802] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v16] (.node [v0,v1,v2,v3,v4,v803] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v804] (.node [v0,v1,v2,v3,v4,v805] (.node [v0,v1,v2,v3,v4,v806] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v79] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v807] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v808] (.node [v0,v1,v2,v3,v4,v809] (.node [v0,v1,v2,v3,v4,v810] (.node [v0,v1,v2,v3,v4,v811] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v812] (.node [v0,v1,v2,v3,v4,v813] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v814] (.node [v0,v1,v2,v3,v4,v815] (.node [v0,v1,v2,v3,v4,v816] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v817] (.node [v0,v1,v2,v3,v4,v818] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v819] (.node [v0,v1,v2,v3,v4,v820] (.node [v0,v1,v2,v3,v4,v821] (.node [v0,v1,v2,v3,v4,v822] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v823] (.node [v0,v1,v2,v3,v4,v824] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v825] (.node [v0,v1,v2,v3,v4,v826] (.node [v0,v1,v2,v3,v4,v827] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v828] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v829] (.node [v0,v1,v2,v3,v4,v830] (.node [v0,v1,v2,v3,v4,v831] (.node [v0,v1,v2,v3,v4,v832] (.node [v0,v1,v2,v3,v4,v833] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v834] (.node [v0,v1,v2,v3,v4,v835] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v836] (.node [v0,v1,v2,v3,v4,v837] (.node [v0,v1,v2,v3,v4,v838] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v839] (.node [v0,v1,v2,v3,v4,v840] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v163] (.node [v0,v1,v2,v3,v4,v841] (.node [v0,v1,v2,v3,v4,v842] (.node [v0,v1,v2,v3,v4,v843] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v844] (.node [v0,v1,v2,v3,v4,v845] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v108] (.node [v0,v1,v2,v3,v4,v846] (.node [v0,v1,v2,v3,v4,v847] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v848] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v849] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v363,v149] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v850] (.node [v0,v1,v2,v3,v4,v851] (.node [v0,v1,v2,v3,v4,v422] (.node [v0,v1,v2,v3,v4,v80] (.node [v0,v1,v2,v3,v4,v852] (.node [v0,v1,v2,v3,v4,v853] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v854] (.node [v0,v1,v2,v3,v4,v855] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v856] (.node [v0,v1,v2,v3,v4,v857] (.node [v0,v1,v2,v3,v4,v858] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v859] (.node [v0,v1,v2,v3,v4,v860] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v861] (.node [v0,v1,v2,v3,v4,v862] (.node [v0,v1,v2,v3,v4,v863] (.node [v0,v1,v2,v3,v4,v864] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v865] (.node [v0,v1,v2,v3,v4,v164] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v866] (.node [v0,v1,v2,v3,v4,v160] (.node [v0,v1,v2,v3,v4,v867] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v868] (.node [v0,v1,v2,v3,v4,v157] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v869] (.node [v0,v1,v2,v3,v4,v870] (.node [v0,v1,v2,v3,v4,v871] (.node [v0,v1,v2,v3,v4,v872] (.node [v0,v1,v2,v3,v4,v166] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v873] (.node [v0,v1,v2,v3,v4,v874] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v90] (.node [v0,v1,v2,v3,v4,v875] (.node [v0,v1,v2,v3,v4,v876] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v877] (.node [v0,v1,v2,v3,v4,v878] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v123] (.node [v0,v1,v2,v3,v4,v879] (.node [v0,v1,v2,v3,v4,v18] (.node [v0,v1,v2,v3,v4,v880] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v881] (.node [v0,v1,v2,v3,v4,v882] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v883] (.node [v0,v1,v2,v3,v4,v884] (.node [v0,v1,v2,v3,v4,v885] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v886] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v887,v5] (.node [v0,v1,v2,v3,v888,v5] (.node [v0,v1,v2,v3,v4,v889] (.node [v0,v1,v2,v3,v4,v890] (.node [v0,v1,v2,v3,v4,v891] (.node [v0,v1,v2,v3,v4,v11] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v121] (.node [v0,v1,v2,v3,v4,v892] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v893,v5] (.node [v0,v1,v2,v3,v894,v5] (.node [v0,v1,v2,v3,v4,v117] .nil .nil) .nil) (.node [v0,v1,v2,v3,v895,v5] (.node [v0,v1,v2,v3,v896,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v897,v5] (.node [v0,v1,v2,v3,v898,v5] (.node [v0,v1,v2,v3,v899,v5] (.node [v0,v1,v2,v3,v900,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v519,v5] (.node [v0,v1,v2,v3,v901,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v664,v5] (.node [v0,v1,v2,v3,v147,v5] (.node [v0,v1,v2,v3,v902,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v137,v5] .nil .nil)))) (.node [v0,v1,v2,v903,v4,v5] (.node [v0,v1,v2,v904,v4,v5] (.node [v0,v1,v2,v905,v4,v5] (.node [v0,v1,v2,v3,v127,v5] (.node [v0,v1,v2,v3,v906,v5] .nil .nil) .nil) (.node [v0,v1,v2,v907,v4,v5] (.node [v0,v1,v2,v908,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v663,v4,v5] (.node [v0,v1,v2,v909,v4,v5] (.node [v0,v1,v2,v910,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v136,v4,v5] (.node [v0,v1,v2,v911,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v912,v3,v4,v5] (.node [v0,v1,v913,v3,v4,v5] (.node [v0,v1,v914,v3,v4,v5] (.node [v0,v1,v2,v4,v142,v5] .nil .nil) .nil) (.node [v0,v1,v243,v3,v4,v5] (.node [v0,v1,v242,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v915,v3,v4,v5] (.node [v0,v1,v288,v3,v4,v5] (.node [v0,v1,v916,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v917,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v918] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrl : BinaryTree (List W) := (.node [v0,v2,v3,v4,v150,v5] (.node [v0,v919,v2,v3,v4,v5] (.node [v0,v1,v3,v73,v10,v5] (.node [v0,v1,v920,v3,v4,v5] (.node [v0,v1,v921,v3,v4,v5] (.node [v0,v1,v922,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v923,v4,v5,v240] (.node [v0,v1,v13,v10,v143,v5] .nil .nil) .nil)) (.node [v0,v1,v3,v4,v924,v5] (.node [v0,v1,v3,v4,v799,v10] (.node [v0,v1,v3,v73,v239,v5] .nil .nil) .nil) (.node [v0,v1,v3,v4,v10,v11] (.node [v0,v1,v3,v4,v10,v5] .nil .nil) .nil))) (.node [v0,v520,v2,v3,v4,v5] (.node [v0,v925,v2,v3,v4,v5] (.node [v0,v926,v2,v3,v4,v5] (.node [v0,v927,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v928,v2,v3,v4,v5] (.node [v0,v929,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v2,v21,v3,v4,v5] (.node [v0,v55,v2,v139,v3,v4] (.node [v0,v930,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v2,v3,v931,v4,v5] (.node [v0,v2,v139,v3,v4,v5] .nil .nil) .nil)))) (.node [v223,v26,v1,v3,v4,v5] (.node [v932,v1,v2,v3,v4,v5] (.node [v294,v1,v2,v3,v4,v5] (.node [v933,v1,v2,v3,v4,v5] (.node [v934,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v935,v1,v2,v3,v4,v5] (.node [v293,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v936,v1,v2,v3,v4,v5] (.node [v937,v1,v2,v3,v4,v5] (.node [v295,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v938,v1,v2,v3,v4,v5] (.node [v154,v214,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v214,v1,v2,v939,v4,v5] (.node [v214,v33,v1,v2,v4,v5] (.node [v62,v214,v1,v2,v3,v4] (.node [v223,v1,v940,v3,v4,v5] .nil .nil) .nil) (.node [v214,v1,v2,v3,v95,v4] (.node [v214,v1,v2,v3,v159,v4] .nil .nil) .nil)) (.node [v30,v1,v2,v3,v4,v5] (.node [v208,v30,v1,v2,v3,v5] (.node [v214,v1,v2,v941,v4,v5] .nil .nil) .nil) (.node [v30,v1,v2,v3,v229,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := (.node [v942,v1,v2,v3,v4,v5] (.node [v226,v2,v21,v3,v4,v5] (.node [v943,v1,v55,v2,v3,v4] (.node [v156,v1,v2,v3,v4] (.node [v246,v1,v2,v3,v4,v160] (.node [v246,v156,v1,v2,v3,v4] .nil .nil) .nil) (.node [v156,v1,v2,v3,v4,v536] (.node [v156,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v52,v1,v2,v389,v4,v391] (.node [v52,v1,v55,v2,v3,v4] (.node [v943,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v52,v1,v2,v3,v4,v160] (.node [v52,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v78,v1,v2,v3,v4,v5] (.node [v78,v1,v55,v2,v3,v4] (.node [v78,v1,v102,v4,v5,v240] (.node [v78,v74,v2,v3,v4,v5] .nil .nil) .nil) (.node [v78,v1,v2,v3,v4,v79] (.node [v78,v1,v2,v3,v73,v5] .nil .nil) .nil)) (.node [v944,v1,v2,v3,v4,v5] (.node [v945,v1,v2,v3,v4,v5] (.node [v78,v1,v2,v3,v4,v871] .nil .nil) .nil) (.node [v946,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1,v2,v947,v3,v4,v5] (.node [v26,v1,v186,v3,v4,v5] (.node [v33,v1,v2,v230,v4,v5] (.node [v33,v1,v2,v3,v4,v5] (.node [v948,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v26,v1,v2,v3,v4,v5] (.node [v33,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v949,v2,v3,v4,v5,v224] (.node [v15,v2,v3,v17,v146,v5] (.node [v26,v1,v3,v4,v5] .nil .nil) .nil) (.node [v1,v2,v21,v3,v4,v5] (.node [v1,v55,v2,v3,v4,v17] .nil .nil) .nil))) (.node [v1,v2,v3,v4,v950,v5] (.node [v1,v2,v3,v66,v17,v5] (.node [v1,v2,v3,v951,v4,v5] (.node [v1,v2,v952,v3,v4,v5] .nil .nil) .nil) (.node [v1,v2,v3,v4,v793,v17] (.node [v1,v2,v3,v66,v229,v5] .nil .nil) .nil)) (.node [v2,v21,v3,v4,v5] (.node [v1,v2,v3,v4,v17,v18] (.node [v1,v2,v3,v4,v17,v5] .nil .nil) .nil) (.node [v2,v21,v3,v4,v5,v224] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v30,v1,v2,v3,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v953,v3,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v72] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v954,v3,v4] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v56,v0,v74,v2,v3,v4] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v955,v0,v1,v2,v3,v4,v5] (.node [v956,v0,v1,v2,v3,v4,v5] (.node [v957,v0,v1,v2,v3,v4,v5] (.node [v958,v56,v0,v1,v2,v3,v4] (.node [v958,v34,v0,v1,v2,v3,v4] (.node [v958,v20,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v958,v0,v1,v2,v3,v4,v5] (.node [v958,v0,v1,v55,v2,v3,v4] .nil .nil) .nil)) (.node [v959,v0,v1,v2,v3,v4,v5] (.node [v960,v0,v1,v2,v3,v4,v5] (.node [v961,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v962,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v173,v0,v1,v2,v3,v4,v5] (.node [v175,v20,v0,v1,v2,v3,v4] (.node [v963,v0,v1,v2,v3,v4,v5] (.node [v964,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v173,v34,v0,v1,v2,v3,v4] (.node [v175,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v172,v20,v0,v1,v2,v3,v4] (.node [v965,v0,v1,v2,v3,v4,v5] (.node [v966,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v172,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v183,v34,v0,v1,v2,v3,v4] (.node [v180,v20,v0,v1,v2,v3,v4] (.node [v177,v0,v1,v2,v3,v4,v5] (.node [v177,v34,v0,v1,v2,v3,v4] (.node [v967,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v181,v0,v1,v2,v3,v4,v5] (.node [v181,v20,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v968,v0,v1,v2,v3,v4,v5] (.node [v184,v0,v1,v2,v3,v4,v5] (.node [v180,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v969,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v25,v0,v1,v2,v3,v4] (.node [v25,v34,v0,v1,v2,v3,v4] (.node [v25,v20,v0,v1,v2,v3,v4] (.node [v183,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v25,v87,v0,v1,v2,v3,v4] .nil .nil)) (.node [v970,v0,v1,v2,v3,v4,v5] (.node [v971,v0,v1,v2,v3,v4,v5] (.node [v25,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v196,v20,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v20,v218,v0,v1,v2,v3,v4] (.node [v20,v205,v0,v1,v2,v3,v4] (.node [v20,v262,v0,v1,v2,v3,v4] (.node [v203,v20,v0,v1,v2,v3,v4] (.node [v200,v0,v1,v2,v3,v4,v5] (.node [v200,v20,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v20,v0,v1,v2,v3,v4] (.node [v203,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v20,v319,v0,v1,v2,v3,v4] (.node [v20,v317,v0,v1,v2,v3,v4] (.node [v20,v34,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v207,v0,v1,v2,v3,v4] .nil .nil))) (.node [v20,v210,v0,v1,v2,v3,v4] (.node [v20,v323,v0,v1,v2,v3,v4] (.node [v20,v209,v0,v1,v2,v3,v4] (.node [v20,v211,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v215,v0,v1,v2,v3,v4] (.node [v20,v213,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v20,v63,v0,v1,v2,v3,v4] (.node [v20,v220,v0,v1,v2,v3,v4] (.node [v20,v318,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v222,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v20,v228,v0,v1,v2,v3,v4] (.node [v20,v216,v0,v1,v2,v3,v4] (.node [v20,v221,v0,v1,v2,v3,v4] (.node [v20,v277,v0,v1,v2,v3,v4] (.node [v20,v212,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v87,v0,v1,v2,v3,v4] (.node [v20,v219,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v20,v225,v0,v1,v2,v3,v4] (.node [v20,v268,v0,v1,v2,v3,v4] (.node [v20,v206,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v92,v0,v1,v2,v3,v4] .nil .nil))) (.node [v20,v0,v223,v1,v2,v3,v4] (.node [v20,v56,v1,v2,v3,v4,v5] (.node [v20,v56,v1,v2,v3,v4] (.node [v20,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v0,v0,v1,v2,v3,v4] .nil .nil)) (.node [v20,v0,v208,v1,v2,v3,v4] (.node [v20,v0,v214,v1,v2,v3,v4] (.node [v20,v0,v112,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v0,v246,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v196,v0,v1,v2,v3,v4,v5] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v20,v0,v1,v2,v3,v4,v204] (.node [v20,v0,v1,v2,v186,v3,v4] (.node [v20,v0,v1,v102,v2,v3,v4] (.node [v20,v0,v417,v1,v2,v3,v4] (.node [v20,v0,v15,v1,v2,v3,v4] (.node [v20,v0,v31,v1,v2,v3,v4] .nil .nil) .nil) (.node [v20,v0,v1,v182,v2,v3,v4] (.node [v20,v0,v197,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v20,v0,v1,v98,v2,v3,v4] (.node [v20,v0,v1,v55,v2,v3,v4] (.node [v20,v0,v1,v238,v2,v3,v4] .nil .nil) .nil) (.node [v20,v0,v1,v2,v187,v3,v4] .nil .nil))) (.node [v20,v0,v1,v2,v3,v230,v4] (.node [v20,v0,v1,v2,v389,v3,v4] (.node [v20,v0,v1,v2,v13,v3,v4] (.node [v20,v0,v1,v2,v237,v3,v4] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v201,v4] (.node [v20,v0,v1,v2,v103,v3,v4] .nil .nil) .nil)) (.node [v20,v0,v1,v2,v3,v176,v4] (.node [v20,v0,v1,v2,v3,v363,v4] (.node [v20,v0,v1,v2,v3,v236,v4] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v20,v0,v1,v2,v3,v4,v224] (.node [v20,v0,v1,v2,v3,v4,v536] (.node [v20,v0,v1,v2,v3,v4,v239] (.node [v20,v0,v1,v2,v3,v4,v146] (.node [v20,v0,v1,v2,v3,v4,v229] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v4,v5] (.node [v20,v0,v1,v2,v3,v4,v143] .nil .nil) .nil)) (.node [v20,v0,v1,v2,v3,v4,v391] (.node [v20,v0,v1,v2,v3,v4,v431] (.node [v20,v0,v1,v2,v3,v4,v418] .nil .nil) .nil) (.node [v20,v0,v1,v2,v3,v4,v366] .nil .nil))) (.node [v265,v0,v1,v2,v3,v4,v5] (.node [v20,v246,v1,v2,v3,v4,v5] (.node [v20,v246,v1,v2,v3,v4] (.node [v20,v0,v1,v2,v3,v4,v240] .nil .nil) .nil) (.node [v265,v34,v0,v1,v2,v3,v4] .nil .nil)) (.node [v269,v0,v1,v2,v3,v4,v5] (.node [v263,v0,v1,v2,v3,v4,v5] (.node [v263,v34,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v972,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v34,v211,v0,v1,v2,v3,v4] (.node [v262,v0,v1,v2,v3,v4,v418] (.node [v262,v268,v0,v2,v3,v4,v5] (.node [v262,v34,v0,v1,v2,v3,v4] (.node [v973,v0,v1,v2,v3,v4,v5] (.node [v974,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v262,v268,v0,v2,v3,v4] (.node [v262,v268,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v262,v0,v1,v55,v2,v3,v4] (.node [v262,v0,v417,v2,v3,v4,v5] (.node [v262,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v262,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v34,v34,v0,v1,v2,v3,v4] (.node [v271,v34,v0,v1,v2,v3,v4] (.node [v274,v0,v1,v2,v3,v4,v5] (.node [v274,v34,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v271,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v34,v207,v0,v1,v2,v3,v4] (.node [v34,v319,v0,v1,v2,v3,v4] (.node [v34,v317,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v205,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v34,v212,v0,v1,v2,v3,v4] (.node [v34,v318,v0,v1,v2,v3,v4] (.node [v34,v213,v0,v1,v2,v3,v4] (.node [v34,v323,v0,v1,v2,v3,v4] (.node [v34,v209,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v210,v0,v1,v2,v3,v4] (.node [v34,v215,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v34,v222,v0,v1,v2,v3,v4] (.node [v34,v63,v0,v1,v2,v3,v4] (.node [v34,v220,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v218,v0,v1,v2,v3,v4] .nil .nil))) (.node [v34,v219,v0,v1,v2,v3,v4] (.node [v34,v277,v0,v1,v3,v4,v5] (.node [v34,v277,v0,v1,v3,v4] (.node [v34,v277,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v221,v0,v1,v2,v3,v4] .nil .nil)) (.node [v34,v206,v0,v1,v2,v3,v4] (.node [v34,v216,v0,v1,v2,v3,v4] (.node [v34,v87,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v268,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v975,v0,v1,v2,v3,v4,v5] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v20,v0,v226,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v34,v0,v1,v2,v2,v3,v4] (.node [v34,v0,v226,v1,v2,v3,v4] (.node [v34,v0,v223,v1,v2,v3,v4] (.node [v34,v56,v0,v1,v2,v3,v4] (.node [v34,v228,v0,v1,v2,v3,v4] (.node [v34,v92,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v0,v185,v1,v2,v3,v4] (.node [v34,v97,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v34,v0,v208,v1,v2,v3,v4] (.node [v34,v0,v214,v1,v2,v3,v4] (.node [v34,v0,v112,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v0,v246,v1,v2,v3,v4] .nil .nil))) (.node [v34,v0,v1,v102,v2,v3,v4] (.node [v34,v0,v417,v1,v2,v3,v4] (.node [v34,v0,v15,v1,v2,v3,v4] (.node [v34,v0,v31,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v0,v1,v264,v2,v3,v4] (.node [v34,v0,v125,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v34,v0,v1,v55,v3,v4] (.node [v34,v0,v1,v55,v2,v3,v4] (.node [v34,v0,v1,v238,v2,v3,v4] .nil .nil) .nil) (.node [v34,v0,v1,v55,v3,v4,v5] .nil .nil)))) (.node [v34,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v2,v3,v275,v4] (.node [v34,v0,v1,v2,v13,v3,v4] (.node [v34,v0,v1,v2,v237,v3,v4] (.node [v34,v0,v1,v2,v186,v3,v4] .nil .nil) .nil) (.node [v34,v0,v1,v2,v178,v3,v4] (.node [v34,v0,v1,v2,v389,v3,v4] .nil .nil) .nil)) (.node [v34,v0,v1,v2,v3,v363,v4] (.node [v34,v0,v1,v2,v3,v236,v4] (.node [v34,v0,v1,v2,v3,v230,v4] .nil .nil) .nil) (.node [v34,v0,v1,v2,v3,v174,v4] .nil .nil))) (.node [v34,v0,v1,v2,v3,v4,v143] (.node [v34,v0,v1,v2,v3,v4,v146] (.node [v34,v0,v1,v2,v3,v4,v229] (.node [v34,v0,v1,v2,v3,v4,v272] .nil .nil) .nil) (.node [v34,v0,v1,v2,v3,v4,v239] .nil .nil)) (.node [v34,v0,v1,v2,v3,v4,v418] (.node [v34,v0,v1,v2,v3,v4,v536] (.node [v34,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v34,v0,v1,v2,v3,v4,v431] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v39,v0,v1,v2,v3,v4,v5] (.node [v317,v318,v0,v1,v2,v3,v4] (.node [v58,v0,v1,v2,v3,v4,v5] (.node [v34,v0,v1,v2,v3,v4,v240] (.node [v34,v0,v1,v2,v3,v4,v224] (.node [v34,v0,v1,v2,v3,v4,v366] .nil .nil) .nil) (.node [v58,v0,v1,v2,v3,v4] (.node [v58,v0,v1,v2,v186,v3,v4] .nil .nil) .nil)) (.node [v40,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v3,v4] (.node [v40,v0,v1,v2,v237,v3,v4] .nil .nil) .nil) (.node [v976,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v317,v0,v1,v2,v389,v4,v5] (.node [v317,v56,v0,v1,v2,v3,v4] (.node [v317,v318,v0,v1,v2,v4,v5] (.node [v317,v318,v0,v1,v2,v4] .nil .nil) .nil) (.node [v317,v0,v1,v55,v2,v3,v4] .nil .nil)) (.node [v39,v0,v1,v2,v3,v230,v4] (.node [v317,v0,v1,v2,v3,v4,v391] (.node [v317,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v39,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v41,v0,v1,v2,v3,v4,v5] (.node [v319,v0,v1,v2,v3,v363,v5] (.node [v319,v323,v0,v1,v2,v3,v5] (.node [v319,v323,v0,v1,v2,v3,v4] (.node [v319,v323,v0,v1,v2,v3] .nil .nil) .nil) (.node [v319,v0,v1,v55,v2,v3,v4] (.node [v319,v56,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v41,v0,v1,v2,v3,v4] (.node [v319,v0,v1,v2,v3,v4,v366] (.node [v319,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v4,v229] .nil .nil))) (.node [v977,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4,v239] (.node [v38,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v978,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v43,v0,v1,v2,v3,v4,v5] (.node [v43,v0,v1,v2,v3,v4] (.node [v979,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v43,v0,v1,v2,v3,v4,v224] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v34,v0,v1,v2,v3,v4,v391] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v207,v228,v1,v2,v3,v4,v5] (.node [v980,v0,v1,v2,v3,v4,v5] (.node [v981,v0,v1,v2,v3,v4,v5] (.node [v340,v0,v1,v2,v3,v4,v5] (.node [v42,v0,v1,v2,v3,v4,v240] (.node [v42,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v982,v0,v1,v2,v3,v4,v5] (.node [v983,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v984,v0,v1,v2,v3,v4,v5] (.node [v985,v0,v1,v2,v3,v4,v5] (.node [v986,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v987,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v988,v0,v1,v2,v3,v4,v5] (.node [v989,v0,v1,v2,v3,v4,v5] (.node [v990,v0,v1,v2,v3,v4,v5] (.node [v338,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v991,v0,v1,v2,v3,v4,v5] (.node [v992,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v207,v205,v0,v1,v2,v3,v5] (.node [v341,v0,v1,v2,v3,v4,v5] (.node [v341,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v207,v225,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v993,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v2,v3,v229,v5] (.node [v207,v0,v15,v1,v2,v3,v5] (.node [v207,v0,v208,v1,v2,v3,v5] (.node [v207,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v207,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v55,v2,v3,v4] .nil .nil) .nil)) (.node [v207,v1,v2,v3,v4,v5,v224] (.node [v207,v208,v1,v2,v3,v5] (.node [v207,v208,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v344,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v994,v0,v1,v2,v3,v4,v5] (.node [v995,v0,v1,v2,v3,v4,v5] (.node [v996,v0,v1,v2,v3,v4,v5] (.node [v997,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v998,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v205,v206,v0,v1,v2,v3,v5] (.node [v205,v209,v0,v1,v2,v3,v5] (.node [v999,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v205,v206,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v211,v0,v1,v2,v3,v4,v5] (.node [v335,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v15,v2,v3,v4,v5] (.node [v205,v56,v0,v1,v2,v3,v4] (.node [v205,v228,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v205,v0,v1,v2,v13,v3,v5] (.node [v205,v0,v1,v55,v2,v3,v4] .nil .nil) .nil)) (.node [v1000,v0,v1,v2,v3,v4,v5] (.node [v1001,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v1,v2,v3,v146,v5] .nil .nil) .nil) (.node [v335,v0,v1,v55,v2,v3,v4] .nil .nil))) (.node [v211,v212,v0,v1,v3,v5] (.node [v211,v212,v0,v1,v2,v3,v5] (.node [v211,v220,v0,v1,v3,v4,v5] (.node [v211,v209,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v211,v212,v0,v1,v3,v4,v5] .nil .nil)) (.node [v211,v0,v1,v55,v2,v3,v4] (.node [v211,v0,v1,v238,v3,v4,v5] (.node [v211,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v211,v0,v1,v2,v13,v3,v5] .nil .nil)))) (.node [v209,v0,v1,v55,v2,v3,v4] (.node [v209,v210,v0,v1,v2,v4,v5] (.node [v350,v0,v1,v2,v3,v4,v5] (.node [v211,v0,v1,v3,v4,v5,v240] (.node [v211,v0,v1,v2,v3,v239,v5] .nil .nil) .nil) (.node [v209,v210,v0,v1,v2,v3,v5] (.node [v1002,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v209,v0,v15,v1,v2,v3,v5] (.node [v209,v56,v0,v1,v2,v3,v4] (.node [v209,v210,v0,v1,v2,v5] .nil .nil) .nil) (.node [v209,v0,v1,v238,v2,v3,v5] .nil .nil))) (.node [v37,v0,v1,v2,v3,v236,v5] (.node [v209,v0,v1,v2,v3,v143,v5] (.node [v209,v0,v1,v2,v3,v4,v5] (.node [v209,v0,v1,v2,v13,v4,v5] .nil .nil) .nil) (.node [v1003,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v323,v318,v0,v1,v2,v3,v4] (.node [v37,v0,v1,v2,v3,v5] (.node [v37,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v323,v268,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v205,v206,v0,v2,v3,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v42,v0,v1,v2,v3,v4] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v34,v225,v0,v1,v2,v3,v4] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v1004,v0,v1,v2,v3,v4,v5] (.node [v1005,v0,v1,v2,v3,v4,v5] (.node [v323,v0,v1,v2,v3,v5,v366] (.node [v323,v0,v1,v2,v3,v4,v5] (.node [v323,v0,v1,v2,v3,v363,v4] (.node [v323,v0,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v323,v0,v1,v2,v3,v4,v391] (.node [v323,v0,v1,v2,v3,v4,v418] .nil .nil) .nil)) (.node [v1006,v0,v1,v2,v3,v4,v5] (.node [v1007,v0,v1,v2,v3,v4,v5] (.node [v1008,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1009,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v45,v0,v1,v2,v3,v5] (.node [v46,v0,v1,v2,v3,v5,v224] (.node [v46,v0,v1,v2,v3,v5] (.node [v46,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v45,v0,v1,v2,v3,v4,v5] (.node [v1010,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v365,v0,v1,v2,v3,v4,v5] (.node [v1011,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v3,v5,v240] .nil .nil) .nil) (.node [v1012,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1013,v0,v1,v2,v3,v4,v5] (.node [v1014,v0,v1,v2,v3,v4,v5] (.node [v1015,v0,v1,v2,v3,v4,v5] (.node [v1016,v0,v1,v2,v3,v4,v5] (.node [v1017,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1018,v0,v1,v2,v3,v4,v5] (.node [v1019,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v367,v56,v0,v1,v2,v3,v4] (.node [v1020,v0,v1,v2,v3,v4,v5] (.node [v1021,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v367,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v213,v0,v31,v1,v2,v4,v5] (.node [v213,v56,v0,v1,v2,v3,v4] (.node [v213,v92,v1,v2,v3,v4,v5] (.node [v213,v215,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v213,v0,v214,v1,v2,v4,v5] .nil .nil)) (.node [v213,v0,v1,v2,v230,v4,v5] (.node [v213,v0,v1,v2,v3,v4,v5] (.node [v213,v0,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v213,v214,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v210,v0,v31,v1,v2,v4,v5] (.node [v215,v56,v0,v1,v2,v3,v4] (.node [v215,v210,v0,v1,v2,v4,v5] (.node [v1022,v0,v1,v2,v3,v4,v5] (.node [v1023,v0,v1,v2,v3,v4,v5] (.node [v374,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1024,v0,v1,v2,v3,v4,v5] (.node [v1025,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v215,v216,v0,v2,v4,v5] (.node [v215,v216,v0,v2,v3,v4,v5] (.node [v215,v216,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v215,v92,v0,v1,v2,v4,v5] .nil .nil))) (.node [v1026,v0,v1,v2,v3,v4,v5] (.node [v215,v0,v1,v2,v13,v4,v5] (.node [v215,v0,v1,v55,v2,v3,v4] (.node [v215,v0,v31,v2,v3,v4,v5] .nil .nil) .nil) (.node [v215,v0,v1,v2,v236,v4,v5] (.node [v215,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1027,v0,v1,v2,v3,v4,v5] (.node [v1028,v0,v1,v2,v3,v4,v5] (.node [v1029,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v210,v56,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v318,v268,v0,v1,v2,v3,v4] (.node [v49,v0,v1,v2,v3,v4,v5] (.node [v210,v0,v1,v2,v3,v4,v5] (.node [v210,v0,v1,v2,v13,v3,v5] (.node [v210,v0,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v1030,v0,v1,v2,v3,v4,v5] (.node [v210,v0,v1,v2,v4,v143,v5] .nil .nil) .nil)) (.node [v379,v0,v1,v55,v2,v3,v4] (.node [v49,v0,v1,v2,v4,v5] (.node [v49,v0,v1,v2,v4,v146,v5] .nil .nil) .nil) (.node [v379,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v318,v0,v1,v2,v3,v4,v418] (.node [v318,v0,v1,v2,v389,v3,v4] (.node [v318,v0,v1,v55,v2,v3,v4] (.node [v318,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v318,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1031,v0,v1,v2,v3,v4,v5] (.node [v318,v0,v1,v2,v4,v5,v391] (.node [v318,v0,v1,v2,v3,v4,v366] .nil .nil) .nil) (.node [v220,v221,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v213,v214,v1,v2,v4,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v50,v0,v1,v2,v13,v3,v4] (.node [v48,v0,v1,v2,v3,v4,v5] (.node [v220,v0,v1,v2,v4,v5,v240] (.node [v220,v0,v1,v102,v3,v4,v5] (.node [v220,v56,v0,v1,v2,v3,v4] (.node [v220,v221,v0,v1,v4,v5] .nil .nil) .nil) (.node [v220,v0,v1,v2,v3,v4,v5] (.node [v220,v0,v1,v55,v2,v3,v4] .nil .nil) .nil)) (.node [v1032,v0,v1,v2,v3,v4,v5] (.node [v1033,v0,v1,v2,v3,v4,v5] (.node [v220,v0,v1,v3,v4,v239,v5] .nil .nil) .nil) (.node [v1034,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1035,v0,v1,v2,v3,v4,v5] (.node [v1036,v0,v1,v2,v3,v4,v5] (.node [v48,v0,v1,v2,v4,v5,v224] (.node [v48,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v1037,v0,v1,v2,v3,v4,v5] (.node [v1038,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v51,v0,v1,v13,v3,v4,v5] (.node [v51,v0,v1,v2,v3,v4,v5] (.node [v390,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v51,v0,v1,v3,v4,v5] .nil .nil)))) (.node [v1039,v0,v1,v2,v3,v4,v5] (.node [v1040,v0,v1,v2,v3,v4,v5] (.node [v1041,v0,v1,v2,v3,v4,v5] (.node [v50,v0,v1,v2,v3,v4,v5] (.node [v50,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1042,v0,v1,v2,v3,v4,v5] (.node [v1043,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1044,v0,v1,v2,v3,v4,v5] (.node [v1045,v0,v1,v2,v3,v4,v5] (.node [v1046,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1047,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v63,v225,v1,v2,v3,v4,v5] (.node [v395,v56,v0,v1,v2,v3,v4] (.node [v1048,v0,v1,v2,v3,v4,v5] (.node [v1049,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v395,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v63,v0,v1,v55,v2,v3,v4] (.node [v63,v0,v226,v2,v3,v4,v5] (.node [v63,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v222,v0,v1,v2,v3,v4,v163] (.node [v404,v0,v1,v2,v3,v4,v5] (.node [v1050,v0,v1,v2,v3,v4,v5] (.node [v401,v0,v1,v2,v3,v4,v5] (.node [v63,v2,v3,v4,v5,v224] (.node [v63,v1,v2,v3,v4,v5,v224] .nil .nil) .nil) (.node [v1051,v0,v1,v2,v3,v4,v5] (.node [v1052,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1053,v0,v1,v2,v3,v4,v5] (.node [v1054,v0,v1,v2,v3,v4,v5] (.node [v1055,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v404,v56,v0,v1,v2,v3,v4] .nil .nil))) (.node [v222,v0,v223,v1,v3,v4,v5] (.node [v222,v87,v1,v2,v3,v4,v5] (.node [v222,v218,v0,v1,v3,v4,v5] (.node [v1056,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v222,v56,v0,v1,v2,v3,v4] .nil .nil)) (.node [v222,v0,v1,v2,v161,v3,v4] (.node [v222,v0,v1,v55,v2,v3,v4] (.node [v222,v0,v112,v1,v3,v4,v5] .nil .nil) .nil) (.node [v222,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1057,v0,v1,v2,v3,v4,v5] (.node [v61,v0,v1,v2,v3,v4,v5] (.node [v222,v223,v1,v3,v4,v5] (.node [v222,v223,v1,v2,v3,v4,v5] (.node [v222,v0,v1,v186,v3,v4,v5] .nil .nil) .nil) (.node [v61,v0,v1,v2,v3,v4] (.node [v61,v0,v1,v55,v2,v3,v4] .nil .nil) .nil)) (.node [v1058,v0,v1,v2,v3,v4,v5] (.node [v1059,v0,v1,v2,v3,v4,v5] (.node [v1060,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1061,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v218,v219,v0,v3,v4,v5] (.node [v218,v219,v0,v1,v3,v4,v5] (.node [v218,v277,v0,v1,v3,v4,v5] (.node [v1062,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v218,v219,v0,v2,v3,v4,v5] .nil .nil)) (.node [v218,v0,v112,v2,v3,v4,v5] (.node [v218,v56,v0,v1,v2,v3,v4] (.node [v218,v87,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v218,v0,v1,v55,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v63,v0,v2,v3,v4,v5,v224] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v220,v221,v0,v1,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v1063,v0,v1,v2,v3,v4,v5] (.node [v1064,v0,v1,v2,v3,v4,v5] (.node [v408,v0,v1,v55,v2,v3,v4] (.node [v218,v0,v1,v2,v3,v4,v5] (.node [v218,v0,v1,v2,v107,v3,v4] (.node [v218,v0,v1,v55,v3,v4,v5] .nil .nil) .nil) (.node [v218,v0,v1,v237,v3,v4,v5] (.node [v218,v0,v1,v2,v3,v4,v108] .nil .nil) .nil)) (.node [v1065,v0,v1,v2,v3,v4,v5] (.node [v1066,v0,v1,v2,v3,v4,v5] (.node [v408,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1067,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v212,v0,v1,v2,v3,v4,v5] (.node [v212,v0,v1,v238,v2,v3,v5] (.node [v212,v56,v0,v1,v2,v3,v4] (.node [v1068,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v212,v0,v1,v2,v71,v3,v4] (.node [v212,v0,v1,v55,v2,v3,v4] .nil .nil) .nil)) (.node [v336,v0,v1,v55,v2,v3,v4] (.node [v212,v0,v1,v3,v4,v239,v5] (.node [v212,v0,v1,v2,v3,v4,v72] .nil .nil) .nil) (.node [v336,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v221,v56,v0,v1,v2,v3,v4] (.node [v279,v0,v1,v2,v3,v4,v5] (.node [v277,v0,v1,v55,v2,v3,v4] (.node [v277,v0,v112,v1,v3,v4,v5] (.node [v277,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v277,v0,v1,v3,v4,v5,v431] (.node [v277,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v68,v0,v1,v3,v4,v5,v418] (.node [v68,v0,v1,v3,v4,v5] (.node [v68,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v278,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v221,v0,v1,v2,v3,v4,v80] (.node [v221,v0,v1,v77,v2,v3,v4] (.node [v221,v0,v1,v55,v2,v3,v4] (.node [v221,v0,v1,v102,v2,v4,v5] .nil .nil) .nil) (.node [v221,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1069,v0,v1,v2,v3,v4,v5] (.node [v1070,v0,v1,v2,v3,v4,v5] (.node [v221,v0,v1,v3,v4,v5,v240] .nil .nil) .nil) (.node [v67,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v219,v0,v31,v2,v3,v4,v5] (.node [v1071,v0,v1,v2,v3,v4,v5] (.node [v380,v0,v1,v55,v2,v3,v4] (.node [v420,v0,v1,v2,v3,v4,v5] (.node [v421,v0,v1,v2,v3,v4,v5] (.node [v67,v0,v1,v3,v4,v5,v224] .nil .nil) .nil) (.node [v280,v0,v1,v2,v3,v4,v5] (.node [v423,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1072,v0,v1,v2,v3,v4,v5] (.node [v1073,v0,v1,v2,v3,v4,v5] (.node [v380,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1074,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v412,v0,v1,v2,v3,v4,v5] (.node [v1075,v0,v1,v2,v3,v4,v5] (.node [v1076,v0,v1,v2,v3,v4,v5] (.node [v1077,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v412,v0,v1,v55,v2,v3,v4] .nil .nil)) (.node [v219,v56,v0,v1,v2,v3,v4] (.node [v219,v216,v0,v2,v3,v4,v5] (.node [v1078,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v219,v0,v112,v1,v3,v4,v5] .nil .nil)))) (.node [v81,v0,v1,v2,v3,v4,v5] (.node [v1079,v0,v1,v2,v3,v4,v5] (.node [v219,v0,v2,v237,v3,v4,v5] (.node [v219,v0,v1,v2,v3,v4,v5] (.node [v219,v0,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v1080,v0,v1,v2,v3,v4,v5] (.node [v443,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v81,v0,v1,v55,v2,v3,v4] (.node [v81,v56,v0,v1,v2,v3,v4] (.node [v81,v87,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v81,v0,v1,v2,v3,v4] .nil .nil))) (.node [v87,v0,v1,v55,v2,v3,v4] (.node [v87,v0,v223,v1,v3,v4,v5] (.node [v87,v56,v0,v1,v2,v3,v4] (.node [v87,v92,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v87,v0,v112,v1,v3,v4,v5] .nil .nil)) (.node [v87,v214,v1,v2,v3,v4,v5] (.node [v87,v0,v1,v186,v3,v4,v5] (.node [v87,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v87,v1,v2,v186,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v67,v0,v1,v3,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v1081,v0,v1,v2,v3,v4,v5] (.node [v1082,v0,v1,v2,v3,v4,v5] (.node [v1083,v0,v1,v2,v3,v4,v5] (.node [v453,v0,v1,v2,v3,v4,v5] (.node [v1084,v0,v1,v2,v3,v4,v5] (.node [v1085,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1086,v0,v1,v2,v3,v4,v5] (.node [v456,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1087,v0,v1,v2,v3,v4,v5] (.node [v1088,v0,v1,v2,v3,v4,v5] (.node [v1089,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1090,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v216,v0,v1,v55,v2,v3,v4] (.node [v216,v0,v112,v2,v3,v4,v5] (.node [v216,v56,v0,v1,v2,v3,v4] (.node [v216,v206,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v216,v0,v15,v2,v3,v4,v5] (.node [v216,v0,v31,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v1091,v0,v1,v2,v3,v4,v5] (.node [v216,v0,v2,v3,v236,v4,v5] (.node [v216,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1092,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v57,v0,v2,v3,v4,v5] (.node [v206,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v31,v2,v3,v4,v5] (.node [v206,v56,v0,v1,v2,v3,v4] (.node [v1093,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v206,v0,v1,v55,v2,v3,v4] (.node [v206,v0,v15,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v57,v0,v1,v2,v3,v4,v5] (.node [v1094,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v2,v3,v4,v146,v5] .nil .nil) .nil) (.node [v57,v0,v2,v3,v4,v143,v5] .nil .nil))) (.node [v268,v0,v1,v55,v2,v3,v4] (.node [v268,v56,v0,v1,v2,v3,v4] (.node [v467,v0,v1,v2,v3,v4,v5] (.node [v467,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v268,v0,v417,v1,v2,v3,v4] .nil .nil)) (.node [v268,v0,v1,v2,v3,v4,v366] (.node [v268,v0,v1,v2,v3,v4,v391] (.node [v268,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v268,v0,v2,v3,v4,v5,v418] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v83,v15,v1,v2,v3,v4,v5] (.node [v75,v0,v1,v2,v3,v4,v5] (.node [v225,v226,v1,v2,v3,v4,v5] (.node [v225,v0,v1,v55,v2,v3,v4] (.node [v225,v0,v226,v2,v3,v4,v5] (.node [v225,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v225,v0,v2,v3,v4,v5,v224] (.node [v225,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1095,v0,v1,v2,v3,v4,v5] (.node [v225,v1,v2,v3,v4,v229,v5] (.node [v225,v226,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1096,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1097,v0,v1,v2,v3,v4,v5] (.node [v1098,v0,v1,v2,v3,v4,v5] (.node [v75,v0,v2,v3,v4,v5,v240] (.node [v75,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1099,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v476,v0,v1,v2,v3,v4,v5] (.node [v1100,v0,v1,v2,v3,v4,v5] (.node [v1101,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v83,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v1102,v0,v1,v2,v3,v4,v5] (.node [v1103,v0,v1,v2,v3,v4,v5] (.node [v89,v0,v1,v2,v3,v4] (.node [v89,v0,v15,v1,v2,v3,v4] (.node [v83,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1104,v0,v1,v2,v3,v4,v5] (.node [v89,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v91,v0,v1,v2,v3,v4] (.node [v91,v0,v31,v1,v2,v3,v4] (.node [v1105,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v91,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v92,v56,v1,v2,v3,v4] (.node [v495,v0,v1,v2,v3,v4,v5] (.node [v495,v56,v0,v1,v2,v3,v4] (.node [v1106,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v92,v56,v0,v1,v2,v3,v4] .nil .nil)) (.node [v92,v0,v31,v1,v2,v4,v5] (.node [v92,v0,v214,v1,v2,v4,v5] (.node [v92,v56,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v92,v0,v1,v55,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v1107,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v87,v1,v186,v3,v4,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v218,v0,v1,v55,v3,v4] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v323,v56,v0,v1,v2,v3,v4] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v228,v0,v1,v2,v3,v229,v5] (.node [v1108,v0,v1,v2,v3,v4,v5] (.node [v501,v0,v1,v2,v3,v4,v5] (.node [v92,v246,v1,v2,v3,v4,v5] (.node [v92,v223,v1,v2,v3,v4,v5] (.node [v92,v0,v1,v2,v230,v4,v5] .nil .nil) .nil) (.node [v92,v1,v2,v230,v4,v5] (.node [v92,v1,v2,v3,v230,v4,v5] .nil .nil) .nil)) (.node [v1109,v0,v1,v2,v3,v4,v5] (.node [v500,v0,v1,v2,v3,v4,v5] (.node [v1110,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v503,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v228,v56,v0,v1,v2,v3,v4] (.node [v504,v0,v1,v2,v3,v4,v5] (.node [v499,v0,v1,v2,v3,v4,v5] (.node [v502,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v507,v0,v1,v2,v3,v4,v5] (.node [v507,v56,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v228,v0,v1,v55,v2,v3,v4] (.node [v228,v0,v15,v1,v2,v3,v5] (.node [v228,v0,v208,v1,v2,v3,v5] .nil .nil) .nil) (.node [v228,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v512,v0,v1,v2,v3,v4,v5] (.node [v1111,v0,v1,v2,v3,v4,v5] (.node [v1112,v0,v1,v2,v3,v4,v5] (.node [v228,v1,v2,v3,v229,v5] (.node [v228,v1,v2,v3,v4,v229,v5] .nil .nil) .nil) (.node [v1113,v0,v1,v2,v3,v4,v5] (.node [v511,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1114,v0,v1,v2,v3,v4,v5] (.node [v509,v0,v1,v2,v3,v4,v5] (.node [v510,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1115,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v56,v0,v112,v1,v2,v3,v4] (.node [v56,v0,v223,v1,v2,v3,v4] (.node [v56,v0,v0,v1,v2,v3,v4] (.node [v56,v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v0,v62,v1,v2,v3,v4] .nil .nil)) (.node [v56,v0,v208,v1,v2,v3,v4] (.node [v56,v0,v368,v1,v2,v3,v4] (.node [v56,v0,v214,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v0,v342,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v56,v0,v1,v2,v3,v4,v239] (.node [v56,v0,v1,v2,v237,v3,v4] (.node [v56,v0,v1,v102,v2,v3,v4] (.node [v56,v0,v31,v1,v2,v3,v4] (.node [v56,v0,v468,v1,v2,v3,v4] (.node [v56,v0,v226,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v0,v417,v1,v2,v3,v4] (.node [v56,v0,v15,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v447,v3,v4] (.node [v56,v0,v1,v55,v2,v3,v4] (.node [v56,v0,v1,v238,v2,v3,v4] .nil .nil) .nil) (.node [v56,v0,v1,v2,v186,v3,v4] .nil .nil))) (.node [v56,v0,v1,v2,v3,v363,v4] (.node [v56,v0,v1,v2,v3,v496,v4] (.node [v56,v0,v1,v2,v389,v3,v4] (.node [v56,v0,v1,v2,v13,v3,v4] .nil .nil) .nil) (.node [v56,v0,v1,v2,v3,v236,v4] (.node [v56,v0,v1,v2,v3,v230,v4] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v3,v4,v229] (.node [v56,v0,v1,v2,v3,v4,v149] (.node [v56,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v56,v0,v1,v2,v3,v4,v146] .nil .nil)))) (.node [v56,v214,v1,v2,v3,v4] (.node [v56,v0,v1,v2,v3,v4,v431] (.node [v56,v0,v1,v2,v3,v4,v536] (.node [v56,v0,v1,v2,v3,v4,v5] (.node [v56,v0,v1,v2,v3,v4,v143] .nil .nil) .nil) (.node [v56,v0,v1,v2,v3,v4,v418] (.node [v56,v0,v1,v2,v3,v4,v148] .nil .nil) .nil)) (.node [v56,v0,v1,v2,v3,v4,v224] (.node [v56,v0,v1,v2,v3,v4,v366] (.node [v56,v0,v1,v2,v3,v4,v391] .nil .nil) .nil) (.node [v56,v0,v1,v2,v3,v4,v240] .nil .nil))) (.node [v99,v0,v1,v2,v3,v4] (.node [v56,v1,v2,v3,v4,v536] (.node [v56,v1,v2,v3,v4,v5,v536] (.node [v56,v214,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v99,v0,v226,v1,v2,v3,v4] .nil .nil)) (.node [v227,v0,v1,v2,v3,v4,v5] (.node [v231,v0,v1,v2,v3,v4,v5] (.node [v99,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v233,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v56,v0,v246,v1,v2,v3,v4] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v151,v1,v2,v3,v4,v5] (.node [v0,v0,v1,v2,v3,v4,v5] (.node [v36,v1,v2,v3,v4,v5,v391] (.node [v234,v0,v1,v2,v3,v4,v5] (.node [v232,v0,v1,v2,v3,v4,v5] (.node [v97,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v36,v1,v2,v3,v4,v5] (.node [v36,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v76,v1,v2,v3,v4,v5] (.node [v76,v0,v1,v2,v3,v4,v5] (.node [v217,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v76,v1,v2,v3,v4,v5,v240] .nil .nil))) (.node [v0,v247,v1,v2,v3,v4,v5] (.node [v0,v1116,v1,v2,v3,v4,v5] (.node [v0,v1117,v1,v2,v3,v4,v5] (.node [v0,v1118,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v185,v1,v2,v3,v4,v5] (.node [v0,v524,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v151,v208,v1,v2,v3,v4] (.node [v0,v248,v1,v2,v3,v4,v5] (.node [v0,v249,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v151,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v521,v1,v2,v3,v4,v5] (.node [v0,v167,v214,v1,v2,v3,v4] (.node [v0,v1119,v1,v2,v3,v4,v5] (.node [v0,v522,v1,v2,v3,v4,v5] (.node [v0,v523,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1120,v1,v2,v3,v4,v5] (.node [v0,v343,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v526,v1,v2,v3,v4,v5] (.node [v0,v167,v1,v2,v3,v4,v5] (.node [v0,v167,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v525,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1121,v1,v2,v3,v4,v5] (.node [v0,v1122,v1,v2,v3,v4,v5] (.node [v0,v1123,v1,v2,v3,v4,v5] (.node [v0,v369,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1124,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v154,v1,v2,v3,v4] (.node [v0,v154,v223,v1,v2,v3,v4] (.node [v0,v1125,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v154,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v112,v1,v55,v3,v4] (.node [v0,v223,v1,v2,v3,v4,v5] (.node [v0,v1126,v1,v2,v3,v4,v5] (.node [v0,v403,v1,v2,v3,v4,v5] (.node [v0,v1127,v1,v2,v3,v4,v5] (.node [v0,v1128,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1129,v1,v2,v3,v4,v5] (.node [v0,v1130,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1131,v1,v2,v3,v4,v5] (.node [v0,v406,v1,v2,v3,v4,v5] (.node [v0,v406,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v0,v223,v1,v55,v2,v3,v4] .nil .nil))) (.node [v0,v1132,v1,v2,v3,v4,v5] (.node [v0,v62,v1,v2,v3,v4,v5] (.node [v0,v62,v1,v2,v3,v4] (.node [v0,v223,v1,v2,v3,v4,v164] .nil .nil) .nil) (.node [v0,v1133,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v112,v31,v2,v3,v4,v5] (.node [v0,v599,v1,v2,v3,v4,v5] (.node [v0,v599,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v0,v112,v1,v55,v2,v3,v4] .nil .nil)))) (.node [v0,v594,v1,v2,v3,v4,v5] (.node [v0,v1134,v1,v2,v3,v4,v5] (.node [v0,v112,v1,v237,v3,v4,v5] (.node [v0,v112,v1,v2,v3,v4,v5] (.node [v0,v112,v1,v55,v3,v4,v5] .nil .nil) .nil) (.node [v0,v112,v237,v3,v4,v5] (.node [v0,v112,v2,v237,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v605,v1,v2,v3,v4,v5] (.node [v0,v1135,v1,v2,v3,v4,v5] (.node [v0,v603,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1136,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1137,v1,v2,v3,v4,v5] (.node [v0,v1138,v1,v2,v3,v4,v5] (.node [v0,v609,v1,v2,v3,v4,v5] (.node [v0,v610,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1139,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v214,v1,v2,v3,v4,v160] (.node [v0,v214,v1,v2,v3,v4,v5] (.node [v0,v214,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v0,v368,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v527,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v97,v0,v1,v2,v3,v4] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v245,v1,v2,v3,v4,v5] (.node [v0,v52,v1,v2,v3,v4,v5] (.node [v0,v342,v1,v2,v3,v4,v5] (.node [v0,v208,v1,v55,v2,v3,v4] (.node [v0,v1140,v1,v2,v3,v4,v5] (.node [v0,v1141,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v208,v1,v2,v3,v4,v157] (.node [v0,v208,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v246,v1,v2,v3,v4,v5] (.node [v0,v246,v1,v55,v2,v3,v4] (.node [v0,v1142,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v250,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v78,v1,v2,v3,v4,v5] (.node [v0,v226,v1,v2,v3,v4,v5] (.node [v0,v226,v1,v55,v2,v3,v4] (.node [v0,v251,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1143,v1,v2,v3,v4,v5] (.node [v0,v226,v1,v2,v3,v4,v166] .nil .nil) .nil)) (.node [v0,v530,v1,v2,v3,v4,v5] (.node [v0,v531,v1,v2,v3,v4,v5] (.node [v0,v1144,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v529,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v31,v15,v2,v3,v4,v5] (.node [v0,v1145,v1,v2,v3,v4,v5] (.node [v0,v1146,v1,v2,v3,v4,v5] (.node [v0,v1147,v1,v2,v3,v4,v5] (.node [v0,v468,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1148,v1,v2,v3,v4,v5] (.node [v0,v1149,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1150,v1,v2,v3,v4,v5] (.node [v0,v1151,v1,v2,v3,v4,v5] (.node [v0,v1152,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1153,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v31,v1,v2,v236,v4,v5] (.node [v0,v31,v1,v2,v3,v4,v5] (.node [v0,v31,v1,v2,v13,v4,v5] (.node [v0,v31,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v0,v31,v1,v2,v3,v4,v90] .nil .nil)) (.node [v0,v1154,v1,v2,v3,v4,v5] (.node [v0,v31,v2,v236,v4,v5] (.node [v0,v31,v2,v3,v236,v4,v5] .nil .nil) .nil) (.node [v0,v1155,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v471,v1,v2,v3,v4,v5] (.node [v0,v15,v1,v2,v3,v4,v18] (.node [v0,v1156,v1,v2,v3,v4,v5] (.node [v0,v1157,v1,v2,v3,v4,v5] (.node [v0,v1158,v1,v2,v3,v4,v5] (.node [v0,v381,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1159,v1,v2,v3,v4,v5] (.node [v0,v1160,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v15,v1,v2,v13,v3,v5] (.node [v0,v15,v1,v55,v2,v3,v4] (.node [v0,v1161,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v15,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v469,v1,v2,v3,v4,v5] (.node [v0,v15,v2,v3,v146,v5] (.node [v0,v15,v2,v3,v4,v146,v5] (.node [v0,v15,v1,v2,v3,v146,v5] .nil .nil) .nil) (.node [v0,v337,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1162,v1,v2,v3,v4,v5] (.node [v0,v1163,v1,v2,v3,v4,v5] (.node [v0,v355,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v949,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1164,v1,v2,v3,v4,v5] (.node [v0,v417,v1,v2,v3,v4,v5] (.node [v0,v8,v2,v3,v4,v143,v5] (.node [v0,v8,v1,v2,v3,v4,v5] (.node [v0,v1165,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v417,v1,v55,v2,v3,v4] (.node [v0,v8,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v417,v2,v3,v4,v418] (.node [v0,v417,v2,v3,v4,v5,v418] (.node [v0,v417,v1,v2,v3,v4,v418] .nil .nil) .nil) (.node [v0,v1166,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v197,v1,v2,v3,v4,v5] (.node [v0,v125,v1,v2,v3,v4,v5] (.node [v0,v1167,v1,v2,v3,v4,v5] (.node [v0,v1168,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v640,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v74,v1,v2,v3,v4,v5] (.node [v0,v639,v1,v2,v3,v4,v5] (.node [v0,v168,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v74,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v470,v1,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v1169,v2,v3,v4,v5] (.node [v0,v1,v1170,v2,v3,v4,v5] (.node [v0,v1,v264,v2,v3,v4,v5] (.node [v0,v1,v1171,v2,v3,v4,v5] (.node [v0,v1,v1172,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1173,v2,v3,v4,v5] (.node [v0,v1,v1174,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v182,v2,v3,v4,v5] (.node [v0,v1,v1175,v2,v3,v4,v5] (.node [v0,v1,v1176,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v347,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v1177,v2,v3,v4,v5] (.node [v0,v1,v1178,v2,v3,v4,v5] (.node [v0,v1,v346,v2,v3,v4,v5] (.node [v0,v1,v1179,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v377,v2,v3,v4,v5] (.node [v0,v1,v1180,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1181,v2,v3,v4,v5] (.node [v0,v1,v376,v2,v3,v4,v5] (.node [v0,v1,v1182,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1183,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v651,v2,v3,v4,v5] (.node [v0,v1,v410,v2,v3,v4,v5] (.node [v0,v1,v1184,v2,v3,v4,v5] (.node [v0,v1,v1185,v2,v3,v4,v5] (.node [v0,v1,v1186,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v411,v2,v3,v4,v5] (.node [v0,v1,v1187,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1188,v2,v3,v4,v5] (.node [v0,v1,v1189,v2,v3,v4,v5] (.node [v0,v1,v1190,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v651,v55,v2,v3,v4] .nil .nil))) (.node [v0,v1,v102,v4,v5,v240] (.node [v0,v1,v102,v2,v4,v5,v240] (.node [v0,v1,v102,v2,v3,v4,v5] (.node [v0,v1,v102,v55,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v102,v3,v4,v5,v240] .nil .nil)) (.node [v0,v1,v1191,v2,v3,v4,v5] (.node [v0,v1,v1192,v2,v3,v4,v5] (.node [v0,v1,v655,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1193,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v659,v2,v3,v4,v5] (.node [v0,v1,v238,v3,v4,v239,v5] (.node [v0,v1,v656,v2,v3,v4,v5] (.node [v0,v1,v1194,v2,v3,v4,v5] (.node [v0,v1,v1195,v2,v3,v4,v5] (.node [v0,v1,v1196,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v656,v55,v2,v3,v4] (.node [v0,v1,v653,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v238,v2,v3,v4,v5] (.node [v0,v1,v238,v2,v13,v3,v5] (.node [v0,v1,v238,v55,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v238,v2,v3,v239,v5] .nil .nil))) (.node [v0,v1,v1197,v2,v3,v4,v5] (.node [v0,v1,v657,v2,v3,v4,v5] (.node [v0,v1,v1198,v2,v3,v4,v5] (.node [v0,v1,v238,v3,v239,v5] .nil .nil) .nil) (.node [v0,v1,v1199,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v661,v2,v3,v4,v5] (.node [v0,v1,v1200,v2,v3,v4,v5] (.node [v0,v1,v1201,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v660,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v55,v2,v3,v363,v4] (.node [v0,v1,v55,v2,v237,v3,v4] (.node [v0,v1,v55,v2,v450,v3,v4] (.node [v0,v1,v55,v2,v2,v3,v4] (.node [v0,v1,v55,v55,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v55,v2,v600,v3,v4] (.node [v0,v1,v55,v2,v186,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v55,v2,v3,v230,v4] (.node [v0,v1,v55,v2,v389,v3,v4] (.node [v0,v1,v55,v2,v13,v3,v4] .nil .nil) .nil) (.node [v0,v1,v55,v2,v3,v236,v4] .nil .nil))) (.node [v0,v1,v55,v2,v3,v4,v239] (.node [v0,v1,v55,v2,v3,v4,v146] (.node [v0,v1,v55,v2,v3,v4,v229] (.node [v0,v1,v55,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v55,v2,v3,v4,v141] .nil .nil)) (.node [v0,v1,v55,v2,v3,v4,v536] (.node [v0,v1,v55,v2,v3,v4,v5] (.node [v0,v1,v55,v2,v3,v4,v143] .nil .nil) .nil) (.node [v0,v1,v55,v2,v3,v4,v418] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v1202,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v74,v2,v3,v4,v5,v240] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v1203,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v64,v3,v4,v5] (.node [v0,v1,v284,v2,v3,v4,v5] (.node [v0,v1,v55,v3,v4,v5,v431] (.node [v0,v1,v55,v2,v3,v4,v366] (.node [v0,v1,v55,v2,v3,v4,v391] (.node [v0,v1,v55,v2,v3,v4,v128] .nil .nil) .nil) (.node [v0,v1,v55,v2,v3,v4,v240] (.node [v0,v1,v55,v2,v3,v4,v224] .nil .nil) .nil)) (.node [v0,v1,v77,v2,v3,v4,v5] (.node [v0,v1,v77,v2,v3,v4] (.node [v0,v1,v55,v3,v4,v431] .nil .nil) .nil) (.node [v0,v1,v285,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v86,v3,v4,v5] (.node [v0,v1,v98,v2,v3,v4] (.node [v0,v1,v286,v2,v3,v4,v5] (.node [v0,v1,v283,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v86,v2,v3,v4,v5] (.node [v0,v1,v98,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v371,v2,v3,v4,v5] (.node [v0,v1,v287,v2,v3,v4,v5] (.node [v0,v1,v86,v3,v4,v5,v418] .nil .nil) .nil) (.node [v0,v1,v64,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v71,v3,v4] (.node [v0,v1,v2,v665,v3,v4,v5] (.node [v0,v1,v2,v1204,v3,v4,v5] (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v64,v3,v4,v5,v224] .nil .nil) .nil) (.node [v0,v1,v2,v1205,v3,v4,v5] (.node [v0,v1,v2,v1206,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v291,v3,v4,v5] (.node [v0,v1,v2,v292,v3,v4,v5] (.node [v0,v1,v2,v187,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v290,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v349,v3,v4,v5] (.node [v0,v1,v2,v666,v3,v4,v5] (.node [v0,v1,v2,v667,v3,v4,v5] (.node [v0,v1,v2,v71,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1207,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v107,v3,v4] (.node [v0,v1,v2,v1208,v3,v4,v5] (.node [v0,v1,v2,v1209,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v107,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v153,v186,v3,v4] (.node [v0,v1,v2,v1210,v3,v4,v5] (.node [v0,v1,v2,v161,v3,v4] (.node [v0,v1,v2,v440,v3,v4,v5] (.node [v0,v1,v2,v669,v3,v4,v5] (.node [v0,v1,v2,v670,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1211,v3,v4,v5] (.node [v0,v1,v2,v1212,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1213,v3,v4,v5] (.node [v0,v1,v2,v671,v3,v4,v5] (.node [v0,v1,v2,v161,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v940,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1214,v3,v4,v5] (.node [v0,v1,v2,v1215,v3,v4,v5] (.node [v0,v1,v2,v1216,v3,v4,v5] (.node [v0,v1,v2,v1217,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1218,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1219,v3,v4,v5] (.node [v0,v1,v2,v1220,v3,v4,v5] (.node [v0,v1,v2,v1221,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1222,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v1223,v3,v4,v5] (.node [v0,v1,v2,v454,v3,v4,v5] (.node [v0,v1,v2,v450,v3,v4,v5] (.node [v0,v1,v2,v153,v3,v4,v5] (.node [v0,v1,v2,v153,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v448,v3,v4,v5] (.node [v0,v1,v2,v447,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1224,v3,v4,v5] (.node [v0,v1,v2,v1225,v3,v4,v5] (.node [v0,v1,v2,v186,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1226,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v600,v3,v4,v5] (.node [v0,v1,v2,v106,v3,v4] (.node [v0,v1,v2,v106,v237,v3,v4] (.node [v0,v1,v2,v1227,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v106,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v604,v3,v4,v5] (.node [v0,v1,v2,v602,v3,v4,v5] (.node [v0,v1,v2,v673,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v237,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v658,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v1228,v3,v4,v5] (.node [v0,v1,v2,v1229,v3,v4,v5] (.node [v0,v1,v2,v348,v3,v4,v5] (.node [v0,v1,v2,v13,v3,v143,v5] (.node [v0,v1,v2,v13,v3,v4,v11] (.node [v0,v1,v2,v13,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v13,v143,v5] (.node [v0,v1,v2,v13,v4,v143,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v383,v3,v4,v5] (.node [v0,v1,v2,v356,v3,v4,v5] (.node [v0,v1,v2,v382,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1230,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v389,v3,v4,v5] (.node [v0,v1,v2,v6,v4,v146,v5] (.node [v0,v1,v2,v6,v3,v4,v5] (.node [v0,v1,v2,v1231,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v923,v3,v4,v5] (.node [v0,v1,v2,v6,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v389,v4,v391] (.node [v0,v1,v2,v389,v4,v5,v391] (.node [v0,v1,v2,v389,v3,v4,v391] .nil .nil) .nil) (.node [v0,v1,v2,v1232,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v1233,v3,v4,v5] (.node [v0,v1,v2,v528,v3,v4,v5] (.node [v0,v1,v2,v1234,v3,v4,v5] (.node [v0,v1,v2,v178,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v105,v3,v4,v5] (.node [v0,v1,v2,v103,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v65,v4,v5] (.node [v0,v1,v2,v65,v3,v4,v5] (.node [v0,v1,v2,v754,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v65,v4,v5,v224] .nil .nil))) (.node [v0,v1,v2,v3,v201,v4,v5] (.node [v0,v1,v2,v3,v1235,v4,v5] (.node [v0,v1,v2,v3,v1236,v4,v5] (.node [v0,v1,v2,v3,v1237,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1238,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v275,v4,v5] (.node [v0,v1,v2,v3,v1239,v4,v5] (.node [v0,v1,v2,v3,v1240,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v352,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v159,v4] (.node [v0,v1,v2,v3,v1241,v4,v5] (.node [v0,v1,v2,v3,v1242,v4,v5] (.node [v0,v1,v2,v3,v1243,v4,v5] (.node [v0,v1,v2,v3,v351,v4,v5] (.node [v0,v1,v2,v3,v1244,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v461,v4,v5] (.node [v0,v1,v2,v3,v1245,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1246,v4,v5] (.node [v0,v1,v2,v3,v1247,v4,v5] (.node [v0,v1,v2,v3,v464,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1248,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1249,v4,v5] (.node [v0,v1,v2,v3,v1250,v4,v5] (.node [v0,v1,v2,v3,v941,v4,v5] (.node [v0,v1,v2,v3,v939,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1251,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1252,v4,v5] (.node [v0,v1,v2,v3,v1253,v4,v5] (.node [v0,v1,v2,v3,v1254,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v159,v230,v4] .nil .nil)))) (.node [v0,v1,v2,v3,v626,v4,v5] (.node [v0,v1,v2,v3,v230,v4,v5] (.node [v0,v1,v2,v3,v496,v4,v5] (.node [v0,v1,v2,v3,v532,v4,v5] (.node [v0,v1,v2,v3,v159,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v497,v4,v5] (.node [v0,v1,v2,v3,v498,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v32,v5] (.node [v0,v1,v2,v3,v32,v4,v5] (.node [v0,v1,v2,v3,v32,v236,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v624,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v627,v4,v5] (.node [v0,v1,v2,v3,v1255,v4,v5] (.node [v0,v1,v2,v3,v1256,v4,v5] (.node [v0,v1,v2,v3,v1257,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v625,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v363,v4,v366] (.node [v0,v1,v2,v3,v363,v4,v5] (.node [v0,v1,v2,v3,v236,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v363,v5,v366] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1258,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v1259,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1260,v5] (.node [v0,v1,v2,v3,v66,v5,v224] (.node [v0,v1,v2,v3,v777,v4,v5] (.node [v0,v1,v2,v3,v1261,v4,v5] (.node [v0,v1,v2,v3,v174,v4,v5] (.node [v0,v1,v2,v3,v1262,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v176,v4,v5] (.node [v0,v1,v2,v3,v1263,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v66,v4,v5] (.node [v0,v1,v2,v3,v776,v4,v5] (.node [v0,v1,v2,v3,v1264,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v66,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v272,v5] (.node [v0,v1,v2,v3,v73,v5,v240] (.node [v0,v1,v2,v3,v73,v5] (.node [v0,v1,v2,v3,v73,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v204,v5] (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v378,v5] (.node [v0,v1,v2,v3,v4,v1265,v5] (.node [v0,v1,v2,v3,v4,v1266,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1267,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1268,v5] (.node [v0,v1,v2,v3,v4,v1269,v5] (.node [v0,v1,v2,v3,v4,v1270,v5] (.node [v0,v1,v2,v3,v4,v1271,v5] (.node [v0,v1,v2,v3,v4,v1272,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1273,v5] (.node [v0,v1,v2,v3,v4,v1274,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v466,v5] (.node [v0,v1,v2,v3,v4,v1275,v5] (.node [v0,v1,v2,v3,v4,v1276,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1277,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v155] (.node [v0,v1,v2,v3,v4,v1278,v5] (.node [v0,v1,v2,v3,v4,v1279,v5] (.node [v0,v1,v2,v3,v4,v1280,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1281,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v533,v5] (.node [v0,v1,v2,v3,v4,v155,v5] (.node [v0,v1,v2,v3,v4,v155,v229] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v149,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v239,v5] (.node [v0,v1,v2,v3,v4,v1282,v5] (.node [v0,v1,v2,v3,v4,v1283,v5] (.node [v0,v1,v2,v3,v4,v1284,v5] (.node [v0,v1,v2,v3,v4,v1285,v5] (.node [v0,v1,v2,v3,v4,v229,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1286,v5] (.node [v0,v1,v2,v3,v4,v1287,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1288,v5] (.node [v0,v1,v2,v3,v4,v632,v5] (.node [v0,v1,v2,v3,v4,v1289,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1290,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v70,v239] (.node [v0,v1,v2,v3,v4,v1291,v5] (.node [v0,v1,v2,v3,v4,v146,v5] (.node [v0,v1,v2,v3,v4,v631,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v70] .nil .nil)) (.node [v0,v1,v2,v3,v4,v141,v5] (.node [v0,v1,v2,v3,v4,v672,v5] (.node [v0,v1,v2,v3,v4,v70,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v10,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v79,v5] (.node [v0,v1,v2,v3,v4,v1292,v5] (.node [v0,v1,v2,v3,v4,v1293,v5] (.node [v0,v1,v2,v3,v4,v1294,v5] (.node [v0,v1,v2,v3,v4,v1295,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v143,v5] (.node [v0,v1,v2,v3,v4,v747,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v165,v224] (.node [v0,v1,v2,v3,v4,v165,v5] (.node [v0,v1,v2,v3,v4,v165] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v79] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1296] (.node [v0,v1,v2,v3,v4,v5,v5] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v79,v240] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1297] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1298] (.node [v0,v1,v2,v3,v4,v5,v1299] (.node [v0,v1,v2,v3,v4,v5,v1300] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1301] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v17,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v18] (.node [v0,v1,v2,v3,v4,v5,v1302] (.node [v0,v1,v2,v3,v4,v5,v80] (.node [v0,v1,v2,v3,v4,v5,v163] (.node [v0,v1,v2,v3,v4,v5,v1303] (.node [v0,v1,v2,v3,v4,v5,v1304] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v72] (.node [v0,v1,v2,v3,v4,v5,v108] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1305] (.node [v0,v1,v2,v3,v4,v5,v1306] (.node [v0,v1,v2,v3,v4,v5,v1307] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1308] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v668] (.node [v0,v1,v2,v3,v4,v5,v537] (.node [v0,v1,v2,v3,v4,v5,v1309] (.node [v0,v1,v2,v3,v4,v5,v538] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v164] (.node [v0,v1,v2,v3,v4,v5,v536] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v166] (.node [v0,v1,v2,v3,v4,v5,v157] (.node [v0,v1,v2,v3,v4,v5,v160] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v90] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v391] (.node [v0,v1,v2,v3,v4,v5,v431] (.node [v0,v1,v2,v3,v4,v5,v1310] (.node [v0,v1,v2,v3,v4,v5,v418] (.node [v0,v1,v2,v3,v4,v5,v148] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v676] (.node [v0,v1,v2,v3,v4,v5,v1311] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v11] (.node [v0,v1,v2,v3,v4,v5,v1312] (.node [v0,v1,v2,v3,v4,v5,v1313] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v128] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v224] (.node [v0,v1,v2,v3,v4,v5,v1314] (.node [v0,v1,v2,v3,v4,v5,v366] (.node [v0,v1,v2,v3,v4,v5,v1315] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1316] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1317] (.node [v0,v1,v2,v3,v4,v5,v1318] (.node [v0,v1,v2,v3,v4,v5,v240] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1319] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v418,v391] (.node [v0,v1,v2,v3,v4,v163] (.node [v0,v1,v2,v3,v4,v5,v1320] (.node [v0,v1,v2,v3,v4,v5,v1321] (.node [v0,v1,v2,v3,v4,v5,v1322] (.node [v0,v1,v2,v3,v4,v5,v1323] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1324] (.node [v0,v1,v2,v3,v4,v5,v1325] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v1326] (.node [v0,v1,v2,v3,v4,v5,v1327] (.node [v0,v1,v2,v3,v4,v5,v1328] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1329] .nil .nil))) (.node [v0,v1,v2,v3,v4,v160] (.node [v0,v1,v2,v3,v4,v80] (.node [v0,v1,v2,v3,v4,v72] (.node [v0,v1,v2,v3,v4,v108] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v164] .nil .nil)) (.node [v0,v1,v2,v3,v4,v90] (.node [v0,v1,v2,v3,v4,v166] (.node [v0,v1,v2,v3,v4,v157] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v18] .nil .nil)))) (.node [v208,v1,v2,v3,v4,v229,v5] (.node [v0,v1,v3,v4,v239,v5,v240] (.node [v0,v1,v2,v3,v4,v391,v366] (.node [v0,v1,v2,v3,v4,v11] (.node [v0,v1,v2,v3,v4,v418,v366] .nil .nil) .nil) (.node [v0,v1,v3,v4,v10,v5] (.node [v0,v1,v13,v3,v4,v10,v5] .nil .nil) .nil)) (.node [v214,v246,v1,v2,v3,v4,v5] (.node [v223,v1,v2,v186,v3,v4,v5] (.node [v223,v214,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v214,v1,v2,v3,v230,v4,v5] .nil .nil))) (.node [v78,v1,v2,v3,v4,v5] (.node [v52,v1,v2,v3,v4,v5,v391] (.node [v52,v1,v2,v3,v4,v5] (.node [v246,v1,v2,v3,v4,v5,v536] .nil .nil) .nil) (.node [v226,v1,v2,v3,v4,v5,v224] .nil .nil)) (.node [v1,v2,v3,v4,v17,v5] (.node [v15,v1,v2,v3,v4,v17,v5] (.node [v78,v1,v2,v3,v4,v5,v240] .nil .nil) .nil) (.node [v1,v2,v3,v4,v229,v5,v224] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1330] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1331] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v363,v366] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v55,v2,v3,v4,v431] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v92,v0,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v220,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v1,v2,v3,v4,v5] (.node [v34,v0,v1,v2,v3,v4,v5] (.node [v262,v0,v1,v2,v3,v4,v5] (.node [v20,v0,v1,v2,v3,v4,v5] (.node [v20,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v34,v0,v1,v2,v3,v4] .nil .nil)) (.node [v319,v0,v1,v2,v3,v4,v5] (.node [v317,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v207,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v213,v0,v1,v2,v3,v4,v5] (.node [v209,v0,v1,v2,v3,v4,v5] (.node [v211,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v323,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v210,v0,v1,v2,v3,v4,v5] (.node [v215,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v318,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v87,v0,v1,v2,v3,v4,v5] (.node [v212,v0,v1,v2,v3,v4,v5] (.node [v222,v0,v1,v2,v3,v4,v5] (.node [v63,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v218,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v221,v0,v1,v2,v3,v4,v5] (.node [v277,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v219,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v225,v0,v1,v2,v3,v4,v5] (.node [v206,v0,v1,v2,v3,v4,v5] (.node [v216,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v268,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v228,v0,v1,v2,v3,v4,v5] (.node [v92,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v56,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v13,v3,v4,v5] (.node [v0,v15,v1,v2,v3,v4,v5] (.node [v0,v208,v1,v2,v3,v4,v5] (.node [v0,v112,v1,v2,v3,v4,v5] (.node [v0,v223,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v214,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v226,v1,v2,v3,v4,v5] (.node [v0,v246,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v31,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v55,v2,v3,v4] (.node [v0,v1,v102,v2,v3,v4,v5] (.node [v0,v417,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v238,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v186,v3,v4,v5] (.node [v0,v1,v55,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v237,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v143,v5] (.node [v0,v1,v2,v3,v363,v4,v5] (.node [v0,v1,v2,v3,v230,v4,v5] (.node [v0,v1,v2,v389,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v236,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v146,v5] (.node [v0,v1,v2,v3,v4,v229,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v239,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v391] (.node [v0,v1,v2,v3,v4,v5,v418] (.node [v0,v1,v2,v3,v4,v5,v536] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v431] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v224] (.node [v0,v1,v2,v3,v4,v5,v366] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v240] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v56,v0,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123241

open PEqualNP.Outside.L_meta_123241 in
theorem PEqualNP.Outside.L_meta_123241 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4007717024 * 2 ^ 32 + 4005611520) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

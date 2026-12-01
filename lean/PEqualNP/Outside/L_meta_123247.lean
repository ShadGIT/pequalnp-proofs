import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123247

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

def v0 : W := 0x63c63ffdc7c7c7234436d946c6c6
def v1 : W := 0xbc79c7e278f8ff387185e070f0b5
def v2 : W := 0xc07ff8ff80fff8c02b68b780ade8
def v3 : W := 0xff81ff03ff00ffd680fb03ad005b
def v4 : W := 0xfffe0003ffff00edde0002db5b00
def v5 : W := 0xfffffffc000000ffffdf6c000000
def v6 : W := 0xa3b9c70247383fe36f5e6ec66b2e
def v7 : W := 0xfffe38ffffff00edde0002db5b00
def v8 : W := 0xfffff8ffffff38edff4826db7b28
def v9 : W := 0xffffff03ffffffd68afb03ad095b
def v10 : W := 0xbc79c70278f8ff38508100705011
def v11 : W := 0xfffff8fffffff8c4ab68b789ade8
def v12 : W := 0xffffffffffff00ffffdf6edb5b00
def v13 : W := 0x3f81f8fc7f00f82df568b55bf6e8
def v14 : W := 0x63c63ffdc7c70723441648464206
def v15 : W := 0x9c383ffe3838c7ce9a36db9d9dc6
def v16 : W := 0xc07ff8ff80ff38c02b4826802928
def v17 : W := 0xff81c703ff00ffd4808102a90011
def v18 : W := 0xfffe3fffffffc72b5436d956d6c6
def v19 : W := 0xa3b9c7024738ffe36f7effc6efee
def v20 : W := 0xfffe3fffffff07efde164adf5b06
def v21 : W := 0xffffc7e3ffffff397585e072f2b5
def v22 : W := 0x380fff80000209380ade8
def v23 : W := 0x3ffe07fc7fff0716ab93b42dadb3
def v24 : W := 0x1c7c7c70000209146c6c6
def v25 : W := 0x43f838e187f800eef17ee3ddf0ee
def v26 : W := 0x7fff0000ffff3b5efb01765b5b
def v27 : W := 0x7f00f8000020915bf6e8
def v28 : W := 0xf80000209100a4e8
def v29 : W := 0xc7000020910484c6
def v30 : W := 0x180c7c0000020910084c0
def v31 : W := 0x4387c7e18707ffd5af85e2ababb5
def v32 : W := 0xdfbff81fbf3f381b35b339363673
def v33 : W := 0x9c47c0fe38c738f5c4cddaebc69d
def v34 : W := 0x7c063f1df80707f85aed57f05d5d
def v35 : W := 0x23838c7000020939d9dc6
def v36 : W := 0x3f8ffff00002093f0fdfd
def v37 : W := 0x3c7ffff00002093c6efee
def v38 : W := 0x3ffffff0000209176f6f7
def v39 : W := 0x3ffffc700002093dfdfc6
def v40 : W := 0x3ffc7ff00002093efc6df
def v41 : W := 0x3fffff800002093dbffe8
def v42 : W := 0x3ffc00000002001648000000
def v43 : W := 0x3ffffff00002093adadfb
def v44 : W := 0x3ffc0000c7020036d90484c6
def v45 : W := 0x9c380002383800cc9a0002991900
def v46 : W := 0x1ffffffff001221df6edb5b00
def v47 : W := 0x1fffc0000001221df6c000000
def v48 : W := 0x1f8fc0000f8002168b500a4e8
def v49 : W := 0x3f81f8fc7f00002df548245b5200
def v50 : W := 0x3f8000007f00002dd400005b5200
def v51 : W := 0x1f8fc00000000214824000000
def v52 : W := 0x9c383ffe383800ce9a164a991900
def v53 : W := 0x3f8000007f00f82dd420915bf6e8
def v54 : W := 0x1fffc0000ff1221b7f924a4f7
def v55 : W := 0x1fffc0000ff1221fbb524a4fb
def v56 : W := 0x7ff8fc00fff8002b68b500ade8
def v57 : W := 0x7e00fc00ffff297f246d765b5b
def v58 : W := 0x7e00fc00ff00297504f852f6a4
def v59 : W := 0x7e00e000ff00297f04e052fba4
def v60 : W := 0x7e00ffff00ff297f246fad005b
def v61 : W := 0x43863801870700c78e7a038f0b4a
def v62 : W := 0x7ffffc0000003b7fdf6c000000
def v63 : W := 0x63c63ffc00000023441648000000
def v64 : W := 0xfffffffc00ff00ffffdf6c525b00
def v65 : W := 0xff81fffc000000d6a1df6c000000
def v66 : W := 0xc07ff8fc000000c02b4824000000
def v67 : W := 0xffffffffff0000ffffdf6e890000
def v68 : W := 0x9c3800023838c7cc9a20939d9dc6
def v69 : W := 0x3f81ff007f00ff1680fb012d005b
def v70 : W := 0x3f8007007f00073b549748765217
def v71 : W := 0x238007004700c7234436d946c6c6
def v72 : W := 0x8039c002003838c02b4826802928
def v73 : W := 0x2380070047000723441648464206
def v74 : W := 0x8039c0020038f8c02b68b780ade8
def v75 : W := 0x204007e040c0c7204004c040c084
def v76 : W := 0xc07ff8ff80fff8002120b100a4e0
def v77 : W := 0xfffe0003ffff0029540000525200
def v78 : W := 0x23800701c7c7c7234436d946c6c6
def v79 : W := 0x8039c00380fff8c02b68b780ade8
def v80 : W := 0x3f80070380fff83fd4b7db80ade8
def v81 : W := 0x3f8007007f00f83fd4b7d95bf6e8
def v82 : W := 0x3f81f8fc0000002df54824000000
def v83 : W := 0xfffff8fc000000edff4824000000
def v84 : W := 0x3f81fffc0000003ff5df6c000000
def v85 : W := 0xc07ffffc000000d22bdf6c000000
def v86 : W := 0xfffffffc7f0000ffffdf6c5b5200
def v87 : W := 0xffffffff80ff00ffffdf6e800900
def v88 : W := 0xfffe0003ffff00c48a0002890900
def v89 : W := 0x63c63ffdc7c7c7020032910484c2
def v90 : W := 0x4386381d870700c68a7a178d0d4a
def v91 : W := 0x3f81f8ffffff002df54826db5b00
def v92 : W := 0xbc79c7e278f8ff102181a020a0b1
def v93 : W := 0xc07ff8fc000000e97f4c6c000000
def v94 : W := 0xfffffffc000000d6abdb24000000
def v95 : W := 0xfffffffc7f0007ffffdf6c2d0013
def v96 : W := 0x3ffe07ffff00ff16abb327ad005b
def v97 : W := 0x9c39c002383838d4abc926a92939
def v98 : W := 0x404638fc00000000000000000000
def v99 : W := 0x43fe38fc000000efff5e6c000000
def v100 : W := 0xbc79fffc0000003a71df6c000000
def v101 : W := 0x4386381e78f8ffc78e5a8c70f0b5
def v102 : W := 0x404638fd80c7c0000020910084c0
def v103 : W := 0xe3ffffffc7ffffe36f7effc6efee
def v104 : W := 0xe3fffffe47383fe36f5e6ec66b2e
def v105 : W := 0xa3b9c703c7ffffe36f7effc6efee
def v106 : W := 0x4386381d8707ffc78e5a8eababb5
def v107 : W := 0x4387fffc000000d7afdf6c000000
def v108 : W := 0x43863ffd8707c7030436d90686c6
def v109 : W := 0xfffffffd870700ffffdf6e8b0b00
def v110 : W := 0xfffffffe78f800ffffdf6c505000
def v111 : W := 0x63c607e1c7c7c7214404c042c284
def v112 : W := 0xfffe3fffffff00efde164adb5b00
def v113 : W := 0xfffffffe7800ffffffdf6c200011
def v114 : W := 0x63c60001c7c70021440000424200
def v115 : W := 0x5c4638fc0000001c908100000000
def v116 : W := 0x63c60001c7c7c72144209146c6c6
def v117 : W := 0x63c638fdc7c70021440000424200
def v118 : W := 0xfffe3fffffffc7efde36dbdfdfc6
def v119 : W := 0x63c63ffc000000e7ce5e4c000000
def v120 : W := 0x404638fd80c70000000000000000
def v121 : W := 0xff81ff03ff00ff1200b301240053
def v122 : W := 0xfc7ffffc000000f87bcd64000000
def v123 : W := 0x63c63ffdc7c70723441648464202
def v124 : W := 0x63c63ffdc7c70023441648424200
def v125 : W := 0xfffe0003ffffc7edde2093dfdfc6
def v126 : W := 0x63c63ffc47000723441648464206
def v127 : W := 0x63c63ffdc7070723441648464206
def v128 : W := 0xc07ff8ff80ffffc02b68b784adee
def v129 : W := 0xfffe07e3ffffc7edde04c2dbdb84
def v130 : W := 0x63c63ffdc7c70723441648424204
def v131 : W := 0x63c63ffdc7c7c723441648424200
def v132 : W := 0xc001f8038000f8c0006803800048
def v133 : W := 0xc07ff8fe003838c02b4826802928
def v134 : W := 0xbf81c7027f00ff168093002d0013
def v135 : W := 0xc3fff8fc000000c7af5a2c000000
def v136 : W := 0xbc01c7027800ff10008100200011
def v137 : W := 0xfff80003fff800ecd00002d95000
def v138 : W := 0x7c063f1e78f8fff85acdc470f0b5
def v139 : W := 0xfffffffc780007ffffdf6c705015
def v140 : W := 0xff87ff1fff07ffd68afb17ad0d5b
def v141 : W := 0x9c47c0ffff00fff5c4ed4bad005b
def v142 : W := 0x9c383fffffff00ce9a164adb5b00
def v143 : W := 0xa3b9c70380fff8e36f7eff80ade8
def v144 : W := 0xbc78381e78f8ff2a505a8c70f0b5
def v145 : W := 0xbc39c70278f8ff387185e070f0b5
def v146 : W := 0xbc07c7027807ff110e8100220b11
def v147 : W := 0xbc78000278f80028500000505000
def v148 : W := 0xff800003ff0000c4800002890000
def v149 : W := 0xbc79c70278f8ff10008100200011
def v150 : W := 0xfffff8ffffff00edff4826db5b00
def v151 : W := 0xc07ff8ff80fff8c02b4826800900
def v152 : W := 0xc07e000380fff8c00a209380ade8
def v153 : W := 0xbf81c703ff00ffd680fb03ad005b
def v154 : W := 0xbc79c7e1f807073871a573f05d5d
def v155 : W := 0xc07e000380ff00c00a0002800900
def v156 : W := 0xc07e38ff80ff00c00a0002800900
def v157 : W := 0xfffff8fffffff8edff68b7dbffe8
def v158 : W := 0xc07e070380fff8d20ab7db80ade8
def v159 : W := 0xc07ff80380fff8c00a6803800948
def v160 : W := 0xc07ff8ff80ff00c02b4826800900
def v161 : W := 0xfffff803fffff8edde6803db5b48
def v162 : W := 0xc07ff8fe47383fc02b4826c66b2e
def v163 : W := 0xc07ff8fe00ff38c02b4826802928
def v164 : W := 0xfffe0003fffff8edde2093dbffe8
def v165 : W := 0xc07ff8ff80ff38c02b4826802920
def v166 : W := 0xc07ff8ff80ff38c02b4826800908
def v167 : W := 0xfffe38ffffff00edde4806db5b00
def v168 : W := 0xfffe00007f00f8edde20915bf6e8
def v169 : W := 0xff81ff007fff07d680db902dadb3
def v170 : W := 0xff8000ffff00ffc4a1246fad005b
def v171 : W := 0xff81ff0238c738d680db92ebc69d
def v172 : W := 0xfffe00023838c7edde20939d9dc6
def v173 : W := 0xfffe38ffffff00edde044adb5b00
def v174 : W := 0xfffff803ffff00edde4802db5b00
def v175 : W := 0xffffffffff00ffd6abfb27ad005b
def v176 : W := 0xfffff8ffffff00edde4802db5b00
def v177 : W := 0xfffe3fffffff00edde0442db5b00
def v178 : W := 0xffc7ffffff00ffd680fb03ad005b
def v179 : W := 0xffffff03ff00ffd68afb03ad005b
def v180 : W := 0xfffff8ffff0000c4ab4826890000
def v181 : W := 0xffffff03ffffffffdefb03ff5b5b
def v182 : W := 0x63c63ffdc7c7ff234436d946e6ee
def v183 : W := 0xdfbff81e78f8ff1b3593a870f0b5
def v184 : W := 0xffffffffffffffd6abfbb7adadfb
def v185 : W := 0xffffc703fffffffdde8102fb5b11
def v186 : W := 0xfffe07ffffff07d6ab93b6adadb3
def v187 : W := 0xbc79c7e3bf3f383871a571363673
def v188 : W := 0xfffe07e3ffff00edde0442db5b00
def v189 : W := 0xfffffffe78f8ff3b7597e870f0b5
def v190 : W := 0xff81c703ff00ff10008100200011
def v191 : W := 0xfc7ffffe78f8ff387185e070f0b5
def v192 : W := 0xffffc7e278f8ff397585e070f0b5
def v193 : W := 0xfffe3ffe78f8002b541648505000
def v194 : W := 0xffffc7e3fffffffdff85e2fbfbb5
def v195 : W := 0x7fc63ffc0000003fd49748000000
def v196 : W := 0x63c7fffc0000003365df6c000000
def v197 : W := 0x63c7c001c7c7c73165e9b546c6c6
def v198 : W := 0x63c63ffe47383f2344164ac66b2e
def v199 : W := 0x63fe3ffc0000002b7f166c000000
def v200 : W := 0x9c39c7e23838ff183185e030b0b5
def v201 : W := 0x9c383ffc000000ce9a1648000000
def v202 : W := 0x9c39fffc000000debbdf6c000000
def v203 : W := 0xfffffffe383800ffffdf6e991900
def v204 : W := 0xfffe3ffc000000efde1648000000
def v205 : W := 0xfffffffdc7c700ffffdf6c424200
def v206 : W := 0x9c39c001c7c7c7dcbbe9b546c6c6
def v207 : W := 0xfffffffe380038ffffdf6ea90019
def v208 : W := 0xffc7fffc000000f7c4df48000000
def v209 : W := 0xbc39c7027838ff18318120303031
def v210 : W := 0xbc7fc7fe78ffff397585f872f6b5
def v211 : W := 0xa3b9c701c7c7c7e36f7efd46c6c6
def v212 : W := 0xfffffffc470007ffffdf6c464206
def v213 : W := 0xe3fffffc000000e36f5e6c000000
def v214 : W := 0xdc7ff8fc000000dcbbc924000000
def v215 : W := 0xfffffffe47383fffffdf6ec66b2e
def v216 : W := 0xfffffffe003838ffffdf6e802928
def v217 : W := 0xfffffffc0000003b759768000000
def v218 : W := 0xfffffffe383838ffffdf6c303031
def v219 : W := 0xffffffffffffff3b75b7f976f6f7
def v220 : W := 0xfffff81fffff383b75b339767673
def v221 : W := 0x9c39c0023838c7dcbbe9b79d9dc6
def v222 : W := 0xc0000020910084c0
def v223 : W := 0xfffe0002383800edde0002991900
def v224 : W := 0x9c39c002383800dcbbc926991900
def v225 : W := 0x3f8007007f00003fd497485b5200
def v226 : W := 0xfffe00007f0000edde00005b5200
def v227 : W := 0xff0000209124a4f7
def v228 : W := 0xff0000209104a4ee
def v229 : W := 0xff0000008020a0b5
def v230 : W := 0x4386381d870700c78e5a0e8b0b00
def v231 : W := 0xff0000200124005b
def v232 : W := 0x7e00fc00ff00297f046c525b00
def v233 : W := 0xff000020912484df
def v234 : W := 0xff0000209120a4fd
def v235 : W := 0xc7c70000209146c6c6
def v236 : W := 0xff0000209124a4fb
def v237 : W := 0xc7000000009042c684
def v238 : W := 0xff81ff02380038d680db02a90019
def v239 : W := 0xfff80000209100ade8
def v240 : W := 0xff000000009000ada0
def v241 : W := 0xff81ff007f0007d680db002d0013
def v242 : W := 0x180c7f80000209100a4e8
def v243 : W := 0x4700c70000209146c6c6
def v244 : W := 0x40c0c70000209144c4c6
def v245 : W := 0x40c0c70000008040c084
def v246 : W := 0xbc79c7e3ffffff3871a5f176f6f7
def v247 : W := 0x47000700000000464206
def v248 : W := 0x18007f80000209380ade8
def v249 : W := 0x180070000002013800d48
def v250 : W := 0xbc79c7e078000738718560705015
def v251 : W := 0x63c63fffc7ffff234436dbc6efee
def v252 : W := 0xc07ff8ffc7ffffc02b68b7c6efee
def v253 : W := 0x180c7c000002093808dc8
def v254 : W := 0x180c7c00000209142c6c4
def v255 : W := 0x180c7c7000020910484c6
def v256 : W := 0x1c0c7c70000209140c4c4
def v257 : W := 0x18707c7000020910686c6
def v258 : W := 0x180ffc00000209100ade0
def v259 : W := 0x180ff000000209380ade8
def v260 : W := 0x187070000002011060642
def v261 : W := 0xbc79c7e238383838718560303031
def v262 : W := 0x187c7000000209146c6c6
def v263 : W := 0x187c7c0000020910686c2
def v264 : W := 0x1c7c7c00000209142c6c0
def v265 : W := 0x1c700c7000020910484c6
def v266 : W := 0x1c700c700002001040042
def v267 : W := 0xff81ff03ffc7ffd680fb93efc6df
def v268 : W := 0x1c7c70000000000424200
def v269 : W := 0x1c7c7c7000020910484c2
def v270 : W := 0x1c7e00000ff102185e020a0b5
def v271 : W := 0x43860001870700c58e00028b0b00
def v272 : W := 0x1ff000000ff1200fb0124005b
def v273 : W := 0x7e000000ff00295e0000525b00
def v274 : W := 0x4600fc00c700214404d842c684
def v275 : W := 0x9c01c002380038d480c902a90019
def v276 : W := 0x7800e000f800287104e050f0a4
def v277 : W := 0x43803801870000c6807a038d004a
def v278 : W := 0x7e00fc00ff00002b00b400ada0
def v279 : W := 0x3f8007007f0007168093002d0013
def v280 : W := 0x3c00070078000738508540705015
def v281 : W := 0x4006381d800700c00a6817800d48
def v282 : W := 0x4386381d87070003043219060642
def v283 : W := 0x9c39c00238383818318120303031
def v284 : W := 0x63803f01c700c702003201040042
def v285 : W := 0xffc7ffffffc7fff7c4ffdbefc6df
def v286 : W := 0x63c63ffc00c700234416d842c684
def v287 : W := 0x63c63ffc0000c7234436d90484c6
def v288 : W := 0x63c63ffc40c0c7234416c840c084
def v289 : W := 0x63c63ffd87070023443659060642
def v290 : W := 0x63c63ffd80c7c0234436d90084c0
def v291 : W := 0xc07ff8fe00ff38c02b48b680ada8
def v292 : W := 0x8079c0e200f8f8002100a000a0a0
def v293 : W := 0xfc7ffffff8fffff87bedf7f0fdfd
def v294 : W := 0xfff9ffe3fff8fffef1ffe3fdf0ff
def v295 : W := 0xbc79c7e27838ff38718560303031
def v296 : W := 0xbc79c7e23838ff387185e030b0b5
def v297 : W := 0xc07ff8ffc7ffffc02b68b784adea
def v298 : W := 0xbc79c7e278ffff387185f072f6b5
def v299 : W := 0x63c63ffdc700c723443649040042
def v300 : W := 0x1c7c7c700002093cfc6ce
def v301 : W := 0x63c63fffffc7ff234436dbefc6df
def v302 : W := 0x63c63fffffffff234436d976f6f7
def v303 : W := 0x63c63fffffffc7234436dbdfdfc6
def v304 : W := 0x9c39c000000000dcbbc924000000
def v305 : W := 0x9c39c002380038dcbbc926a90019
def v306 : W := 0x9c39c002003838dcbbc926802928
def v307 : W := 0x9c39c002383838dcbbc924303031
def v308 : W := 0x1c7c7c700002093c6cfce
def v309 : W := 0x1c7ffc70000209156f6e6
def v310 : W := 0x1c7c7ff0000209166c6df
def v311 : W := 0x1c7c7c7214424d946c6c6
def v312 : W := 0x1c7c7c700002093cfcfc6
def v313 : W := 0x1c7c7ff0000209146e6ee
def v314 : W := 0x1c7ffc70000209146efe6
def v315 : W := 0x1c7c7ff0000209166e6f7
def v316 : W := 0x1c7ffc70000209156dfc6
def v317 : W := 0x200383800000002802928
def v318 : W := 0x1ffc7c7000020916fc6d7
def v319 : W := 0x1ffc7c7000020915fd6c6
def v320 : W := 0x1ffc7c70000209176d6d7
def v321 : W := 0x200f8f80000008000a0a0
def v322 : W := 0xbc79c7e3f8ffff3871a5f3f0fdfd
def v323 : W := 0x20038f80000209380ade8
def v324 : W := 0x38000f800002003800048
def v325 : W := 0xff81ff03ffffffd680fb93adadfb
def v326 : W := 0x278f8ff0000008070f0b5
def v327 : W := 0x4386381c000000c78e5a0c000000
def v328 : W := 0x278f8ff0000209170f4fd
def v329 : W := 0x278f8ff0000209174f4f7
def v330 : W := 0x380ffc000002093808dc0
def v331 : W := 0x380c7f8000020938084c8
def v332 : W := 0x38000f80000209380a4e8
def v333 : W := 0x380ff0000000002800900
def v334 : W := 0x380fff80000209100a4e0
def v335 : W := 0x3f8007000000003fd49748000000
def v336 : W := 0x200f8f80000209100a4e8
def v337 : W := 0x3f8007007f00073fd497482d0013
def v338 : W := 0x3f8007007800073fd49748705015
def v339 : W := 0x63c63ffdc7070723443659464646
def v340 : W := 0xc07ff8fc0000f8c02b68b500a4e8
def v341 : W := 0xc07ff8fd800700c02b6837800d48
def v342 : W := 0xc07ff8fc00ff00c02b48b400ada0
def v343 : W := 0xff81ff03ffffffd680fb03ad095b
def v344 : W := 0xff81ff007f00ffd680fb012d005b
def v345 : W := 0xc07ff8fe00f8f8c02b48a400a0a0
def v346 : W := 0xc07ff8ff8000f8c02b6827800048
def v347 : W := 0xff81ff027f00ffd680db002d0013
def v348 : W := 0xff81ff03ff07ffd680fb13ad0d5b
def v349 : W := 0xc07ff8fff8ffffc02b68b7f0fdfd
def v350 : W := 0xc07ff8ffffffffc02b68b7adadfb
def v351 : W := 0xc07ff8fffffff8c02b68b7dbffe8
def v352 : W := 0x63c63fffc7ffff234436d946e6e6
def v353 : W := 0x380fff800002093c2efec
def v354 : W := 0xc07ff8fd80c7c0c02b68b50084c0
def v355 : W := 0x3f8007004700073fd49748464206
def v356 : W := 0xbc79c7e3ffffff387185e072f2b5
def v357 : W := 0x3c7ffff0000209146e6e6
def v358 : W := 0x387fff8000020938dadea
def v359 : W := 0x380ffff00002093a0adfd
def v360 : W := 0x380fff8c00a689780ade8
def v361 : W := 0x380fff800002093d2ffe8
def v362 : W := 0x380ffff0000209384adee
def v363 : W := 0x387fff80000209386afea
def v364 : W := 0x380ffff00002093a4adfb
def v365 : W := 0x387fff8000020938bafe8
def v366 : W := 0x3c0ffff00002093c0edec
def v367 : W := 0x3b8fff800002093a9adf9
def v368 : W := 0x3b8fff80000209399bde8
def v369 : W := 0x3b8fff800002093b0bdf9
def v370 : W := 0x3c7ffc700002093c6cfc6
def v371 : W := 0x3c7c7ff00002093c6c6ce
def v372 : W := 0x3c7fff800002093c2efe8
def v373 : W := 0x3f8fff800002093d0fde8
def v374 : W := 0x3c7ffff0000209384adea
def v375 : W := 0x3f8ffff00002093a0adf9
def v376 : W := 0x3f8ffff0000209170f4f5
def v377 : W := 0x3ff00ff00002003ad005b
def v378 : W := 0x7e00fc000000297f046c000000
def v379 : W := 0x3ff00ff00002093ad84df
def v380 : W := 0x3fffff80000209389ade8
def v381 : W := 0x3ffff0000000002db5b00
def v382 : W := 0x3ffc7ff0000209166c6d7
def v383 : W := 0x3ffc7c700002093cfc6c6
def v384 : W := 0x3ffc7ff00002093ad84db
def v385 : W := 0x3ffffc70000209156d6c6
def v386 : W := 0x3ffffc000002093dbdfc0
def v387 : W := 0x3ff00ff00002093ada4fb
def v388 : W := 0x701c7c7c7020036d946c6c6
def v389 : W := 0x3ffffff00002093fdfdff
def v390 : W := 0x3ffffff00002093dfffee
def v391 : W := 0x3ffffff00002093f6ffff
def v392 : W := 0x3ffffff00002093efefff
def v393 : W := 0x3ffffff00002093fbfffd
def v394 : W := 0x3ffffff00002093fffffb
def v395 : W := 0x3ffffff00002093fff6ff
def v396 : W := 0x3ffffff00002093ffdfdf
def v397 : W := 0x3ffffff00002093fffff7
def v398 : W := 0x70000000012009748000000
def v399 : W := 0xfc0000000021046c000000
def v400 : W := 0xff800003ff00ffc4802003ad005b
def v401 : W := 0x7000000c7020036d90484c6
def v402 : W := 0x38fc00000002215e6c000000
def v403 : W := 0x381c00000002005a0c000000
def v404 : W := 0xbc78000278f8ff2850008070f0b5
def v405 : W := 0x7e00000c7000004c0008084
def v406 : W := 0x38fc00000000000000000000
def v407 : W := 0x9c380003ffff00cc9a0002db5b00
def v408 : W := 0x3ffc0000000221166c000000
def v409 : W := 0x63c7fffdc7c7c73365fffd46c6c6
def v410 : W := 0x3ffc00000002005e4c000000
def v411 : W := 0x3ffc00000702001648040006
def v412 : W := 0x3ffc00000012009748000000
def v413 : W := 0xbc78000278f800ecda0002d95900
def v414 : W := 0x63c7fffdc7c7ff3365b7f966e6f7
def v415 : W := 0x1c7e000000010218560000000
def v416 : W := 0xbc79fffe78f8ff3a71dfec70f0b5
def v417 : W := 0x3ffdc7c7c7020036d946c6c6
def v418 : W := 0x1c0000000f8002168b500a4e8
def v419 : W := 0x1c0000000001021c924000000
def v420 : W := 0x1c00380fff8002168b780ade8
def v421 : W := 0x1f8fc00000002215a2c000000
def v422 : W := 0x1f8000000f800006801000048
def v423 : W := 0xbc79fffe78f8ff3a71b7f974f4f7
def v424 : W := 0x63c60001c7c700e5ce0002cb4b00
def v425 : W := 0x3f800003ffff002dd40002db5b00
def v426 : W := 0xc07fffff80fff8d22bffff80ade8
def v427 : W := 0x1f8fc00000000214c6c000000
def v428 : W := 0x1f8fc00003800214824002028
def v429 : W := 0x1f8fc0000001021c924000000
def v430 : W := 0x1ff000000001200db00000000
def v431 : W := 0xff81ffffff00ffd6a1ff6fad005b
def v432 : W := 0xc07fffff80ffffd22bfbb7a4adfb
def v433 : W := 0xff800003ff0000edd40002db5200
def v434 : W := 0x1f8ff80fff8002168b780ade8
def v435 : W := 0x1fffc00000002215e6c000000
def v436 : W := 0xc07e000380ff00e95e0002d25b00
def v437 : W := 0xff81ffffff00ffd6a1fbb7ada4fb
def v438 : W := 0x1ffe00000ff1221ffe124a0ff
def v439 : W := 0x1fffc00000012219768000000
def v440 : W := 0x1fffc0000001200df48000000
def v441 : W := 0x1fffc0000001021cd64000000
def v442 : W := 0x1fffc0000001221db24000000
def v443 : W := 0x7e0003ffff00295e0002db5b00
def v444 : W := 0x63c60003ffff0021440002db5b00
def v445 : W := 0x43860003ffff00c58e0002db5b00
def v446 : W := 0xc07e0003ffff00c00a0002db5b00
def v447 : W := 0xbc780003ffff0028500002db5b00
def v448 : W := 0xbc79c70278f8ff3850818070f0b5
def v449 : W := 0xff800003ffff00c4800002db5b00
def v450 : W := 0xff81c703ff00ffd480a103ad005b
def v451 : W := 0xffffc7e3ffff00fdff8562db5b00
def v452 : W := 0xfffe0703ffff00ffde974adb5b00
def v453 : W := 0xfffe00ffffff00edff046edb5b00
def v454 : W := 0xfffe381fffff00efde5a0edb5b00
def v455 : W := 0xffffc003ffff00fdffc926db5b00
def v456 : W := 0xff81ff1fff00ffd680fb0fad005b
def v457 : W := 0xffffff03ffff00ffdedb02db5b00
def v458 : W := 0x380fff800002093d0fdec
def v459 : W := 0x1fffc0000c71221fffd0484c6
def v460 : W := 0x1fffc000000d6abdf6c000000
def v461 : W := 0xbc79c7fe78f8ff387185ec70f0b5
def v462 : W := 0x1fffc0000003b75df6c000000
def v463 : W := 0x1fffc0000071221df6c240013
def v464 : W := 0x1fffc0000071221df6c040006
def v465 : W := 0x1fffc0000071221df6c200015
def v466 : W := 0x1fffc0000381221df6c200019
def v467 : W := 0x1fffc0000381221df6c002028
def v468 : W := 0x1fffc0000381221df6c202031
def v469 : W := 0x1fffc0000f81221fffd00a4e8
def v470 : W := 0x1fffc0000ff1221df6c200011
def v471 : W := 0x1fffc0000ff1221dfec20a0b5
def v472 : W := 0xfffe0000000000edde0000000000
def v473 : W := 0x1fffc0000ff1221fffd24a4f7
def v474 : W := 0x1fffc0000ff1221fff524a4ff
def v475 : W := 0x1fffc0000ff1221ff6d24005b
def v476 : W := 0x1fffc0000ff1221fff924a4ff
def v477 : W := 0x1fffc0000ff1221fffd24a4ff
def v478 : W := 0x1fffc0000ff1221fffd24a4fb
def v479 : W := 0x460001c7c7c72144209146c6c6
def v480 : W := 0x60000000700010e0000020b00
def v481 : W := 0x38000380fff8002b20b780ade8
def v482 : W := 0x7fffc000000132fdf6c000000
def v483 : W := 0x39fffc0000001a3bdf6c000000
def v484 : W := 0x63fe3ffdc7ffc72b7536f956f6e6
def v485 : W := 0x4600fc00000021440448000000
def v486 : W := 0x9c01c003ff00ffd480e903ad005b
def v487 : W := 0x463ffc00000023441648000000
def v488 : W := 0x4600fdc7c7c7214424d946c6c6
def v489 : W := 0x47fffc0000003365df6c000000
def v490 : W := 0x7800e000f800297504e852f2a4
def v491 : W := 0xbc7fc7e278ffff397f85e072fbb5
def v492 : W := 0x7800e000f800297504e052f2a4
def v493 : W := 0x79fffc0000003a71df6c000000
def v494 : W := 0x7e000380fff8295e2093d2ffe8
def v495 : W := 0x7e0001c7ffc7295e209156dfc6
def v496 : W := 0xfffe00e3ffff00edff04e2dbfba4
def v497 : W := 0x7e000380fff8000a209380ade8
def v498 : W := 0x7e00e000ff00297504e052f2a4
def v499 : W := 0x7e00fc000000002b0024000000
def v500 : W := 0x3f800703ff00ff1680b303ad005b
def v501 : W := 0xbc01c703ff00ff1000a103ad005b
def v502 : W := 0xff800703ff0007d6809302ad0013
def v503 : W := 0x7e3ffc0000002b7f166c000000
def v504 : W := 0x7e00ff80fff8002b20b780ade8
def v505 : W := 0x7e00fc00ff00297f04f452ffa4
def v506 : W := 0x7e00fc00ff00297f04ec52fba4
def v507 : W := 0x7e00fc00ff00297f04fc52f6a4
def v508 : W := 0x7e00fc00ff00297f04f852ffa4
def v509 : W := 0x7e00fc00ff00297f04fc52ffa4
def v510 : W := 0xff81ff00000000d680db00000000
def v511 : W := 0x7e38fc0000002b7f5e6c000000
def v512 : W := 0xffffffffff00ffffffff6fad005b
def v513 : W := 0x7ff8fc000000002b4824000000
def v514 : W := 0x7ff8fc000000297f4c6c000000
def v515 : W := 0x7ff8ff80fff8002b68b780ade8
def v516 : W := 0x381fffc00000017a5df6c000000
def v517 : W := 0x7ffffc000000122bdf6c000000
def v518 : W := 0x7ffffc00ff003b7fdf6c525b00
def v519 : W := 0x3800001c7c7c70304329946c6c6
def v520 : W := 0x20400001c7c7c72040209146c6c6
def v521 : W := 0x20000701c7c7c70000209146c6c6
def v522 : W := 0x1c01fffc0000001eb1df6c000000
def v523 : W := 0x20000701c7c7c7204024d146c6c6
def v524 : W := 0x204007e000000020400440000000
def v525 : W := 0x204607fc40c7c7214404d842c684
def v526 : W := 0x20403ffc00000022401648000000
def v527 : W := 0x204007e1c7c7c7204024d146c6c6
def v528 : W := 0x2041fffc0000003261df6c000000
def v529 : W := 0x2380070000000023441648000000
def v530 : W := 0x23800001c7c7c72144209146c6c6
def v531 : W := 0x7fc63ffdffc7c73b54b7d976d6d7
def v532 : W := 0x23800701c7c7c70200329146c6c6
def v533 : W := 0x23803ffc47000723441648464206
def v534 : W := 0x8039c000000000c02b4824000000
def v535 : W := 0x23800703c7ffff234436dbc6efee
def v536 : W := 0x23803ffc00000023441648000000
def v537 : W := 0x2381fffc4700073365df6c464206
def v538 : W := 0x2381fffc0000003365df6c000000
def v539 : W := 0x3c00070278f8ff385085c070f0b5
def v540 : W := 0x4006381c000000c00a4804000000
def v541 : W := 0xbff9c7e27ff8ff3b7597e876f2b7
def v542 : W := 0x3c000701ffc7c73850a5d176d6d7
def v543 : W := 0x3c01fffc7800073a71df6c705015
def v544 : W := 0x3c000703f8ffff3850a5d3f0fdfd
def v545 : W := 0x3c01fffc0000003a71df6c000000
def v546 : W := 0x3f800003fffff82dd42093dbffe8
def v547 : W := 0x3f800001ffc7c72dd420915fd6c6
def v548 : W := 0x407e38fd80ff00c02b68b780ade8
def v549 : W := 0xc07e00ff80ff00c02b00b680ada0
def v550 : W := 0xc07ff8fc000000c4ab4824000000
def v551 : W := 0x3f8007007f00073fd497487b5215
def v552 : W := 0xfffffffc7f0007ffffdf6c765217
def v553 : W := 0x3f8007007f00073fd493007f5213
def v554 : W := 0x3f8007007f00073dd485407b5215
def v555 : W := 0x3f8007007f00073fd49748765217
def v556 : W := 0x3f8007007f00073fd497487f5217
def v557 : W := 0x3f8007007f00073fd497487f5213
def v558 : W := 0x3f800701ffc7c71680b3916fc6d7
def v559 : W := 0x3f800701c7c7c73fd4b7d946c6c6
def v560 : W := 0x3f803ffc0000003fd49748000000
def v561 : W := 0x3f800703ffc7ff37c4b7dbefc6df
def v562 : W := 0xffffffff80fff8ffffffff80ade8
def v563 : W := 0x3f800703ffffff1680b393adadfb
def v564 : W := 0x3f800703ffffc72fd436dbdfdfc6
def v565 : W := 0x3f800703ffffff3b54b7d976f6f7
def v566 : W := 0x3f81c7007f00ff168093002d0013
def v567 : W := 0x3ffe0003ffff002dde0002db5b00
def v568 : W := 0x3f81ff03ff00ff1680fb03ad005b
def v569 : W := 0x3f81fffc00000016a1df6c000000
def v570 : W := 0x3f81fffc7f000716a1df6c2d0013
def v571 : W := 0x3f81fffc7f00003ff5df6c5b5200
def v572 : W := 0x3ffe00007fff002dde00005b5b00
def v573 : W := 0x4006000380fff8c00a209380ade8
def v574 : W := 0x3ffffffc0000003fffdf6c000000
def v575 : W := 0x4007f8fc000000c02b4824000000
def v576 : W := 0xc3fff8ff87fff8c6ab7ab78dadea
def v577 : W := 0x4006381f80fff8c00a689780ade8
def v578 : W := 0x4046000180c7c0000020910084c0
def v579 : W := 0x4007fffc000000d22bdf6c000000
def v580 : W := 0x4046000380fff80000209380ade8
def v581 : W := 0xbfb80003ffff00edde0002db5b00
def v582 : W := 0xe3fffffdc7c7c7e36f7efd46c6c6
def v583 : W := 0xe3ffffff80fff8e36f7eff80ade8
def v584 : W := 0x404638fc000000c00a4804000000
def v585 : W := 0x404638fc00000021440448000000
def v586 : W := 0xe3ffffffc7ffff236536f946e6e6
def v587 : W := 0x404638fdc7c7c70000209146c6c6
def v588 : W := 0xe3ffffffc7ffffc22b7ab784adea
def v589 : W := 0x40463ffc00000002001648000000
def v590 : W := 0x404638ff80fff80000209380ade8
def v591 : W := 0x43803801870000c68a7a038d094a
def v592 : W := 0x407ff8fd80fff8c02b68b780ade8
def v593 : W := 0x407e38fc000000c02b4824000000
def v594 : W := 0x407e38fc000000002b0024000000
def v595 : W := 0x4047fffc0000001221df6c000000
def v596 : W := 0x407e38fc000000297f046c000000
def v597 : W := 0x407e38fc000000e97f4c6c000000
def v598 : W := 0x407ff8fd80fff8002b68b500ade8
def v599 : W := 0xff87ff03ff07ffd78efb03af0b5b
def v600 : W := 0x43860001c7c7c7c58e2093cfcfc6
def v601 : W := 0x4381fffc000000d6a1df6c000000
def v602 : W := 0x43803801870000c68a7a078d094a
def v603 : W := 0xfffe3803ffff00efde7a03df5b4a
def v604 : W := 0x43860001c7c7c70104209146c6c6
def v605 : W := 0x43863801870700c68a7a038d094a
def v606 : W := 0x4386000387fff8c58e20938bafe8
def v607 : W := 0x4047f8fc00000000214824000000
def v608 : W := 0x40460001c7c7c70000209146c6c6
def v609 : W := 0x9c39c00278f8ff183181a070f0b5
def v610 : W := 0x4386381c00000003041208000000
def v611 : W := 0xbc01c70278f8ff1000818070f0b5
def v612 : W := 0xbc79c00278f83838718120707031
def v613 : W := 0x4386381d870700c78e7a0f8f0b4a
def v614 : W := 0x4386381d870700c78e7a1b8f0f4a
def v615 : W := 0x4386381d870700c78e7a178f0f4a
def v616 : W := 0x438638fc000000c7af5e6c000000
def v617 : W := 0x4386381dc7c7c70304329946c6c6
def v618 : W := 0x4386381d870700c78e7a1f8f0f4a
def v619 : W := 0xbc79c7e000000038718560000000
def v620 : W := 0xfffffffe78f8ffffffdfec70f0b5
def v621 : W := 0x43863ffc000000c78e5e4c000000
def v622 : W := 0x43863ffc00000003041648000000
def v623 : W := 0x43863ffdc7c7c7030436d946c6c6
def v624 : W := 0x4387fffc0000001325df6c000000
def v625 : W := 0x4387f8fc000000c7af5a2c000000
def v626 : W := 0x4386381d870700c78e7a1f8d0d4a
def v627 : W := 0x43fe38fc000000c7af5a2c000000
def v628 : W := 0x43c63ffd87c7c7030436d90686c6
def v629 : W := 0x43c638fc000000c78e5a0c000000
def v630 : W := 0x43c638fc00000003041208000000
def v631 : W := 0x4387fffd870700d7afdf6e8b0b00
def v632 : W := 0x43c638fc00000023441648000000
def v633 : W := 0x43c638fc000000e7ce5e4c000000
def v634 : W := 0x43c638fd87c700234436d946c6c6
def v635 : W := 0x43c63ffd87c7c7234436d946c6c6
def v636 : W := 0x43fe38fc0000002b7f166c000000
def v637 : W := 0x43fffffc000000ffffdf6c000000
def v638 : W := 0x43fe38fd87ff00efff5e6edb5b00
def v639 : W := 0x63800001c7c7c70000209146c6c6
def v640 : W := 0x60463ffc00000020400440000000
def v641 : W := 0x63803f0000000002001200000000
def v642 : W := 0xffc7ffffff00fff7c4ff4bad005b
def v643 : W := 0xffc7ffffffc7ffd680fb93ad84db
def v644 : W := 0xffc7ffffffc7ff3344b7d966c6d7
def v645 : W := 0x63863ffdc707c7234436d946c6c6
def v646 : W := 0x6381fffc0000001221df6c000000
def v647 : W := 0x63803f01c7c7c70200329146c6c6
def v648 : W := 0x63803ffc00000002001648000000
def v649 : W := 0x63863f1dc707c703043219060642
def v650 : W := 0x63863f1dc7070723443659464646
def v651 : W := 0x63863ffdc707c7030436d90686c6
def v652 : W := 0x63c6000000000021440000000000
def v653 : W := 0x63c60001c7c7c02144209142c6c0
def v654 : W := 0x63c60003c7fff821442093c2efe8
def v655 : W := 0xbc39c70278f8ff183181a070f0b5
def v656 : W := 0x63c63ffc00000002001200000000
def v657 : W := 0x63c6381dc7c70023443219464642
def v658 : W := 0x63c60701c7c7c7234436d946c6c6
def v659 : W := 0x63c638fc00000021440000000000
def v660 : W := 0x63c63f01c7c7c723443201464242
def v661 : W := 0x9c39c7e278f8ff183185e070f0b5
def v662 : W := 0xdfbe0003ffff00cd9e0002db5b00
def v663 : W := 0x63c63ffdc7c7c7e7ce7edd46c6c6
def v664 : W := 0xfffe00ffffff00edde044adb5b00
def v665 : W := 0xbc7fc7fe78f8ff397585e870f0b5
def v666 : W := 0x9c39c002383838dc9ac902b91919
def v667 : W := 0x63c7fffdc7c7ff23657efd46e6ee
def v668 : W := 0x63fe3ffdc7c7c72b7f36fd46c6c6
def v669 : W := 0x7fc63ffdc7c7c73fd4b7d946c6c6
def v670 : W := 0xffc7fffdc7c7c7f7c4ffd946c6c6
def v671 : W := 0x9c39c002383838dcbb8122b93931
def v672 : W := 0xfffe3ffdc7c7c7efde36d946c6c6
def v673 : W := 0xffb80003ffff00cc9a0002db5b00
def v674 : W := 0x63c63ffc07000023441648060202
def v675 : W := 0x63c63ffc0000002b541648000000
def v676 : W := 0x63c63ffc000000234e164c000000
def v677 : W := 0x63c63ffc00000023441648424204
def v678 : W := 0xfffffffdc7c7c7fffffffd46c6c6
def v679 : W := 0x63c63ffc00000023445e4c000000
def v680 : W := 0x63c63ffc00000027c41648000000
def v681 : W := 0x63c63ffc0000002365166c000000
def v682 : W := 0x63c63ffc000000e7ce1648000000
def v683 : W := 0x63c63ffc000000e34e5e4c000000
def v684 : W := 0x63c63ffc00000033449748000000
def v685 : W := 0x63c63ffc000000e7c45e48000000
def v686 : W := 0x63c63ffc00000723441648040006
def v687 : W := 0x63c63ffc00c70023441648424200
def v688 : W := 0x63c63ffc47000023441648424200
def v689 : W := 0x63c63ffc4000c723441648000000
def v690 : W := 0x63c63ffc40000723441648404004
def v691 : W := 0x63c63ffc40c00023441648404000
def v692 : W := 0x63c63ffc47000723441648040002
def v693 : W := 0x63c63ffd87070023441648020200
def v694 : W := 0x63c63ffd80c70023441648000000
def v695 : W := 0x63c63ffd8707c7234436d90686c6
def v696 : W := 0x63c63ffd870700e7ce164a8b0b00
def v697 : W := 0x63c63ffdc7c707234436d946c6c6
def v698 : W := 0x63c63ffdc707c723443659060642
def v699 : W := 0x63c63ffdc7c700e7ce5e4ecb4b00
def v700 : W := 0xffffffffffffc7ffffffffdfdfc6
def v701 : W := 0x63c63ffdc7c7c7214424d142c6c4
def v702 : W := 0x63c63ffdc7c7c7020036d90484c6
def v703 : W := 0x63c63ffdc7c7c70200329146c6c6
def v704 : W := 0x63c63ffdc7c7c7030432990686c2
def v705 : W := 0x63c63ffdc7c7c7234416c842c284
def v706 : W := 0x63c63ffdc7c7c7224036d144c4c6
def v707 : W := 0x63c63ffdc7000023441648000000
def v708 : W := 0xfffffffdc7c7c73b75b7f946c6c6
def v709 : W := 0x63fe3ffc000000efff5e6c000000
def v710 : W := 0x63c7fffc00000033659768000000
def v711 : W := 0x63c63ffdc7c7c7234436d90484c2
def v712 : W := 0x63c63ffdc7c7c723443649464242
def v713 : W := 0x63c63ffdc7c7c72344329146c6c2
def v714 : W := 0x63c7fffc00000023655e6c000000
def v715 : W := 0x63c63fffffff002344164adb5b00
def v716 : W := 0x63c7fffc0000003344df48000000
def v717 : W := 0x63fe3ffc000000236f166c000000
def v718 : W := 0x63c7fffc000000f7efdf6c000000
def v719 : W := 0x63c7fffdc7c7003365df6c424200
def v720 : W := 0x63fe3ffc0000002b751668000000
def v721 : W := 0x63fe3ffc0000002b5e1648000000
def v722 : W := 0x63fe3ffdc7ff002b7f166c525b00
def v723 : W := 0x63fe3ffc00ff002b5e1648525b00
def v724 : W := 0x63fffffc0000003b7fdf6c000000
def v725 : W := 0x7fc63ffc0000002fd41648000000
def v726 : W := 0x7f81ff01ff00ffd680fb03ad005b
def v727 : W := 0x7f81ff01ff00ff1680fb012d005b
def v728 : W := 0x7f87fffc000000ffffdf6c000000
def v729 : W := 0x7fc63ffc0000003b549748000000
def v730 : W := 0x7fc63ffc00000037c49748000000
def v731 : W := 0x8039c00380fff8002120b380ade8
def v732 : W := 0x7ffe0001ffff00edde0002db5b00
def v733 : W := 0x7fc63ffc7f000737c497482d0013
def v734 : W := 0x7fc63ffc7800073b549748705015
def v735 : W := 0x7fc63ffc000000ffdedf4c000000
def v736 : W := 0x7fc63ffc7f00002fd416485b5200
def v737 : W := 0x7fc7fffc0000003ff5df6c000000
def v738 : W := 0x7fc63ffdffc7003fd497485b5200
def v739 : W := 0x7ffe0001ffff002dde00005b5b00
def v740 : W := 0x8001c00380fff8c000689380ade8
def v741 : W := 0x7ffe3ffc000000ffffdf6c000000
def v742 : W := 0x7ffe3ffc0000003fff976c000000
def v743 : W := 0x8001c00380fff80000209380ade8
def v744 : W := 0x8038000380fff8c00a209380ade8
def v745 : W := 0x8078000380fff80000209380ade8
def v746 : W := 0x8039f8fc000000c02b4824000000
def v747 : W := 0x8039c003c7ffffc02b68b7c6efee
def v748 : W := 0x8039fffc000000d22bdf6c000000
def v749 : W := 0x8039f8fe003838c02b4826802928
def v750 : W := 0x8039fffe003838d22bdf6e802928
def v751 : W := 0x8079c0e000000000210020000000
def v752 : W := 0xfc7ffffe78f8fff87bcde470f0b5
def v753 : W := 0xfc7ffffff8ffffd02be9b7a0adf9
def v754 : W := 0xfc7ffffff8ffff3871a5f170f4f5
def v755 : W := 0x807ff8fe00fff8c02b68b780ade8
def v756 : W := 0x8079fffc0000001221df6c000000
def v757 : W := 0x8079c0e380fff8002120b380ade8
def v758 : W := 0x8079f8fc00000000214824000000
def v759 : W := 0x807fc0fe00fff8002b00b400ada0
def v760 : W := 0x807fc0fe00ff38c02b48b680ada8
def v761 : W := 0x807ff8fe00fff8002b68b500ade8
def v762 : W := 0x9c01fffe380038d6a1df6ea90019
def v763 : W := 0x9c01c003ffc7ffd480e993efc6df
def v764 : W := 0x9c01c003b8fff8d480e993a9adf9
def v765 : W := 0x9c01fffc000000d6a1df6c000000
def v766 : W := 0x9c380003b8fff8cc9a209399bde8
def v767 : W := 0x9c380003ffffc7cc9a2093dfdfc6
def v768 : W := 0x9c39c003ffffffd4abe9b7adadfb
def v769 : W := 0x9c39c003b8fff81831a1b3b0bdf9
def v770 : W := 0x9c39c00380fff8dcbbe9b780ade8
def v771 : W := 0x9c39c003fffff8ccbb68b7dbffe8
def v772 : W := 0x9c39c003f8ffffd83be9b7f0fdfd
def v773 : W := 0x9c39c003ffffff1831a1b176f6f7
def v774 : W := 0x9c39c7023838ff18318120303031
def v775 : W := 0xbff9c7e27ff8ff3ef197e07df0b7
def v776 : W := 0x9c79c7e238f8ff183185e030b0b5
def v777 : W := 0x9c39fffc0000001a31df6c000000
def v778 : W := 0x9c39f8fc000000dcbbc924000000
def v779 : W := 0x9c39fffe3838381a31df6c303031
def v780 : W := 0x9c39fffe383800debbdf6e991900
def v781 : W := 0x9c7ffffc000000ffffdf6c000000
def v782 : W := 0x9c79c7e238f8ff387185e070f0b5
def v783 : W := 0xfff9ff03fff8fffed0fb03fd505b
def v784 : W := 0xffb9ff03ff38ffdeb1fb23bd307b
def v785 : W := 0xfff9c7e3fff8fffcf185e2f9f0b5
def v786 : W := 0xfff9ffe3fff8ffd6a1fba3ada0fb
def v787 : W := 0xfff9ffe3fff8ff3a71b7e174f0f7
def v788 : W := 0xbc01c703f8ffff1000a193a0adf9
def v789 : W := 0xbc39c7027838ff18108100301011
def v790 : W := 0xbc01fffe7800ff1221df6c200011
def v791 : W := 0xbc01fffc0000001221df6c000000
def v792 : W := 0xbc39c7027838ff10218120202031
def v793 : W := 0xfffffffe7838ffffffdf6c303031
def v794 : W := 0xbc39c7027838ff38718560707035
def v795 : W := 0xbc39c7e27838ff387185e070f0b5
def v796 : W := 0xbc39c7e27838ff183185e030b0b5
def v797 : W := 0xbc780003f8fff828502093d0fde8
def v798 : W := 0xbc780003ffffc72850209156d6c6
def v799 : W := 0xbc79c7e278f80038718560505000
def v800 : W := 0xfffffffe78f8ffffffdf6c705011
def v801 : W := 0xbc79c70278f8ff38718120707031
def v802 : W := 0xbc79c70278f8ff38508540705015
def v803 : W := 0xbc79c7e27800ff38718560200011
def v804 : W := 0xbc79c7e278f8ff102181a070f0b5
def v805 : W := 0xffffffffffffffffffdfeefbfbb5
def v806 : W := 0xbc79c7e278f8ff306185e060e0b5
def v807 : W := 0xbc79c7e278f8ff183181a030b0b1
def v808 : W := 0xbc79c7e278f8ff102185e020a0b5
def v809 : W := 0xbc79c7e278f8ff287104e050f0a4
def v810 : W := 0xbc79c7e278f8ff387181a070f0b1
def v811 : W := 0xbc79c7e278f8ff385085c070d095
def v812 : W := 0xbf81c703ff00ff1680b303ad005b
def v813 : W := 0xbc7ffffc0000003b7fdf6c000000
def v814 : W := 0xbc79fffc0000003a719768000000
def v815 : W := 0xbc79c7e278f8ff387185e020a0b1
def v816 : W := 0xbc79c7e278f8ff38718560705011
def v817 : W := 0xbc79fffc0000003871cd64000000
def v818 : W := 0xbc79fffc000000fefbdf6c000000
def v819 : W := 0xbc79fffe78f8003a71df6c505000
def v820 : W := 0xbf81c7027f00ff14808100290011
def v821 : W := 0xbf81c7027f00ff12009300240013
def v822 : W := 0xfffffffe7f00ffffffdf6c2d0013
def v823 : W := 0xbf81c7027f00ffd680db02ad001b
def v824 : W := 0xbf81ff027f00ff1680fb012d005b
def v825 : W := 0xbfb800027f3800edde0002db5b00
def v826 : W := 0xbf81ff027f00ffd680fb03ad005b
def v827 : W := 0xbff80003ffff002dd40002db5b00
def v828 : W := 0xbff800027ff8002dd400005b5200
def v829 : W := 0xbfb9fffc000000ffffdf6c000000
def v830 : W := 0xc000000380fff8c000209380ade8
def v831 : W := 0xbff9fffc0000003ff5df6c000000
def v832 : W := 0xc001f8fc000000c0214824000000
def v833 : W := 0xc001f80380fff8c000689380ade8
def v834 : W := 0xc07e0000000000c00a0000000000
def v835 : W := 0xc007f81f8007f8c00a6817800d48
def v836 : W := 0xc001fffc000000d221df6c000000
def v837 : W := 0xc047f8fc000000c0004800000000
def v838 : W := 0xc07e000380ffc0c00a2093808dc0
def v839 : W := 0xc07e0003c7ffc7c00a2093c6cfc6
def v840 : W := 0xc07e38fc000000c00a0000000000
def v841 : W := 0xc001f800000000c0004800000000
def v842 : W := 0xc07fc0e380fff8c02b00a280a9a0
def v843 : W := 0xc07fc00380fff8c02b68b780ade8
def v844 : W := 0xc07ff8fc00000000210020000000
def v845 : W := 0xfffe381fffff00edde4806db5b00
def v846 : W := 0xc07fffff80ffffc22b7eff84adee
def v847 : W := 0xff87ff1fff00ffd68afb07ad005b
def v848 : W := 0xc07ff8ff80fff8e97f6cff80ade8
def v849 : W := 0xc3fff8ff80fff8c7af7abf80ade8
def v850 : W := 0xdc7ff8ff80fff8dcbbe9b780ade8
def v851 : W := 0xfc7fffff80fff8f87bedf780ade8
def v852 : W := 0xc07ff8fc000038c02b4824002028
def v853 : W := 0xc07ff8fc000000c02b4826800908
def v854 : W := 0xffffffff80fff8d6abfbb780ade8
def v855 : W := 0xc07ff8fc000000c12f482c000000
def v856 : W := 0xc07ff8fc000000c02b4c6c000000
def v857 : W := 0xc07ff8fc000000c22b5a2c000000
def v858 : W := 0xc07ff8fc000000e87b4c64000000
def v859 : W := 0xc07ff8fc000000d02bc924000000
def v860 : W := 0xc07ff8fc000000c83b4824000000
def v861 : W := 0xc07ff8fc000000e16f4c6c000000
def v862 : W := 0xc07ff8fc000000e97f4824000000
def v863 : W := 0xc07ff8fe0000f8c02b4824000000
def v864 : W := 0xc07ff8fc00fff8c02b68b500ade8
def v865 : W := 0xc07ff8fc00ff00c02b4824000900
def v866 : W := 0xc07ff8fc003800c02b4824002920
def v867 : W := 0xc07ff8fc00ff00e97f4824525b00
def v868 : W := 0xc07ff8fd80c700c02b4824000000
def v869 : W := 0xc07ff8fd800700c02b4826800900
def v870 : W := 0xc07ff8fe000038c02b4826800008
def v871 : W := 0xc07ff8fe003838c02b4824002020
def v872 : W := 0xc07ff8fe003800c02b4826800900
def v873 : W := 0xc07ff8fe00f800c02b4824000000
def v874 : W := 0xfffff8ff80fff8edff68b780ade8
def v875 : W := 0xc07ff8ff80ff00e97f4c6ed25b00
def v876 : W := 0xc07ff8ff800000c02b4826800000
def v877 : W := 0xc07ff8fe00fff8c02b48b400ada0
def v878 : W := 0xfffffffffffff8ffffffffdbffe8
def v879 : W := 0xc07ff8ff80ff38c02b68b780ade8
def v880 : W := 0xc07ff8ff80fff8c02b20b380ade0
def v881 : W := 0xc07ff8ff80fff8002168b500a4e8
def v882 : W := 0xc07ff8ff80fff8002120b380ade8
def v883 : W := 0xc07ff8ff80fff8c00a6893808dc8
def v884 : W := 0xc07ff8ff80fff8002b20b500ade0
def v885 : W := 0xc07ff8ff80fff8c02168b380a4e8
def v886 : W := 0xc07ff8ff80fff8c02b6827800948
def v887 : W := 0xc07ff8ff80fff8c02b48a680a9a0
def v888 : W := 0xc07ff8ffffff00c02b4826db5b00
def v889 : W := 0xc07ff8ff80fff8c02b68b500a4e0
def v890 : W := 0xdc7ff8fc000000d4abc924000000
def v891 : W := 0xc3fff8fc000000c6ab5a24000000
def v892 : W := 0xc07ffffc000000fb7fdf6c000000
def v893 : W := 0xc07ffffc000000d22bdb24000000
def v894 : W := 0xc07ffffc000000d02bcd64000000
def v895 : W := 0xc3fff8fc000000c32f5a2c000000
def v896 : W := 0xc07fffff80ff00d22bdf6e800900
def v897 : W := 0xc3fff8fc000000c5af4824000000
def v898 : W := 0xc3fff8ff87ff00c7af5a2e8b0b00
def v899 : W := 0xc3fff8fc000000efff5e6c000000
def v900 : W := 0xc3fff8fd870700c5af48268b0b00
def v901 : W := 0xdc7ff8fc000000ccbb4824000000
def v902 : W := 0xc3fffffc000000d7afdf6c000000
def v903 : W := 0xdc7ffffc000000debbdf6c000000
def v904 : W := 0xdc7ff8fe380038d4abc926a90019
def v905 : W := 0xdc7ff8fc000000d83bc924000000
def v906 : W := 0xdc7ff8fc000000fdffcd6c000000
def v907 : W := 0xdc7ff8fe383838d83bc924303031
def v908 : W := 0xdc7ff8fe383800ccbb4826991900
def v909 : W := 0xdc7ff8ffb8ff00dcbbc926991900
def v910 : W := 0xdffe0003bfff00cd9e00029b1b00
def v911 : W := 0xdfbe0003bf3f00cd9e00029b1b00
def v912 : W := 0xdfbffffc000000dfbfdf6c000000
def v913 : W := 0xdffff8fc000000dfbfdb2c000000
def v914 : W := 0xdffe0003bfff00edde0002db5b00
def v915 : W := 0xc07ffffc000000c22b5e6c000000
def v916 : W := 0xc07fc00380ff38c02b4826802928
def v917 : W := 0xbc01c703ffc7ff1000a19166c6d7
def v918 : W := 0xe3ffffffc7ff00e36f5e6ec24b00
def v919 : W := 0xe3fffffc00000023651668000000
def v920 : W := 0xe3fe3ffc000000e34e1648000000
def v921 : W := 0xe3c7fffc000000e3445e48000000
def v922 : W := 0xe07ffffc000000e06b4c64000000
def v923 : W := 0xe3fe0003c7ffffe14e2093c6efee
def v924 : W := 0xe3fff8fc000000e16f4824000000
def v925 : W := 0xe3fe3fff80ff00e34e164a800900
def v926 : W := 0xe3fff8fdc7c700e16f4824424200
def v927 : W := 0xe3fffffc000000eb7f5e6c000000
def v928 : W := 0xe3fffffc000000c22b5a24000000
def v929 : W := 0xe3fffffc000000e7ef5e6c000000
def v930 : W := 0xe3fffffc470007e36f5e6c464206
def v931 : W := 0xe3fffffc000000f36fdf6c000000
def v932 : W := 0xe3fffffe003838e36f5e6e802928
def v933 : W := 0xfc7ffffc000000fa7bdf6c000000
def v934 : W := 0xfc7ffffc00000038718560000000
def v935 : W := 0xfc7ff8fc000000e87b4824000000
def v936 : W := 0xfc7e0003f8ffffe85a2093f0fdfd
def v937 : W := 0xfc7ff8fe78f800e87b4824505000
def v938 : W := 0xfc7ffffc000000d02bc924000000
def v939 : W := 0xfc7ffffc000000f97fcd6c000000
def v940 : W := 0xfc7ffffe7800ffd02bc924200011
def v941 : W := 0xfc7ffffc780007f87bcd64705015
def v942 : W := 0xfc7ffffc000000fcfbcd64000000
def v943 : W := 0xfc7ffffe383838f87bcd66b03939
def v944 : W := 0xfc7ffffff8ff00f87bcd66d05900
def v945 : W := 0xff800003fffff8c480209389ade8
def v946 : W := 0xff800003ffc7c7c4802093cfc6c6
def v947 : W := 0xff81c703ff00ffd480c902a90019
def v948 : W := 0xffffffffff00ffffffdf6ea90011
def v949 : W := 0xff81c703ff00ffd6809302ad0013
def v950 : W := 0xff81ff03ff0000d680db02890000
def v951 : W := 0xffffffffffffffffffff6fff5b5b
def v952 : W := 0xff81ff027800ffd680db00200011
def v953 : W := 0xff81ff03ff00ff1200fb0124005b
def v954 : W := 0xff81ff03ff00ff1200b303ad005b
def v955 : W := 0xffb9fffc000000debbdf6c000000
def v956 : W := 0xff81fffc000000d680df48000000
def v957 : W := 0xff81ff03ff00ffd680b303ad0053
def v958 : W := 0xff81ff03ff00ffd200fb03a4005b
def v959 : W := 0xff81ff03ff00ffc6807a038d004a
def v960 : W := 0xff81ff03ff00ffd480e903a90059
def v961 : W := 0xff81ff03ff00ffd680db02a90011
def v962 : W := 0xff81ff03ff00ffd680fb01240053
def v963 : W := 0xff81ffffff0000d6a1df6e890000
def v964 : W := 0xff81fffc000000d6a1db24000000
def v965 : W := 0xff81fffc000000fff5df6c000000
def v966 : W := 0xffb80003ff3800cc9a0002991900
def v967 : W := 0xff87fffc000000d7afdf6c000000
def v968 : W := 0xffc7fffc000000f7e5df6c000000
def v969 : W := 0xffc7fffc00000033449748000000
def v970 : W := 0xffc63ffc000000e7c41648000000
def v971 : W := 0xffc60003ffc7ffe5c42093efc6df
def v972 : W := 0xffc63fffff0000e7c4164a890000
def v973 : W := 0xffc7fffc000000d680db00000000
def v974 : W := 0xffc7fffc000000f7cedf4c000000
def v975 : W := 0xffc7fffe7800ff33449748200011
def v976 : W := 0xffc7fffc7f0007f7c4df486f4217
def v977 : W := 0xffc7fffc000000ffd4df48000000
def v978 : W := 0xffc7fffe380038f7c4df4aa90019
def v979 : W := 0xffc7ffffffc700f7c4df4acb4200
def v980 : W := 0xfffe0001c7c700edde0000424200
def v981 : W := 0xfff9fffc000000fef1df6c000000
def v982 : W := 0xfffe000000ff00edde0000525b00
def v983 : W := 0xfffe0001870700edde00028b0b00
def v984 : W := 0xfffe000380ff00edde0002800900
def v985 : W := 0xfffe0001c7c7c7edde209146c6c6
def v986 : W := 0xfffe000278f800edde0000505000
def v987 : W := 0xfffe0003ff0000edde0002890000
def v988 : W := 0xfffe000380fff8edde209380ade8
def v989 : W := 0xfffe0003ffff0029540002db5b00
def v990 : W := 0xffffffffffff00ffffdf6c525200
def v991 : W := 0xfffe0003ffff002dd400005b5200
def v992 : W := 0xfffe0003ffff00295e0000525b00
def v993 : W := 0xfffe0003ffff00c58e00028b0b00
def v994 : W := 0xffffffffffff00ffffdf6e890900
def v995 : W := 0xfffe0003ffff00c48a0002db5b00
def v996 : W := 0xfffe0003ffff00e5ce0002cb4b00
def v997 : W := 0xfffe0003ffff00cc9a0002991900
def v998 : W := 0xfff80003ffff00ecd00002db5b00
def v999 : W := 0xff81ff03ff00ff1680b3012d0053
def v1000 : W := 0xfffe38fc000000edde0000000000
def v1001 : W := 0xfffe0003ffffff2954209176f6f7
def v1002 : W := 0xfffe0003ffff00edde0002890900
def v1003 : W := 0xfffe0003ffff00edd40002db5200
def v1004 : W := 0xfffe0003ffff00ecda0002d95900
def v1005 : W := 0xfffe0003ffff00edde0000525200
def v1006 : W := 0xfffe0003ffffc0edde2093dbdfc0
def v1007 : W := 0xfffe0003ffffffedde2093ffdfdf
def v1008 : W := 0xfffe0003ffffffedde2093dfffee
def v1009 : W := 0xfffe0003ffffffc48a2093adadfb
def v1010 : W := 0xfffe0003ffffffedde2093fbfffd
def v1011 : W := 0xfffe0003ffffffedde2093fffffb
def v1012 : W := 0xfffe0003ffffffedde2093fffff7
def v1013 : W := 0xfffe0703ffffc7efde36dbdfdfc6
def v1014 : W := 0xfffe3ffc000000ffde9748000000
def v1015 : W := 0xfffe3ffc0000002b541648000000
def v1016 : W := 0xfffe38fc000000efff5e6c000000
def v1017 : W := 0xfffe38ffffff00efff5e6edb5b00
def v1018 : W := 0xfffe3ffc000000efde5e4c000000
def v1019 : W := 0xfffe3ffc000000efff166c000000
def v1020 : W := 0xfffe3ffe383800efde164a991900
def v1021 : W := 0xfffe3ffc7f0007efde16485f5206
def v1022 : W := 0xfffe3fffffff00efff166edb5b00
def v1023 : W := 0xfffe3fffffff00efde5e4edb5b00
def v1024 : W := 0xfffff8fc7f0000edff48245b5200
def v1025 : W := 0xffffc003fffff8edff68b7dbffe8
def v1026 : W := 0xfffff8fc000000c4ab4824000000
def v1027 : W := 0xfffff8fc000000efff5a2c000000
def v1028 : W := 0xfffff8fc000000edff4c6c000000
def v1029 : W := 0xfffff8fc000000fdffc924000000
def v1030 : W := 0xfffff8ffffff00edff4c6edb5b00
def v1031 : W := 0xfffff8fe383838edff4826993928
def v1032 : W := 0xfffff8ffffff00fdffc926db5b00
def v1033 : W := 0xfffff8ffffff00efff5a2edb5b00
def v1034 : W := 0xfffffffc000000efff5e6c000000
def v1035 : W := 0xfffffffc0000003b7f976c000000
def v1036 : W := 0xfffffffc0000003b75df6c000000
def v1037 : W := 0xfffffffc0000003ff59768000000
def v1038 : W := 0xfffffffc000000d7afdb2c000000
def v1039 : W := 0xfffffffc000000d6abdf6c000000
def v1040 : W := 0xfffffffc000000debbdb24000000
def v1041 : W := 0xfffffffc000000fefbdf64000000
def v1042 : W := 0xfffffffc000000fb7fdf6c000000
def v1043 : W := 0xfffffffc000000f7efdf6c000000
def v1044 : W := 0xfffffffc000000fdffcd64000000
def v1045 : W := 0xfffffffc000000fff5df68000000
def v1046 : W := 0xfffffffc000000ffdedf48000000
def v1047 : W := 0xfffe3fffffff00ffde974adb5b00
def v1048 : W := 0xfffffffc000700ffffdf6c020b00
def v1049 : W := 0xfffffffc000000ffffdf6e890900
def v1050 : W := 0xfffffffc000000ffffdf6c505004
def v1051 : W := 0xfffffffc000000ffffdb24000000
def v1052 : W := 0xfffffffc000000ffffdf6c424204
def v1053 : W := 0xfffffffc000000ffffdf6e800908
def v1054 : W := 0xfffffffc000000ffffdf6c525200
def v1055 : W := 0xfffffffc000000ffffdf6e890008
def v1056 : W := 0xfffffffc000038ffffdf6c002028
def v1057 : W := 0xfffffffc000007ffffdf6c200015
def v1058 : W := 0xfffffffc000007ffffdf6c040006
def v1059 : W := 0xfffffffc000007ffffdf6c240013
def v1060 : W := 0xfffffffc000038ffffdf6c202031
def v1061 : W := 0xfffffffc000038ffffdf6c200019
def v1062 : W := 0xfffffffc0000ffffffdf6c200011
def v1063 : W := 0xfffffffc070000ffffdf6c060202
def v1064 : W := 0xfffffffc00c700ffffdf6c424200
def v1065 : W := 0xfffffffc003800ffffdf6c101900
def v1066 : W := 0xfffffffc003800ffffdf6c002920
def v1067 : W := 0xfffffffc003800ffffdf6c103020
def v1068 : W := 0xfffffffc00ff00ffffdf6c000900
def v1069 : W := 0xfffffffc00f800ffffdf6c505000
def v1070 : W := 0xfffffffc380000ffffdf6c290011
def v1071 : W := 0xfffffffc070000ffffdf6c0d0002
def v1072 : W := 0xfffffffc070000ffffdf6c0b0200
def v1073 : W := 0xfffffffc380000ffffdf6c191000
def v1074 : W := 0xfffffffc400007ffffdf6c404004
def v1075 : W := 0xfffffffc380000ffffdf6c301011
def v1076 : W := 0xfffffffc7f0000ffffdf6c090000
def v1077 : W := 0xfffffffc470000ffffdf6c424200
def v1078 : W := 0xfffffffc40c000ffffdf6c404000
def v1079 : W := 0xfffffffc470007ffffdf6c040002
def v1080 : W := 0xfffffffc780007ffffdf6c200011
def v1081 : W := 0xfffffffc780000ffffdf6c505000
def v1082 : W := 0xfffffffc7f00073b759768765217
def v1083 : W := 0xfffffffc7f0007d6abdb242d0013
def v1084 : W := 0xfffffffc7f0007ffffdf6c6f4217
def v1085 : W := 0xfffffffc7f0007ffffdf6c5f5206
def v1086 : W := 0xfffffffd870700ffffdf6c020200
def v1087 : W := 0xfffffffc7fff00ffffdf6c5b5b00
def v1088 : W := 0xfffffffc7f0007ffffdf6c7d5017
def v1089 : W := 0xfffffffc7f0007ffffdf6c7b5215
def v1090 : W := 0xfffffffc7f0007ffffdf6c7f5213
def v1091 : W := 0xfffffffd80c700ffffdf6c000000
def v1092 : W := 0xfffffffd800700ffffdf6e800900
def v1093 : W := 0xfffffffd870000ffffdf6e890000
def v1094 : W := 0xfffffffd87ff00ffffdf6edb5b00
def v1095 : W := 0xfffffffdc70000ffffdf6c000000
def v1096 : W := 0xfffffffdc7c707ffffdf6c464206
def v1097 : W := 0xfffffffdc7c700ffffdf6ecb4b00
def v1098 : W := 0xfffffffc4000c7ffffdf6c000000
def v1099 : W := 0xfffffffc000000ffff9768000000
def v1100 : W := 0xfffe0003ffff00e95e0002d25b00
def v1101 : W := 0xfffffffe00f800ffffdf6c000000
def v1102 : W := 0xfffffffe0000f8ffffdf6c000000
def v1103 : W := 0xfffffffdffc700ffffdf6c5b5200
def v1104 : W := 0xfffffffdff0700ffffdf6edb5b00
def v1105 : W := 0xfffffffe000038ffffdf6e800008
def v1106 : W := 0xfffffffe003838ffffdf6c002020
def v1107 : W := 0xfffffffe003800ffffdf6e800900
def v1108 : W := 0xfffffffe383800ffffdf6c101000
def v1109 : W := 0xfffffffe380038ffffdf6c200011
def v1110 : W := 0xfffffffe380000ffffdf6e890000
def v1111 : W := 0xfffffffe3838383b759768303031
def v1112 : W := 0xfffffffe383838d6abdb26a92939
def v1113 : W := 0xfffffffe780000ffffdf6c000000
def v1114 : W := 0xfffffffe383838ffffdf6eb91919
def v1115 : W := 0xfffffffe383838ffffdf6ea92939
def v1116 : W := 0xfffffffe383838ffffdf6e993928
def v1117 : W := 0xfffffffe383838ffffdf6eb03939
def v1118 : W := 0xfffffffe383838ffffdf6eb93931
def v1119 : W := 0xfffffffe383838ffffdf6eb93039
def v1120 : W := 0xfffffffe38ff00ffffdf6edb5b00
def v1121 : W := 0xfffffffe78383fffffdf6c707035
def v1122 : W := 0xfffffffe7800ffffffdf6c705015
def v1123 : W := 0xfffffffe7800ffffffdf6ea90019
def v1124 : W := 0xffffffffc7ff00ffffdf6ec24b00
def v1125 : W := 0xfffffffe7ff800ffffdf6c5b5200
def v1126 : W := 0xfffffffe78ff00ffffdf6c525b00
def v1127 : W := 0xfffffffe78f838ffffdf6c707031
def v1128 : W := 0xfffffffe78f807ffffdf6c705015
def v1129 : W := 0xfffffffe7f003fffffdf6ead001b
def v1130 : W := 0xfffffffe7f3800ffffdf6edb5b00
def v1131 : W := 0xffffffff80ff38ffffdf6e802928
def v1132 : W := 0xffffffff800000ffffdf6e800000
def v1133 : W := 0xffffffff80ff00ffffdf6ed25b00
def v1134 : W := 0xffffffffb8ff00ffffdf6e991900
def v1135 : W := 0xffffffff87ff00ffffdf6e8b0b00
def v1136 : W := 0xffffffffbf3f00ffffdf6e9b1b00
def v1137 : W := 0xffffffffff3800ffffdf6e991900
def v1138 : W := 0xffffffffff0007ffffdf6ead0013
def v1139 : W := 0xfffffffff8ff00ffffdf6ed05900
def v1140 : W := 0xffffffffff0000ffffdf6edb5200
def v1141 : W := 0xffffffffff0038ffffdf6ea90019
def v1142 : W := 0xffffffffff0700ffffdf6e8b0b00
def v1143 : W := 0xffffffffffff00d6abdb26890900
def v1144 : W := 0xfffffffffff800ffffdf6ed95000
def v1145 : W := 0xffffffffffc700ffffdf6ecb4200
def v1146 : W := 0xffffffffffff003b759768525200
def v1147 : W := 0xffffffffffff00fdffcd66db5b00
def v1148 : W := 0xffffffffffff00efff5e6edb5b00
def v1149 : W := 0xfffffffe78f800ffffdf6ed95900
def v1150 : W := 0xfffe0003ffff00edde4802db5b08
def v1151 : W := 0xffffffffffff07ffffdf6eff5b13
def v1152 : W := 0xffffffffffff00ffffdb26db5b00
def v1153 : W := 0xffffffffffff00ffff976adb5b00
def v1154 : W := 0xffffffffffff07ffffdf6edf5b06
def v1155 : W := 0xffffffffffff07ffffdf6efb5b15
def v1156 : W := 0xffffffffffffffffffdf6efb5b11
def v1157 : W := 0xffffffffffff38ffffdf6efb5b19
def v1158 : W := 0xffffffffffff38ffffdf6edb7b28
def v1159 : W := 0xffffffffffff38ffffdf6efb7b31
def v1160 : W := 0xfffe0003ffff00edde044adb5b00
def v1161 : W := 0xfffe0003ffff00edde0442db5b04
def v1162 : W := 0xfffe0003ffff00edde044adb5b04
def v1163 : W := 0xfffe0003ffff00edde4806db5b08
def v1164 : W := 0xfffe0003ffff00edde4806db5b00
def v1165 : W := 0xfffe0003ffffffedde2003ff5b5b
def v1166 : W := 0xfffe0003ffffffedde0082fbfbb5
def v1167 : W := 0xfffe001fffff00edde000edb5b00
def v1168 : W := 0xfffe0703ffff07edde0442db5b04
def v1169 : W := 0xfffe00ffffff00edde04dadbdf84
def v1170 : W := 0xfffe0703ffffc7edde0002db5b00
def v1171 : W := 0xffffc003fffff8edde0002db5b00
def v1172 : W := 0xfffe38ffffffc0edde2093dbdfc0
def v1173 : W := 0xffffc003ffff38edde4802db5b08
def v1174 : W := 0xff81ff03ff00ffd68afb03ad095b
def v1175 : W := 0xff81ff03ff00ffd68afb07ad095b
def v1176 : W := 0xff81ff03ff00ffd68afb07ad005b
def v1177 : W := 0xff81ff1fff00ffd680fb1bad045b
def v1178 : W := 0xff81ff1fff00ffd680fb17ad045b
def v1179 : W := 0xff87ff03ff07ffd68afb03ad095b
def v1180 : W := 0xff87ff1fff07ffd680fb13ad045b
def v1181 : W := 0xffb9ff03ff38ffd68afb03ad095b
def v1182 : W := 0xffc7ff03ffc7ffd680fb03ad005b
def v1183 : W := 0xfff9ff03fff8ffd680fb03ad005b
def v1184 : W := 0xfffe381fffff00edde6817db5f48
def v1185 : W := 0xffffffffffff00ffdedf4adb5b00
def v1186 : W := 0xe3fff8ffc7fff8c02b68b780ade8
def v1187 : W := 0xc07ff8ff80fff8c4ab68b780ade8
def v1188 : W := 0xffffff1fffffffd68afb17ad0d5b
def v1189 : W := 0xc07ff8ff80fff8c4ab68b789ade8
def v1190 : W := 0xc07ff8fffffff8c02b68b789ade8
def v1191 : W := 0xc07ff8ff87fff8c02b68b78dadea
def v1192 : W := 0xdc7ff8ffb8fff8c4ab68b789ade8
def v1193 : W := 0xc3fff8ff87fff8c4ab68b789ade8
def v1194 : W := 0xe07fffffc0ffffc02b68b780ade8
def v1195 : W := 0xfc7ff8fff8fff8c02b68b780ade8
def v1196 : W := 0xff81f803ff00f8c4806803890048
def v1197 : W := 0xfffff8ff80fff8c4ab68b780ade8
def v1198 : W := 0xbc79c7e278f8ff397585e072f2b5
def v1199 : W := 0xbc79c7e278f8ff397585e872f2b5
def v1200 : W := 0xbc79c7fe78f8ff387185f870f4b5
def v1201 : W := 0xbc79c7fe78f8ff387185f470f4b5
def v1202 : W := 0xbc7fc7e278ffff397585e072f2b5
def v1203 : W := 0xbc7fc7fe78ffff387185f070f4b5
def v1204 : W := 0xbff9c7e27ff8ff397585e072f2b5
def v1205 : W := 0xfc7fc7e3f8ffff387185e070f0b5
def v1206 : W := 0xfff9c7e3fff8ff387185e070f0b5
def v1207 : W := 0x63c63ffdc7c7c72b5436d946c6c6
def v1208 : W := 0xffffc7ffffffff397585f872f6b5
def v1209 : W := 0xbc79c7e278f8ff397585e870f0b5
def v1210 : W := 0x63c63ffdc7ffc7234436d956f6e6
def v1211 : W := 0x63fe3ffdc7ffc72b5436d956d6c6
def v1212 : W := 0x63c63fffffffc7234436d956d6c6
def v1213 : W := 0x7fc63ffdffc7c72b5436d956d6c6
def v1214 : W := 0xdc7ff8ffb8fff8d4abe9b7a9adf9
def v1215 : W := 0xffb9ff03ff38ffd6abfb27ad297b
def v1216 : W := 0x9c39c002383838dcbbc926b91919
def v1217 : W := 0x9c39c002383838dcbbc926a92939
def v1218 : W := 0xe3c7ffffc7c7ff234436d946c6c6
def v1219 : W := 0x9c39c002383838dcbbc926b93931
def v1220 : W := 0x9c39c002383838dcbbc926b93939
def v1221 : W := 0xbc7807e278f8c7285004c050d084
def v1222 : W := 0xffc63fffffc7c7234436d946c6c6
def v1223 : W := 0xe3fe3fffc7ffc7234436d946c6c6
def v1224 : W := 0xfffe3ffdc7c7c72b5436d946c6c6
def v1225 : W := 0x63c63ffdc7c7c72b5436d956d6c6
def v1226 : W := 0xfffffffdc7ff00ffffdf6c525b00
def v1227 : W := 0xdffff8fc000000ffffdf6c000000
def v1228 : W := 0x63c60701c7c70723441648464206
def v1229 : W := 0xc4804802890008
def v1230 : W := 0x0
def v1231 : W := 0x29540000525200
def v1232 : W := 0x28500440505004
def v1233 : W := 0x21440448424204
def v1234 : W := 0xc00a4806800908
def v1235 : W := 0x29540448000000
def v1236 : W := 0xc48a4804000000
def v1237 : W := 0xc48a0002890900
def v1238 : W := 0xff0000000000525b00
def v1239 : W := 0xf8000000008050f0a4
def v1240 : W := 0x78000700000000705015
def v1241 : W := 0x7f0007000000002d0013
def v1242 : W := 0x7f0000000000005b5200
def v1243 : W := 0x1870700000000028b0b00
def v1244 : W := 0x1870000000020038d004a
def v1245 : W := 0x238383800000000303031
def v1246 : W := 0x238380000000002991900
def v1247 : W := 0x238003800000002a90019
def v1248 : W := 0x278f80000000000505000
def v1249 : W := 0x27800ff00000000200011
def v1250 : W := 0x3ff000000000002890000
def v1251 : W := 0x3ffffff00000082fbfbb5
def v1252 : W := 0x3fff8ff00002083fdf0ff
def v1253 : W := 0x3ffffff00002003ff5b5b
def v1254 : W := 0xfc000000000004d8008484
def v1255 : W := 0xe0000000002104e000a0a4
def v1256 : W := 0xfc000000002100b400a4a0
def v1257 : W := 0x70000000702001648040006
def v1258 : W := 0x70000000712009300240013
def v1259 : W := 0x70000000710008540200015
def v1260 : W := 0x381c00000002003219040442
def v1261 : W := 0x381c00000000006815000448
def v1262 : W := 0x380000000002007a0104004a
def v1263 : W := 0x1c00000003800214824002028
def v1264 : W := 0x3f000000c702003201040042
def v1265 : W := 0x1c0e00000f8002100a000a0a0
def v1266 : W := 0x1c00000003810218120202031
def v1267 : W := 0x1c0000000381000c900200019
def v1268 : W := 0x1c7000000ff10008100200011
def v1269 : W := 0x1c7e278f8ff102185e070f0b5
def v1270 : W := 0x1ff03ff00ff1200fb03ad005b
def v1271 : W := 0x38fc0000c0000020910084c0
def v1272 : W := 0x4000e000c000204004c040c084
def v1273 : W := 0x1fffc0000ff1021edf520a4fd
def v1274 : W := 0x1fffc0000ff02217efd04a4ee
def v1275 : W := 0x1fffc0000ff1200ffd92484df
def v1276 : W := 0x6001c000700000a0014000d00
def v1277 : W := 0x6001c000000010e000c000000
def v1278 : W := 0x380000003800002b0024002920
def v1279 : W := 0x380000000000083b0024000000
def v1280 : W := 0x6001c00070001040018020600
def v1281 : W := 0x38000000380008310020103020
def v1282 : W := 0x380000003800081a0000101900
def v1283 : W := 0x46000000c70021440000424200
def v1284 : W := 0x4000e000c0c000000080008080
def v1285 : W := 0x4600fc00c70000000090008480
def v1286 : W := 0x78000000f80028500000505000
def v1287 : W := 0x463ffc00c7c7234436d946c6c6
def v1288 : W := 0x7800e000f800002100a000a0a0
def v1289 : W := 0x7800e000000028710460000000
def v1290 : W := 0x79c7e000f8ff387185e070f0b5
def v1291 : W := 0x7800e278f8ff287104e070f0b5
def v1292 : W := 0x7e000000ff00000a0000000900
def v1293 : W := 0x7e0000000000295e0000000000
def v1294 : W := 0x7e00fc00f800297f04ec50f0a4
def v1295 : W := 0x7e00fc00c700297f04fc42c684
def v1296 : W := 0x3800000070000058400000b0200
def v1297 : W := 0x7e00fc00ff00287b04f450fda4
def v1298 : W := 0x7e00fc00ff00216f04fc42efa4
def v1299 : W := 0x7e00fc00ff00295e04d852df84
def v1300 : W := 0x7e00fc00ff00297f00b452ffa0
def v1301 : W := 0x7e00fc00ff00297f04fc00ada0
def v1302 : W := 0x380000007000003041208060202
def v1303 : W := 0x380000000000007841208000000
def v1304 : W := 0x2000070040000720400440404004
def v1305 : W := 0x1c0000003800000c900000191000
def v1306 : W := 0x1c0000000000001c908100000000
def v1307 : W := 0x3800000070000068012000d0002
def v1308 : W := 0x1c00000038000018108100301011
def v1309 : W := 0x1c00000038000014808100290011
def v1310 : W := 0x2040000040c00020400000404000
def v1311 : W := 0x200007004000c700000000000000
def v1312 : W := 0x204007e278f8ff204004c070f0b5
def v1313 : W := 0x2041c7e040c0ff306185e060e0b5
def v1314 : W := 0x20403ffc40c0c7224036d944c4c6
def v1315 : W := 0x23c607fc47c707234416d846c686
def v1316 : W := 0x2380000047000021440000424200
def v1317 : W := 0x207807e040f8c7287104e050f0a4
def v1318 : W := 0x2380070047000702001200040002
def v1319 : W := 0x23c007e047c0c7234416c846c286
def v1320 : W := 0x23803ffc4700c7234436d946c6c6
def v1321 : W := 0x3c00070078000710008100200011
def v1322 : W := 0x3c00070000000038508540000000
def v1323 : W := 0x3c00000078000028500000505000
def v1324 : W := 0x3c01c7e07800ff387185e070f0b5
def v1325 : W := 0x3f8000000000002dd40000000000
def v1326 : W := 0x3c7807e078f807387185e070f0b5
def v1327 : W := 0x3c4007e078c0c7385085c070d095
def v1328 : W := 0x3f8000007f000004800000090000
def v1329 : W := 0x3f80070000000016809300000000
def v1330 : W := 0x3f8007007f000737c497486f4217
def v1331 : W := 0x3f8007007f00072fd416485f5206
def v1332 : W := 0x3f8007007f00073ed097407d5017
def v1333 : W := 0x3ffe07fc0000003fff976c000000
def v1334 : W := 0x40060001800700c00a0002800900
def v1335 : W := 0x400038018000c000002001000040
def v1336 : W := 0x4006381d80070000002011000440
def v1337 : W := 0x4046000180c70000000000000000
def v1338 : W := 0x4007f8fd8007f8c02b68b780ade8
def v1339 : W := 0x404638fd80c7c0c00a6897808dc8
def v1340 : W := 0x404638fd80c7c0214424d942c6c4
def v1341 : W := 0x407e38fd80ffc0002b20b500ade0
def v1342 : W := 0x40463ffd80c7c7020036d90484c6
def v1343 : W := 0x4047f8fd80c7f8002168b500a4e8
def v1344 : W := 0x4380380187000002003201040042
def v1345 : W := 0x43803800000000c6805a00000000
def v1346 : W := 0x43800001870000c4800002890000
def v1347 : W := 0x4386000187070001040000020200
def v1348 : W := 0x43803803ff00ffc6807a03ad005b
def v1349 : W := 0x43860000000000c58e0000000000
def v1350 : W := 0x4381ff018700ffd680fb03ad005b
def v1351 : W := 0x4386381d870000c78e7a0f8d004a
def v1352 : W := 0x4386381d800700c78e7a1f800d48
def v1353 : W := 0x4386381d870700c58e68178b0f48
def v1354 : W := 0x4386381d870700c30e7a1f860f4a
def v1355 : W := 0x40003801800000c0006803800048
def v1356 : W := 0x4386381d870700c7847a1b8f064a
def v1357 : W := 0x4386381d870700c78e321b8f0f42
def v1358 : W := 0x4386381d870700c78e7a1d060642
def v1359 : W := 0x43fe000187ff00edde0002db5b00
def v1360 : W := 0x43c638fd87c7c0030432990686c2
def v1361 : W := 0x60463ffdc0c7c7204024d140c4c4
def v1362 : W := 0x63800001c7000000000000000000
def v1363 : W := 0x63803f01c700c7c6807a038d004a
def v1364 : W := 0x63803f01c700c723443649464246
def v1365 : W := 0x63803ffdc700c7020036d90484c6
def v1366 : W := 0x63803f03ff00ff02003203ad005b
def v1367 : W := 0x6381ff01c700ff1200fb0124005b
def v1368 : W := 0x63c03fe1c7c0c7224036c144c0c6
def v1369 : W := 0x63c600fdc7c700214404d842c684
def v1370 : W := 0x63c638fdc7c7c02144209142c6c0
def v1371 : W := 0x63c63ffdc7c7c7e7c47edbcfc6ce
def v1372 : W := 0x63c63ffdc7c7c7e34e7edfc6cfce
def v1373 : W := 0x63c63ffdc7c7c7e7ce36dbcfcfc6
def v1374 : W := 0x80380002003800c00a0002800900
def v1375 : W := 0x7f860001ff0700edde0002db5b00
def v1376 : W := 0x63fe0001c7ff00295e0000525b00
def v1377 : W := 0x63fe3ffdc7ffc72b5e36d956dfc6
def v1378 : W := 0x63fe3ffdc7ffc7236f36fd46efe6
def v1379 : W := 0x7f803f01ff00c71680b3012d0053
def v1380 : W := 0x7f803f01ff0007d680fb03ad005b
def v1381 : W := 0x7fc60001ffc7002dd400005b5200
def v1382 : W := 0x7f863f1c000000ffdedf4c000000
def v1383 : W := 0x7fc63ffdffc7c737c4b7d96fc6d7
def v1384 : W := 0x7fc63ffdffc7c72fd436d95fd6c6
def v1385 : W := 0x8001c0020000f800000000000000
def v1386 : W := 0x8001c002000038c0004802800008
def v1387 : W := 0x8039c00200383800210020002020
def v1388 : W := 0x8078000200f80000000000000000
def v1389 : W := 0x8039f8fe0038f8c02b68b780ade8
def v1390 : W := 0x8079c0e200f8f8287104e050f0a4
def v1391 : W := 0x8079c0e278f8ff002100a070f0b5
def v1392 : W := 0x8079c0e200f8f8c02b48a680a9a8
def v1393 : W := 0x63c7fffdc7c7ff3344ffd966c6df
def v1394 : W := 0x9c01c000000000d480c900000000
def v1395 : W := 0x8079f8fe00f8f8002168b500a4e8
def v1396 : W := 0x8079c7e200f8ff102185e020a0b5
def v1397 : W := 0x9c000002380000c4800002890000
def v1398 : W := 0x9c01c00238003810008100200011
def v1399 : W := 0x9c38000238380008100000101000
def v1400 : W := 0x9c380000000000cc9a0000000000
def v1401 : W := 0x9c01ff023800ffd680fb03ad005b
def v1402 : W := 0x9c39c00000000018318120000000
def v1403 : W := 0x9c39c002383838ccbb4826993928
def v1404 : W := 0x9c39c002383838dcb1c922b93039
def v1405 : W := 0x9c39c002383838d83bc926b03939
def v1406 : W := 0x9c79c0e238f838387185e070f0b5
def v1407 : W := 0xa079c7e240f8ff206104e040e0a4
def v1408 : W := 0x9c7fc0fc000000fdffcd6c000000
def v1409 : W := 0x9c7e000238ff00edde0002db5b00
def v1410 : W := 0xbc01c70000000010008100000000
def v1411 : W := 0xbc00000278000000000000000000
def v1412 : W := 0xbc01c7027800ffd480c902a90019
def v1413 : W := 0xbc01c7027800ff38508540705015
def v1414 : W := 0xbc01c7e27800ff102185e020a0b5
def v1415 : W := 0xbc39c70278383f38718560707035
def v1416 : W := 0xbc01ff027800ff1200fb0124005b
def v1417 : W := 0xbc78000000000028500000000000
def v1418 : W := 0xbc41c7e278c0ff304085c060c095
def v1419 : W := 0xbc79c0e278f8f8287100a050f0a0
def v1420 : W := 0xbc78070278f80738508540705015
def v1421 : W := 0xbc7800e278f800287104e050f0a4
def v1422 : W := 0x9c79c0e238f8f8183181a030b0b1
def v1423 : W := 0xbc79c7e3ffffff387185e2fbfbb5
def v1424 : W := 0xbc79c7e000f800387185e050f0a4
def v1425 : W := 0xbc79c7e00000ff387185e020a0b5
def v1426 : W := 0xbc79c7e0000000fcfbcd64000000
def v1427 : W := 0xbc79c7e200f8f8387185e000a0a0
def v1428 : W := 0xbc79c7e040c0c7387185e040c084
def v1429 : W := 0xbc79c7e278f8fff87bcde6f0f9bd
def v1430 : W := 0xbc79c7e278f8fffcfbcde470f0b5
def v1431 : W := 0xbc79c7e278f8fffcfb85e2f9f9b5
def v1432 : W := 0xbc79c7e278f8fffcf1cde2f9f0bd
def v1433 : W := 0xbc79c7e3fff8ff3871a5e3fdf0ff
def v1434 : W := 0xbc7fc7fe78ffff387b85f470fdb5
def v1435 : W := 0xbc79ffe278f8ff3a71ffe174f0ff
def v1436 : W := 0xbc79fffe78f8ff3871edf570f4fd
def v1437 : W := 0xbc7e000278ff00295e0000525b00
def v1438 : W := 0xbc7fc7fe78f8ff397f85ec70f0b5
def v1439 : W := 0xbc7fc7fc000000397f856c000000
def v1440 : W := 0xbfb9c700000000ffffdf6c000000
def v1441 : W := 0xbf81c7027f003fd680db02ad001b
def v1442 : W := 0xbff9c7e278f8ff3ff597e870f0b5
def v1443 : W := 0xbff9c7e00000003ff59768000000
def v1444 : W := 0xbff9c7e27ff8ff3df585e07bf2b5
def v1445 : W := 0xc001f8ff8000f8c02168b780a4e8
def v1446 : W := 0xc0000003800000c0000002800000
def v1447 : W := 0xc001f803ff00ffc0006803ad005b
def v1448 : W := 0xc079f8e380f8f8c02168a380a0e8
def v1449 : W := 0xc039f8038038f8c02b6827802968
def v1450 : W := 0xc001ff038000ffd200fb03a4005b
def v1451 : W := 0xc047f8ff80c7f8c00068938084c8
def v1452 : W := 0xc03ff81f803f38c02b6837802d68
def v1453 : W := 0xc07e38ff80ffc0c00a2093808dc0
def v1454 : W := 0xc07e381f80ff00c00a6817800d48
def v1455 : W := 0xc07ff8ff80fff8e97f68b7d2ffe8
def v1456 : W := 0xc07ff8ff80fff8e87b6cf7d0fdec
def v1457 : W := 0xc07ff8ff80fff8e16f6cffc2efec
def v1458 : W := 0xe3c7ffffc7c7ffe3447edbc6c6ce
def v1459 : W := 0xdc7e0003b8ff00cc9a0002991900
def v1460 : W := 0xc381f8038700f8c6807a038d004a
def v1461 : W := 0xc07fffff80ffffd02bedf7a0adfd
def v1462 : W := 0xc3fe000387ff00c58e00028b0b00
def v1463 : W := 0xc3fff8ff87fff8c5af68b78bafe8
def v1464 : W := 0xc3fff8ff87fff8c32f7abf86afea
def v1465 : W := 0xdc01f803b800f8d480e903a90059
def v1466 : W := 0xdc7ff8ffb8fff8d83be9b7b0bdf9
def v1467 : W := 0xdc7ff8ffb8fff8ccbb68b799bde8
def v1468 : W := 0xdfbff81c000000dfbfdb2c000000
def v1469 : W := 0xdf81f803bf0038d680fb03ad005b
def v1470 : W := 0xe381ff03c700ffc2007a0384004a
def v1471 : W := 0xe07fffffc0ffffe06b6cf7c0edec
def v1472 : W := 0xe3fff8ffc7fff8e16f68b7c2efe8
def v1473 : W := 0xe3fe3fffc7ffc7e34e36dbc6cfc6
def v1474 : W := 0xe3fe0003c7ff00e14e0002c24b00
def v1475 : W := 0xfc7e0003f8ff00e85a0002d05900
def v1476 : W := 0xfc79ffe3f8f8fff871ede3f0f0fd
def v1477 : W := 0xfc01ff03f800ffd000e903a00059
def v1478 : W := 0xfc7ff8fff8fff8e87b68b7d0fde8
def v1479 : W := 0xfc7fc7e3f8fffff87b85e2f0f9b5
def v1480 : W := 0xff800000000000c4800000000000
def v1481 : W := 0xff803f03ff00c7c68032038d0042
def v1482 : W := 0xff803803ff0000c6807a038d004a
def v1483 : W := 0xff81c003ff0038d480c902a90019
def v1484 : W := 0xff81ff01c700c7d680fb01040042
def v1485 : W := 0xff81ff000000ffd680fb0124005b
def v1486 : W := 0xff81ff00000000ffd4df48000000
def v1487 : W := 0xff81ff01870000d680fb038d004a
def v1488 : W := 0xff81ff038000f8d680fb03800048
def v1489 : W := 0xff81ff03ff00ffffd4fb03ff525b
def v1490 : W := 0xff81ff03ff00fffed0ff43fd505f
def v1491 : W := 0xff81ff03ff00fff7c4ff4bef425f
def v1492 : W := 0xff81ff03fff8ffd680fb83fdf0ff
def v1493 : W := 0xff81ff03ff00ffffd4ff4bad005b
def v1494 : W := 0xff81ff03ffffffd680fb03ff5b5b
def v1495 : W := 0xff860003ff0700c58e00028b0b00
def v1496 : W := 0xff81ffffff00ffd680ffdbad84df
def v1497 : W := 0xff87ff1fff00ffd78efb0fad005b
def v1498 : W := 0xff87ff1c000000d78edb0c000000
def v1499 : W := 0xff87ff1fff07ffd784fb1baf065b
def v1500 : W := 0xffc1ffe3ffc0fff6c0ffc3edc0df
def v1501 : W := 0xffb9ff03ff00ffdebbfb27ad005b
def v1502 : W := 0xffb9ff00000000debbdb24000000
def v1503 : W := 0xffb9ff03ff38ffde9afb03bd195b
def v1504 : W := 0xffc7ff03ffc7fff7c4fb03ef425b
def v1505 : W := 0xffc63fffffc7c7e7c436dbcfc6c6
def v1506 : W := 0xffc60003ffc700e5c40002cb4200
def v1507 : W := 0xfff9ffe3ff00fffef1ff63ad005b
def v1508 : W := 0xfff9ffe278f8fffef1dfe070f0b5
def v1509 : W := 0xfff9ffe0000000fef1df60000000
def v1510 : W := 0xff81ffe3ff00ffd6a1ffe3ada0ff
def v1511 : W := 0xfffe0700000000ffde9748000000
def v1512 : W := 0xfffe00fc000000edff046c000000
def v1513 : W := 0xfffe00ffffff00edff00b6dbffa0
def v1514 : W := 0xfffe3f03ffffc7efde3203df5b42
def v1515 : W := 0xfffe0703ffff07fdde8542fb5b15
def v1516 : W := 0xfffe0703ffff07efde164adf5b06
def v1517 : W := 0xfffe0703ffff07ffde9302ff5b13
def v1518 : W := 0xfffe381fffff00efde321bdf5f42
def v1519 : W := 0xfffe381c000000efde5a0c000000
def v1520 : W := 0xffffc000000000fdffc924000000
def v1521 : W := 0xffffc7e278f8fffdff85e070f0b5
def v1522 : W := 0xffffc0e3fffff8edff00a2dbfba0
def v1523 : W := 0xffffc003ffff38fdff8122fb7b31
def v1524 : W := 0xffffc003ffff38fddec902fb5b19
def v1525 : W := 0xffffc7e0000000fdff8560000000
def v1526 : W := 0xffffff00000000ffdedb00000000
def v1527 : W := 0xffffff03ff00ffffdefb03ad005b
def v1528 : W := 0xfffffffc0000c7fffffffd0484c6
def v1529 : W := 0xffffffe3ffffffffffffe3fffbff
def v1530 : W := 0xfffffffc0000ffffffff6d24005b
def v1531 : W := 0xfffffffc0000ffffffdfec20a0b5
def v1532 : W := 0xfffffffc0000f8fffffffd00a4e8
def v1533 : W := 0xfffffffc00f800ffffdfec50f0a4
def v1534 : W := 0xfffffffc00c700ffffdffc42c684
def v1535 : W := 0xfffffffc40c0c7ffffdfec40c084
def v1536 : W := 0xfffffffc00ff00ffffdffc00ada0
def v1537 : W := 0xffffc003ffff38edff4826db7b28
def v1538 : W := 0xfffffffff8fffffffffffff0fdfd
def v1539 : W := 0xfffffffdc700c7ffffff6d040042
def v1540 : W := 0xfffffffd870000ffffff6f8d004a
def v1541 : W := 0xfffffffd80c7c0fffffffd0084c0
def v1542 : W := 0xfffffffd800700ffffff7f800d48
def v1543 : W := 0xfffffffd870700ffffff7d060642
def v1544 : W := 0xfffffffe00f8f8ffffdfec00a0a0
def v1545 : W := 0xffffffff8000f8ffffff6f800048
def v1546 : W := 0xffffffffc7ffffffffffffc6efee
def v1547 : W := 0xfffffffffffffff7efffffefefff
def v1548 : W := 0xfffffffffff8ffffffffeffdf0ff
def v1549 : W := 0xffffffffffc7ffffffffffefc6df
def v1550 : W := 0xffffffffffffffefff7effdfffee
def v1551 : W := 0xffffffffffffffffffb7fbfffff7
def v1552 : W := 0xfffffffffffffffefbfff7fdfdff
def v1553 : W := 0xfffffffffffffffdffedf7fbfffd
def v1554 : W := 0xfffffffffffffffb7ffffff6ffff
def v1555 : W := 0xfffffffffffffffff5fffbfff6ff
def v1556 : W := 0xffffffffffffffffdeffdbffdfdf
def v1557 : W := 0xfffffffffffffffffffbb7fffffb
def v1558 : W := 0xffffffffffffffffffffffadadfb
def v1559 : W := 0xfffffffffffffffffffffd76f6f7

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (4007717024 * 2 ^ 32 + 4007708672) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := (.node [v6,v1,v3,v7] (.node [v0,v1,v8,v9] (.node [v0,v10,v11,v12] (.node [v13,v14,v1,v3] .nil .nil) .nil) (.node [v15,v1,v16,v3] .nil .nil)) (.node [v2,v17,v18,v12] (.node [v19,v1,v3,v4] .nil .nil) (.node [v2,v3,v20,v21] .nil .nil)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4lll : BinaryTree (List W) := (.node [v22,v23,v0,v1,v4] (.node [v24,v25,v0,v2,v4] (.node [v24,v26,v0,v1,v2] (.node [v27,v13,v0,v1,v3] (.node [v28,v13,v0,v1,v3] (.node [v29,v15,v1,v2,v3] .nil .nil) .nil) (.node [v30,v6,v1,v3,v4] .nil .nil)) (.node [v24,v23,v0,v1,v4] (.node [v24,v13,v0,v1,v3] .nil .nil) (.node [v24,v31,v0,v2,v3] .nil .nil))) (.node [v24,v2,v32,v3,v4] (.node [v24,v33,v1,v2,v4] (.node [v24,v15,v1,v2,v3] (.node [v24,v0,v34,v3,v4] .nil .nil) .nil) (.node [v24,v6,v1,v3,v4] .nil .nil)) (.node [v22,v26,v0,v1,v2] (.node [v35,v15,v1,v2,v3] .nil .nil) (.node [v22,v13,v0,v1,v3] .nil .nil)))) (.node [v36,v0,v34,v3,v4] (.node [v22,v33,v1,v2,v4] (.node [v22,v0,v34,v3,v4] (.node [v22,v25,v0,v2,v4] (.node [v22,v31,v0,v2,v3] .nil .nil) .nil) (.node [v22,v15,v1,v2,v3] .nil .nil)) (.node [v22,v2,v32,v3,v4] (.node [v22,v6,v1,v3,v4] .nil .nil) (.node [v37,v6,v1,v3,v4] .nil .nil))) (.node [v38,v2,v32,v3,v4] (.node [v39,v15,v1,v2,v3] (.node [v40,v33,v1,v2,v4] .nil .nil) (.node [v41,v13,v0,v1,v3] .nil .nil)) (.node [v42,v15,v1,v2,v3] (.node [v43,v23,v0,v1,v4] .nil .nil) (.node [v44,v45,v1,v16,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lll : everyKey (rowOK 3 tree_3) tree_4lll = true := by decide +kernel
def tree_4llr : BinaryTree (List W) := (.node [v46,v0,v1,v2,v3] (.node [v47,v31,v0,v2,v3] (.node [v48,v49,v0,v1,v3] (.node [v48,v50,v14,v1,v3] (.node [v51,v13,v0,v1,v3] (.node [v44,v52,v1,v2,v3] .nil .nil) .nil) (.node [v48,v53,v0,v1,v3] .nil .nil)) (.node [v47,v13,v0,v1,v3] (.node [v47,v26,v0,v1,v2] .nil .nil) (.node [v47,v23,v0,v1,v4] .nil .nil))) (.node [v47,v6,v1,v3,v4] (.node [v47,v15,v1,v2,v3] (.node [v47,v0,v34,v3,v4] (.node [v47,v25,v0,v2,v4] .nil .nil) .nil) (.node [v47,v33,v1,v2,v4] .nil .nil)) (.node [v54,v2,v32,v3,v5] (.node [v47,v2,v32,v3,v4] .nil .nil) (.node [v55,v23,v0,v1,v5] .nil .nil)))) (.node [v26,v0,v10,v2,v5] (.node [v56,v26,v0,v1,v5] (.node [v57,v0,v1,v2,v4] (.node [v58,v2,v32,v4,v5] (.node [v59,v31,v0,v2,v5] .nil .nil) .nil) (.node [v60,v0,v1,v2,v4] .nil .nil)) (.node [v26,v61,v0,v2,v5] (.node [v26,v62,v0,v1,v2] .nil .nil) (.node [v26,v63,v0,v1,v2] .nil .nil))) (.node [v26,v0,v1,v2,v64] (.node [v26,v0,v1,v2,v65] (.node [v26,v0,v1,v66,v2] .nil .nil) (.node [v26,v0,v1,v2,v5] .nil .nil)) (.node [v26,v0,v1,v2,v12] (.node [v26,v0,v1,v2,v67] .nil .nil) (.node [v26,v0,v1,v11,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4llr : everyKey (rowOK 3 tree_3) tree_4llr = true := by decide +kernel
def tree_4ll : BinaryTree (List W) := .node [v44,v68,v1,v2,v3] tree_4lll tree_4llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by
  change (_ && everyKey _ tree_4lll && everyKey _ tree_4llr) = true
  rw [ok_tree_4lll, ok_tree_4llr]
  decide +kernel
def tree_4lrl : BinaryTree (List W) := (.node [v13,v0,v1,v3,v12] (.node [v13,v69,v0,v1,v5] (.node [v70,v32,v3,v4,v5] (.node [v71,v72,v1,v3,v4] (.node [v73,v74,v1,v3,v4] (.node [v75,v76,v3,v77,v5] .nil .nil) .nil) (.node [v78,v79,v1,v3,v4] .nil .nil)) (.node [v80,v0,v1,v3,v4] (.node [v81,v0,v1,v3,v4] .nil .nil) (.node [v82,v13,v0,v1,v3] .nil .nil))) (.node [v13,v0,v1,v3,v83] (.node [v13,v0,v1,v66,v3] (.node [v13,v63,v0,v1,v3] (.node [v13,v84,v0,v1,v3] .nil .nil) .nil) (.node [v13,v0,v1,v85,v3] .nil .nil)) (.node [v13,v0,v1,v3,v86] (.node [v13,v0,v1,v3,v5] .nil .nil) (.node [v13,v0,v1,v3,v87] .nil .nil)))) (.node [v23,v0,v1,v88,v5] (.node [v23,v89,v1,v4,v5] (.node [v23,v90,v0,v4,v5] (.node [v91,v0,v1,v2,v3] (.node [v13,v0,v1,v9,v5] .nil .nil) .nil) (.node [v23,v63,v0,v1,v4] .nil .nil)) (.node [v23,v0,v1,v66,v4] (.node [v23,v0,v92,v4,v5] .nil .nil) (.node [v23,v0,v1,v93,v4] .nil .nil))) (.node [v23,v0,v1,v4,v12] (.node [v23,v0,v1,v4,v5] (.node [v23,v0,v1,v4,v94] .nil .nil) (.node [v23,v0,v1,v4,v95] .nil .nil)) (.node [v96,v0,v1,v2,v4] (.node [v23,v97,v1,v4,v5] .nil .nil) (.node [v98,v6,v1,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrl : everyKey (rowOK 3 tree_3) tree_4lrl = true := by decide +kernel
def tree_4lrr : BinaryTree (List W) := (.node [v25,v99,v0,v2,v4] (.node [v31,v0,v100,v2,v3] (.node [v101,v0,v2,v3,v4] (.node [v102,v1,v103,v3,v7] (.node [v102,v1,v104,v3,v4] (.node [v102,v105,v1,v3,v4] .nil .nil) .nil) (.node [v106,v0,v2,v3,v4] .nil .nil)) (.node [v31,v107,v0,v2,v3] (.node [v108,v31,v2,v3,v5] .nil .nil) (.node [v31,v63,v0,v2,v3] .nil .nil))) (.node [v31,v0,v2,v3,v109] (.node [v31,v0,v2,v17,v5] (.node [v31,v0,v66,v2,v3] .nil .nil) (.node [v31,v0,v2,v3,v5] .nil .nil)) (.node [v31,v0,v2,v3,v12] (.node [v31,v0,v2,v3,v110] .nil .nil) (.node [v31,v2,v3,v18,v5] .nil .nil)))) (.node [v111,v1,v2,v3,v112] (.node [v25,v0,v2,v4,v12] (.node [v25,v0,v2,v4,v5] (.node [v25,v0,v66,v2,v4] (.node [v25,v63,v0,v2,v4] .nil .nil) .nil) (.node [v25,v0,v2,v4,v113] .nil .nil)) (.node [v114,v1,v2,v3,v20] (.node [v115,v6,v1,v3,v4] .nil .nil) (.node [v116,v1,v2,v3,v112] .nil .nil))) (.node [v63,v33,v1,v2,v4] (.node [v63,v0,v34,v3,v4] (.node [v117,v1,v2,v3,v118] .nil .nil) (.node [v63,v15,v1,v2,v3] .nil .nil)) (.node [v63,v2,v32,v3,v4] (.node [v63,v6,v1,v3,v4] .nil .nil) (.node [v119,v2,v32,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lrr : everyKey (rowOK 3 tree_3) tree_4lrr = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := .node [v120,v1,v103,v3,v4] tree_4lrl tree_4lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by
  change (_ && everyKey _ tree_4lrl && everyKey _ tree_4lrr) = true
  rw [ok_tree_4lrl, ok_tree_4lrr]
  decide +kernel
def tree_4l : BinaryTree (List W) := .node [v75,v76,v121,v4,v5] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rll : BinaryTree (List W) := (.node [v0,v34,v122,v3,v4] (.node [v123,v1,v2,v3,v4] (.node [v124,v1,v2,v3,v125] (.node [v126,v2,v3,v4,v21] (.node [v126,v1,v2,v3,v77] (.node [v126,v1,v76,v3,v4] .nil .nil) .nil) (.node [v127,v1,v2,v3,v4] .nil .nil)) (.node [v124,v1,v128,v3,v4] (.node [v124,v1,v2,v3,v129] .nil .nil) (.node [v130,v1,v2,v3,v4] .nil .nil))) (.node [v131,v1,v2,v3,v4] (.node [v89,v1,v132,v88,v5] (.node [v89,v92,v132,v4,v5] (.node [v14,v1,v2,v3,v4] .nil .nil) .nil) (.node [v89,v1,v133,v3,v4] .nil .nil)) (.node [v0,v34,v66,v3,v4] (.node [v0,v34,v134,v4,v5] .nil .nil) (.node [v0,v34,v135,v3,v4] .nil .nil)))) (.node [v0,v136,v2,v137,v12] (.node [v0,v138,v2,v3,v4] (.node [v0,v34,v3,v4,v12] (.node [v0,v34,v3,v4,v139] (.node [v0,v34,v3,v4,v5] .nil .nil) .nil) (.node [v0,v34,v140,v4,v5] .nil .nil)) (.node [v0,v141,v1,v2,v4] (.node [v0,v142,v1,v2,v3] .nil .nil) (.node [v0,v143,v1,v3,v4] .nil .nil))) (.node [v0,v144,v2,v3,v4] (.node [v0,v145,v2,v3,v7] (.node [v0,v146,v2,v4,v5] .nil .nil) (.node [v0,v147,v2,v17,v12] .nil .nil)) (.node [v0,v10,v2,v148,v12] (.node [v0,v149,v2,v88,v5] .nil .nil) (.node [v0,v10,v2,v3,v150] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rll : everyKey (rowOK 3 tree_3) tree_4rll = true := by decide +kernel
def tree_4rlr : BinaryTree (List W) := (.node [v0,v1,v151,v3,v4] (.node [v0,v1,v133,v3,v88] (.node [v0,v1,v152,v3,v150] (.node [v0,v1,v153,v2,v7] (.node [v0,v154,v2,v3,v4] (.node [v0,v10,v4,v11,v5] .nil .nil) .nil) (.node [v0,v1,v155,v3,v8] .nil .nil)) (.node [v0,v1,v156,v3,v157] (.node [v0,v1,v158,v3,v4] .nil .nil) (.node [v0,v1,v159,v3,v150] .nil .nil))) (.node [v0,v1,v160,v3,v161] (.node [v0,v1,v162,v3,v4] (.node [v0,v1,v163,v3,v4] (.node [v0,v1,v133,v4,v9] .nil .nil) .nil) (.node [v0,v1,v160,v3,v164] .nil .nil)) (.node [v0,v1,v165,v3,v4] (.node [v0,v1,v166,v3,v4] .nil .nil) (.node [v0,v1,v16,v3,v4] .nil .nil)))) (.node [v0,v1,v2,v3,v167] (.node [v0,v1,v2,v3,v168] (.node [v0,v1,v2,v169,v4] (.node [v0,v1,v2,v17,v112] (.node [v0,v1,v2,v170,v4] .nil .nil) .nil) (.node [v0,v1,v2,v171,v4] .nil .nil)) (.node [v0,v1,v2,v3,v7] (.node [v0,v1,v2,v3,v172] .nil .nil) (.node [v0,v1,v2,v3,v173] .nil .nil))) (.node [v0,v1,v2,v174,v175] (.node [v0,v1,v2,v3,v176] (.node [v0,v1,v2,v3,v177] .nil .nil) (.node [v0,v1,v2,v178,v7] .nil .nil)) (.node [v0,v1,v2,v150,v179] (.node [v0,v1,v2,v180,v181] .nil .nil) (.node [v0,v1,v2,v150,v9] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rlr : everyKey (rowOK 3 tree_3) tree_4rlr = true := by decide +kernel
def tree_4rl : BinaryTree (List W) := .node [v0,v10,v2,v88,v5] tree_4rll tree_4rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by
  change (_ && everyKey _ tree_4rll && everyKey _ tree_4rlr) = true
  rw [ok_tree_4rll, ok_tree_4rlr]
  decide +kernel
def tree_4rrl : BinaryTree (List W) := (.node [v182,v1,v160,v3,v4] (.node [v0,v2,v183,v3,v4] (.node [v0,v1,v11,v181,v12] (.node [v0,v1,v161,v12,v184] (.node [v0,v1,v185,v11,v5] (.node [v0,v1,v4,v186,v5] .nil .nil) .nil) (.node [v0,v1,v11,v181,v67] .nil .nil)) (.node [v0,v1,v157,v9,v12] (.node [v0,v1,v157,v9,v87] .nil .nil) (.node [v0,v187,v2,v3,v4] .nil .nil))) (.node [v0,v2,v3,v188,v189] (.node [v0,v2,v190,v77,v5] (.node [v0,v2,v191,v178,v4] (.node [v0,v2,v191,v3,v7] .nil .nil) .nil) (.node [v0,v2,v17,v77,v5] .nil .nil)) (.node [v0,v2,v3,v112,v192] (.node [v0,v2,v3,v193,v194] .nil .nil) (.node [v0,v2,v3,v112,v21] .nil .nil)))) (.node [v15,v1,v66,v2,v3] (.node [v195,v6,v1,v3,v4] (.node [v196,v15,v1,v2,v3] (.node [v197,v1,v2,v3,v4] (.node [v198,v1,v2,v3,v4] .nil .nil) .nil) (.node [v199,v33,v1,v2,v4] .nil .nil)) (.node [v15,v200,v2,v3,v5] (.node [v201,v15,v1,v2,v3] .nil .nil) (.node [v15,v202,v1,v2,v3] .nil .nil))) (.node [v15,v1,v2,v3,v203] (.node [v15,v1,v2,v3,v5] (.node [v15,v1,v2,v3,v204] .nil .nil) (.node [v15,v1,v2,v3,v205] .nil .nil)) (.node [v15,v2,v3,v21,v5] (.node [v15,v1,v2,v3,v12] .nil .nil) (.node [v206,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrl : everyKey (rowOK 3 tree_3) tree_4rrl = true := by decide +kernel
def tree_4rrr : BinaryTree (List W) := (.node [v1,v2,v3,v18,v150] (.node [v6,v1,v66,v3,v4] (.node [v33,v1,v2,v4,v207] (.node [v33,v1,v2,v208,v4] (.node [v33,v1,v66,v2,v4] (.node [v33,v209,v2,v4,v5] .nil .nil) .nil) (.node [v33,v1,v2,v4,v5] .nil .nil)) (.node [v33,v210,v2,v4,v5] (.node [v33,v1,v2,v4,v12] .nil .nil) (.node [v211,v1,v2,v3,v4] .nil .nil))) (.node [v6,v1,v3,v4,v212] (.node [v6,v1,v213,v3,v4] (.node [v6,v1,v214,v3,v4] .nil .nil) (.node [v6,v1,v3,v4,v5] .nil .nil)) (.node [v6,v1,v3,v4,v215] (.node [v6,v1,v3,v4,v216] .nil .nil) (.node [v6,v1,v3,v4,v12] .nil .nil)))) (.node [v2,v17,v4,v18,v5] (.node [v2,v32,v3,v4,v217] (.node [v2,v32,v121,v4,v5] (.node [v76,v32,v3,v4,v5] (.node [v66,v2,v32,v3,v4] .nil .nil) .nil) (.node [v2,v32,v3,v77,v5] .nil .nil)) (.node [v2,v32,v3,v4,v218] (.node [v2,v32,v3,v4,v5] .nil .nil) (.node [v2,v32,v3,v4,v12] .nil .nil))) (.node [v2,v3,v18,v194,v110] (.node [v2,v3,v129,v12,v219] (.node [v2,v3,v4,v220,v5] .nil .nil) (.node [v2,v3,v18,v185,v5] .nil .nil)) (.node [v2,v3,v118,v21,v205] (.node [v2,v3,v18,v194,v12] .nil .nil) (.node [v2,v3,v118,v21,v12] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rrr : everyKey (rowOK 3 tree_3) tree_4rrr = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := .node [v221,v1,v2,v3,v4] tree_4rrl tree_4rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by
  change (_ && everyKey _ tree_4rrl && everyKey _ tree_4rrr) = true
  rw [ok_tree_4rrl, ok_tree_4rrr]
  decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v1,v3,v112,v11] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v126,v1,v133,v3,v4] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5llllll : BinaryTree (List W) := (.node [v28,v0,v1,v2,v3,v164] (.node [v29,v0,v1,v128,v3,v4] (.node [v29,v0,v1,v16,v3,v4] (.node [v29,v44,v45,v1,v2,v3] (.node [v222,v0,v1,v2,v3,v4] .nil .nil) (.node [v29,v124,v1,v2,v3,v4] .nil .nil)) (.node [v29,v0,v1,v2,v3,v4] (.node [v29,v0,v1,v2,v3,v223] .nil .nil) (.node [v29,v0,v1,v2,v3,v125] .nil .nil))) (.node [v28,v14,v1,v2,v3,v4] (.node [v28,v48,v50,v0,v1,v3] (.node [v29,v224,v1,v2,v3,v4] .nil .nil) (.node [v28,v225,v0,v1,v3,v4] .nil .nil)) (.node [v28,v0,v1,v2,v3,v226] (.node [v28,v0,v1,v160,v3,v4] .nil .nil) (.node [v28,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v227,v0,v1,v2,v3,v4] (.node [v228,v0,v1,v2,v3,v4] (.node [v229,v230,v0,v2,v3,v4] (.node [v28,v182,v1,v2,v3,v4] .nil .nil) (.node [v231,v232,v0,v1,v2,v4] .nil .nil)) (.node [v233,v0,v1,v2,v3,v4] (.node [v234,v0,v1,v2,v3,v4] .nil .nil) (.node [v227,v54,v0,v1,v2,v3] .nil .nil))) (.node [v235,v0,v1,v2,v3,v4] (.node [v236,v0,v1,v2,v3,v4] (.node [v236,v55,v0,v1,v2,v3] .nil .nil) (.node [v237,v0,v1,v2,v238,v4] .nil .nil)) (.node [v239,v56,v0,v1,v3,v4] (.node [v240,v0,v1,v2,v241,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllll : everyKey (rowOK 4 tree_4) tree_5llllll = true := by decide +kernel
def tree_5lllllr : BinaryTree (List W) := (.node [v242,v0,v1,v2,v3,v4] (.node [v30,v126,v1,v2,v3,v4] (.node [v243,v0,v1,v2,v3,v4] (.node [v244,v0,v1,v2,v3,v4] (.node [v245,v0,v246,v2,v3,v4] .nil .nil) (.node [v247,v0,v1,v133,v3,v4] .nil .nil)) (.node [v248,v0,v1,v2,v3,v4] (.node [v249,v0,v250,v2,v3,v4] .nil .nil) (.node [v30,v102,v1,v103,v3,v4] .nil .nil))) (.node [v30,v251,v1,v2,v3,v4] (.node [v30,v0,v1,v2,v3,v4] (.node [v30,v0,v1,v133,v3,v4] .nil .nil) (.node [v30,v0,v1,v252,v3,v4] .nil .nil)) (.node [v253,v0,v1,v2,v3,v4] (.node [v254,v0,v1,v2,v3,v4] .nil .nil) (.node [v255,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v256,v0,v1,v2,v3,v4] (.node [v257,v108,v1,v2,v3,v4] (.node [v258,v0,v1,v2,v3,v4] (.node [v259,v0,v1,v2,v3,v4] .nil .nil) (.node [v260,v0,v261,v2,v3,v4] .nil .nil)) (.node [v262,v0,v1,v2,v3,v4] (.node [v257,v0,v1,v2,v3,v4] .nil .nil) (.node [v263,v0,v1,v2,v3,v4] .nil .nil))) (.node [v264,v0,v1,v2,v3,v4] (.node [v265,v0,v1,v2,v3,v4] (.node [v266,v0,v1,v2,v267,v4] .nil .nil) (.node [v268,v0,v1,v2,v3,v125] .nil .nil)) (.node [v269,v0,v1,v2,v3,v4] (.node [v269,v89,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllllr : everyKey (rowOK 4 tree_4) tree_5lllllr = true := by decide +kernel
def tree_5lllll : BinaryTree (List W) := .node [v239,v0,v1,v2,v3,v4] tree_5llllll tree_5lllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by
  change (_ && everyKey _ tree_5llllll && everyKey _ tree_5lllllr) = true
  rw [ok_tree_5llllll, ok_tree_5lllllr]
  decide +kernel
def tree_5llllrl : BinaryTree (List W) := (.node [v24,v69,v0,v1,v2,v4] (.node [v24,v59,v0,v1,v2,v4] (.node [v24,v54,v0,v1,v2,v3] (.node [v24,v48,v50,v0,v1,v3] (.node [v24,v270,v271,v0,v2,v3] .nil .nil) (.node [v24,v272,v273,v0,v1,v2] .nil .nil)) (.node [v24,v274,v275,v1,v2,v4] (.node [v24,v55,v0,v1,v2,v3] .nil .nil) (.node [v24,v276,v277,v0,v2,v4] .nil .nil))) (.node [v24,v75,v2,v3,v4,v219] (.node [v24,v58,v0,v1,v2,v4] (.node [v24,v278,v279,v0,v1,v4] .nil .nil) (.node [v24,v56,v0,v1,v3,v4] .nil .nil)) (.node [v24,v280,v281,v0,v3,v4] (.node [v24,v73,v72,v1,v3,v4] .nil .nil) (.node [v24,v70,v0,v1,v3,v4] .nil .nil)))) (.node [v24,v63,v1,v2,v3,v4] (.node [v24,v90,v0,v2,v3,v4] (.node [v24,v61,v0,v2,v3,v4] (.node [v24,v102,v1,v103,v3,v4] .nil .nil) (.node [v24,v282,v283,v2,v3,v4] .nil .nil)) (.node [v24,v284,v1,v2,v285,v4] (.node [v24,v108,v1,v2,v3,v4] .nil .nil) (.node [v24,v114,v1,v2,v3,v118] .nil .nil))) (.node [v24,v126,v1,v2,v3,v4] (.node [v24,v286,v1,v2,v3,v4] (.node [v24,v287,v1,v2,v3,v4] .nil .nil) (.node [v24,v288,v1,v2,v3,v4] .nil .nil)) (.node [v24,v289,v1,v2,v3,v4] (.node [v24,v290,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrl : everyKey (rowOK 4 tree_4) tree_5llllrl = true := by decide +kernel
def tree_5llllrr : BinaryTree (List W) := (.node [v24,v0,v1,v291,v3,v4] (.node [v24,v0,v10,v2,v3,v4] (.node [v24,v0,v200,v2,v3,v4] (.node [v24,v89,v1,v2,v3,v4] (.node [v24,v124,v1,v2,v3,v4] .nil .nil) (.node [v24,v0,v292,v293,v3,v4] .nil .nil)) (.node [v24,v0,v209,v2,v3,v4] (.node [v24,v0,v136,v2,v294,v4] .nil .nil) (.node [v24,v0,v147,v2,v3,v194] .nil .nil))) (.node [v24,v0,v1,v134,v2,v4] (.node [v24,v0,v295,v2,v3,v4] (.node [v24,v0,v296,v2,v3,v4] .nil .nil) (.node [v24,v0,v92,v2,v3,v4] .nil .nil)) (.node [v24,v0,v1,v155,v3,v157] (.node [v24,v0,v1,v132,v4,v184] .nil .nil) .nil))) (.node [v24,v0,v1,v2,v3,v4] (.node [v24,v0,v1,v2,v17,v4] (.node [v24,v0,v1,v76,v3,v4] (.node [v24,v0,v1,v16,v3,v4] .nil .nil) (.node [v24,v0,v1,v2,v148,v181] .nil .nil)) (.node [v24,v0,v1,v2,v3,v77] (.node [v24,v0,v1,v2,v121,v4] .nil .nil) (.node [v24,v0,v1,v2,v3,v88] .nil .nil))) (.node [v24,v0,v1,v297,v3,v4] (.node [v24,v0,v1,v2,v4,v9] (.node [v24,v0,v1,v2,v140,v4] .nil .nil) (.node [v24,v0,v1,v128,v3,v4] .nil .nil)) (.node [v24,v0,v298,v2,v3,v4] (.node [v24,v0,v1,v3,v4,v11] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllrr : everyKey (rowOK 4 tree_4) tree_5llllrr = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := .node [v24,v299,v1,v2,v3,v4] tree_5llllrl tree_5llllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by
  change (_ && everyKey _ tree_5llllrl && everyKey _ tree_5llllrr) = true
  rw [ok_tree_5llllrl, ok_tree_5llllrr]
  decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v24,v44,v45,v1,v2,v3] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrll : BinaryTree (List W) := (.node [v300,v0,v1,v2,v3,v4] (.node [v24,v206,v1,v2,v3,v4] (.node [v24,v301,v1,v2,v3,v4] (.node [v24,v0,v2,v3,v4,v21] (.node [v24,v0,v210,v2,v3,v4] .nil .nil) (.node [v24,v251,v1,v2,v3,v4] .nil .nil)) (.node [v24,v302,v1,v2,v3,v4] (.node [v24,v303,v1,v2,v3,v4] .nil .nil) (.node [v24,v304,v1,v2,v3,v4] .nil .nil))) (.node [v24,v97,v1,v2,v3,v4] (.node [v24,v305,v1,v2,v3,v4] (.node [v24,v306,v1,v2,v3,v4] .nil .nil) (.node [v24,v224,v1,v2,v3,v4] .nil .nil)) (.node [v24,v1,v2,v3,v4,v18] (.node [v24,v307,v1,v2,v3,v4] .nil .nil) (.node [v308,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v309,v0,v1,v2,v3,v4] (.node [v310,v0,v1,v2,v3,v4] (.node [v311,v0,v1,v2,v3,v4] (.node [v312,v0,v1,v2,v3,v4] .nil .nil) (.node [v313,v0,v1,v2,v3,v4] .nil .nil)) (.node [v314,v0,v1,v2,v3,v4] (.node [v315,v0,v1,v2,v3,v4] .nil .nil) (.node [v316,v0,v1,v2,v3,v4] .nil .nil))) (.node [v317,v126,v1,v2,v3,v4] (.node [v318,v0,v1,v2,v3,v4] (.node [v319,v0,v1,v2,v3,v4] .nil .nil) (.node [v320,v0,v1,v2,v3,v4] .nil .nil)) (.node [v321,v0,v322,v2,v3,v4] (.node [v323,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrll : everyKey (rowOK 4 tree_4) tree_5lllrll = true := by decide +kernel
def tree_5lllrlr : BinaryTree (List W) := (.node [v22,v270,v271,v0,v2,v3] (.node [v324,v0,v1,v2,v325,v4] (.node [v326,v0,v322,v2,v3,v4] (.node [v326,v230,v0,v2,v3,v4] (.node [v326,v327,v0,v2,v3,v4] .nil .nil) (.node [v326,v101,v0,v2,v3,v4] .nil .nil)) (.node [v328,v0,v1,v2,v3,v4] (.node [v326,v0,v246,v2,v3,v4] .nil .nil) (.node [v329,v0,v1,v2,v3,v4] .nil .nil))) (.node [v330,v0,v1,v2,v3,v4] (.node [v331,v0,v1,v2,v3,v4] (.node [v332,v0,v1,v2,v3,v4] .nil .nil) (.node [v333,v0,v1,v2,v3,v164] .nil .nil)) (.node [v334,v0,v1,v2,v3,v4] (.node [v334,v0,v1,v76,v3,v4] .nil .nil) (.node [v22,v44,v45,v1,v2,v3] .nil .nil)))) (.node [v22,v278,v279,v0,v1,v4] (.node [v22,v55,v0,v1,v2,v3] (.node [v22,v272,v273,v0,v1,v2] (.node [v22,v48,v50,v0,v1,v3] .nil .nil) (.node [v22,v54,v0,v1,v2,v3] .nil .nil)) (.node [v22,v276,v277,v0,v2,v4] (.node [v22,v274,v275,v1,v2,v4] .nil .nil) (.node [v22,v59,v0,v1,v2,v4] .nil .nil))) (.node [v22,v73,v72,v1,v3,v4] (.node [v22,v56,v0,v1,v3,v4] (.node [v22,v58,v0,v1,v2,v4] .nil .nil) (.node [v22,v75,v2,v3,v4,v219] .nil .nil)) (.node [v22,v335,v0,v1,v3,v4] (.node [v22,v280,v281,v0,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrlr : everyKey (rowOK 4 tree_4) tree_5lllrlr = true := by decide +kernel
def tree_5lllrl : BinaryTree (List W) := .node [v336,v0,v1,v2,v3,v4] tree_5lllrll tree_5lllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by
  change (_ && everyKey _ tree_5lllrll && everyKey _ tree_5lllrlr) = true
  rw [ok_tree_5lllrll, ok_tree_5lllrlr]
  decide +kernel
def tree_5lllrrl : BinaryTree (List W) := (.node [v22,v89,v1,v2,v3,v4] (.node [v22,v61,v0,v2,v3,v4] (.node [v22,v337,v0,v1,v3,v4] (.node [v22,v225,v0,v1,v3,v4] (.node [v22,v338,v0,v1,v3,v4] .nil .nil) (.node [v22,v70,v0,v1,v3,v4] .nil .nil)) (.node [v22,v69,v0,v1,v2,v4] (.node [v22,v80,v0,v1,v3,v4] .nil .nil) (.node [v22,v102,v1,v103,v3,v4] .nil .nil))) (.node [v22,v284,v1,v2,v285,v4] (.node [v22,v90,v0,v2,v3,v4] (.node [v22,v282,v283,v2,v3,v4] .nil .nil) (.node [v22,v108,v1,v2,v3,v4] .nil .nil)) (.node [v22,v339,v1,v2,v3,v4] (.node [v22,v114,v1,v2,v3,v118] .nil .nil) (.node [v22,v14,v1,v2,v3,v4] .nil .nil)))) (.node [v22,v0,v1,v134,v2,v4] (.node [v22,v0,v209,v2,v3,v4] (.node [v22,v0,v200,v2,v3,v4] (.node [v22,v0,v292,v293,v3,v4] .nil .nil) (.node [v22,v0,v136,v2,v294,v4] .nil .nil)) (.node [v22,v0,v10,v2,v3,v4] (.node [v22,v0,v147,v2,v3,v194] .nil .nil) (.node [v22,v0,v92,v2,v3,v4] .nil .nil))) (.node [v22,v0,v1,v340,v3,v4] (.node [v22,v0,v1,v155,v3,v157] (.node [v22,v0,v1,v132,v4,v184] .nil .nil) (.node [v22,v0,v1,v66,v3,v4] .nil .nil)) (.node [v22,v0,v1,v341,v3,v4] (.node [v22,v0,v1,v342,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrl : everyKey (rowOK 4 tree_4) tree_5lllrrl = true := by decide +kernel
def tree_5lllrrr : BinaryTree (List W) := (.node [v22,v0,v1,v2,v343,v4] (.node [v22,v0,v1,v2,v344,v4] (.node [v22,v0,v1,v160,v3,v4] (.node [v22,v0,v1,v345,v3,v4] (.node [v22,v0,v1,v133,v3,v4] .nil .nil) (.node [v22,v0,v1,v346,v3,v4] .nil .nil)) (.node [v22,v0,v1,v2,v148,v181] (.node [v22,v0,v1,v76,v3,v4] .nil .nil) (.node [v22,v0,v1,v2,v17,v4] .nil .nil))) (.node [v22,v0,v1,v2,v3,v88] (.node [v22,v0,v1,v2,v121,v4] (.node [v22,v0,v1,v2,v347,v4] .nil .nil) (.node [v22,v0,v1,v2,v3,v77] .nil .nil)) (.node [v22,v0,v1,v2,v348,v4] (.node [v22,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v22,v0,v210,v2,v3,v4] (.node [v22,v0,v1,v349,v3,v4] (.node [v22,v0,v1,v2,v4,v9] (.node [v22,v0,v1,v2,v140,v4] .nil .nil) (.node [v22,v0,v1,v252,v3,v4] .nil .nil)) (.node [v22,v0,v1,v350,v3,v4] (.node [v22,v0,v1,v351,v3,v4] .nil .nil) (.node [v22,v0,v1,v3,v4,v11] .nil .nil))) (.node [v22,v97,v1,v2,v3,v4] (.node [v22,v182,v1,v2,v3,v4] (.node [v22,v0,v2,v3,v4,v21] .nil .nil) (.node [v22,v352,v1,v2,v3,v4] .nil .nil)) (.node [v353,v0,v1,v2,v3,v4] (.node [v22,v1,v2,v3,v4,v18] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrrr : everyKey (rowOK 4 tree_4) tree_5lllrrr = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := .node [v22,v0,v1,v354,v3,v4] tree_5lllrrl tree_5lllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by
  change (_ && everyKey _ tree_5lllrrl && everyKey _ tree_5lllrrr) = true
  rw [ok_tree_5lllrrl, ok_tree_5lllrrr]
  decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v22,v355,v0,v1,v3,v4] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v24,v0,v356,v2,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrlll : BinaryTree (List W) := (.node [v357,v0,v1,v2,v3,v4] (.node [v358,v0,v1,v2,v3,v4] (.node [v359,v0,v1,v2,v3,v4] (.node [v360,v0,v1,v2,v3,v4] (.node [v361,v0,v1,v2,v3,v4] .nil .nil) (.node [v362,v0,v1,v2,v3,v4] .nil .nil)) (.node [v363,v0,v1,v2,v3,v4] (.node [v364,v0,v1,v2,v3,v4] .nil .nil) (.node [v365,v0,v1,v2,v3,v4] .nil .nil))) (.node [v366,v0,v1,v2,v3,v4] (.node [v367,v0,v1,v2,v3,v4] (.node [v368,v0,v1,v2,v3,v4] .nil .nil) (.node [v369,v0,v1,v2,v3,v4] .nil .nil)) (.node [v370,v0,v1,v2,v3,v4] (.node [v371,v0,v1,v2,v3,v4] .nil .nil) (.node [v372,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v36,v0,v1,v2,v3,v4] (.node [v373,v0,v1,v2,v3,v4] (.node [v37,v102,v1,v103,v3,v4] (.node [v374,v0,v1,v2,v3,v4] .nil .nil) (.node [v37,v0,v1,v2,v3,v4] .nil .nil)) (.node [v375,v0,v1,v2,v3,v4] (.node [v376,v0,v1,v2,v3,v4] .nil .nil) (.node [v36,v0,v292,v293,v3,v4] .nil .nil))) (.node [v377,v0,v1,v2,v267,v4] (.node [v377,v232,v0,v1,v2,v4] (.node [v377,v378,v0,v1,v2,v4] .nil .nil) (.node [v377,v60,v0,v1,v2,v4] .nil .nil)) (.node [v379,v0,v1,v2,v3,v4] (.node [v377,v0,v1,v2,v325,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlll : everyKey (rowOK 4 tree_4) tree_5llrlll = true := by decide +kernel
def tree_5llrllr : BinaryTree (List W) := (.node [v380,v0,v1,v3,v4,v11] (.node [v381,v0,v1,v2,v3,v125] (.node [v40,v284,v1,v2,v285,v4] (.node [v382,v0,v1,v2,v3,v4] (.node [v383,v0,v1,v2,v3,v4] .nil .nil) (.node [v384,v0,v1,v2,v3,v4] .nil .nil)) (.node [v381,v47,v0,v1,v2,v3] (.node [v40,v0,v1,v2,v3,v4] .nil .nil) (.node [v381,v46,v0,v1,v2,v3] .nil .nil))) (.node [v385,v1,v2,v3,v4,v18] (.node [v386,v0,v1,v2,v3,v4] (.node [v381,v0,v1,v2,v3,v164] .nil .nil) (.node [v385,v0,v1,v2,v3,v4] .nil .nil)) (.node [v39,v0,v1,v2,v3,v4] (.node [v39,v114,v1,v2,v3,v118] .nil .nil) (.node [v380,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v38,v0,v1,v2,v121,v4] (.node [v38,v58,v0,v1,v2,v4] (.node [v41,v0,v1,v2,v3,v4] (.node [v41,v0,v1,v155,v3,v157] .nil .nil) (.node [v38,v54,v0,v1,v2,v3] .nil .nil)) (.node [v38,v70,v0,v1,v3,v4] (.node [v38,v75,v2,v3,v4,v219] .nil .nil) (.node [v38,v0,v1,v76,v3,v4] .nil .nil))) (.node [v43,v90,v0,v2,v3,v4] (.node [v38,v0,v1,v2,v3,v4] (.node [v38,v0,v1,v2,v3,v77] .nil .nil) (.node [v43,v55,v0,v1,v2,v3] .nil .nil)) (.node [v43,v0,v92,v2,v3,v4] (.node [v43,v89,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrllr : everyKey (rowOK 4 tree_4) tree_5llrllr = true := by decide +kernel
def tree_5llrll : BinaryTree (List W) := .node [v387,v0,v1,v2,v3,v4] tree_5llrlll tree_5llrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by
  change (_ && everyKey _ tree_5llrlll && everyKey _ tree_5llrllr) = true
  rw [ok_tree_5llrlll, ok_tree_5llrllr]
  decide +kernel
def tree_5llrlrl : BinaryTree (List W) := (.node [v388,v0,v1,v2,v3,v4] (.node [v389,v0,v1,v2,v3,v4] (.node [v390,v0,v1,v2,v3,v4] (.node [v43,v0,v1,v2,v3,v4] (.node [v43,v0,v1,v2,v3,v88] .nil .nil) (.node [v43,v97,v1,v2,v3,v4] .nil .nil)) (.node [v391,v0,v1,v2,v3,v4] (.node [v392,v0,v1,v2,v3,v4] .nil .nil) (.node [v393,v0,v1,v2,v3,v4] .nil .nil))) (.node [v394,v0,v1,v2,v3,v4] (.node [v395,v0,v1,v2,v3,v4] (.node [v396,v0,v1,v2,v3,v4] .nil .nil) (.node [v397,v0,v1,v2,v3,v4] .nil .nil)) (.node [v398,v0,v1,v152,v3,v4] (.node [v399,v0,v1,v2,v400,v4] .nil .nil) (.node [v401,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v42,v0,v1,v2,v3,v4] (.node [v402,v0,v1,v2,v3,v4] (.node [v403,v0,v404,v2,v3,v4] (.node [v405,v2,v3,v4,v5,v219] .nil .nil) (.node [v406,v0,v1,v2,v3,v4] .nil .nil)) (.node [v42,v116,v1,v2,v3,v4] (.node [v42,v44,v45,v1,v2,v3] .nil .nil) (.node [v42,v0,v407,v1,v2,v3] .nil .nil))) (.node [v408,v0,v1,v2,v3,v4] (.node [v42,v409,v1,v2,v3,v4] (.node [v42,v0,v1,v2,v3,v112] .nil .nil) (.node [v410,v0,v1,v2,v3,v4] .nil .nil)) (.node [v411,v0,v1,v2,v3,v4] (.node [v412,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrl : everyKey (rowOK 4 tree_4) tree_5llrlrl = true := by decide +kernel
def tree_5llrlrr : BinaryTree (List W) := (.node [v44,v413,v1,v2,v3,v5] (.node [v44,v196,v45,v1,v2,v3] (.node [v44,v124,v1,v2,v3,v4] (.node [v44,v116,v1,v2,v3,v4] (.node [v44,v47,v45,v1,v2,v3] .nil .nil) (.node [v44,v63,v45,v1,v2,v3] .nil .nil)) (.node [v44,v0,v1,v2,v3,v125] (.node [v44,v0,v1,v16,v3,v4] .nil .nil) (.node [v44,v0,v1,v2,v3,v112] .nil .nil))) (.node [v44,v45,v1,v2,v3,v203] (.node [v44,v45,v1,v66,v2,v3] (.node [v44,v414,v1,v2,v3,v5] .nil .nil) (.node [v44,v45,v1,v2,v3,v5] .nil .nil)) (.node [v44,v15,v1,v2,v3,v5] (.node [v44,v45,v1,v2,v3,v12] .nil .nil) .nil))) (.node [v415,v0,v416,v2,v3,v4] (.node [v417,v63,v1,v2,v3,v4] (.node [v44,v1,v2,v3,v18,v5] (.node [v44,v1,v2,v3,v77,v5] .nil .nil) (.node [v44,v2,v3,v4,v21,v5] .nil .nil)) (.node [v418,v0,v1,v2,v3,v4] (.node [v419,v116,v1,v2,v3,v4] .nil .nil) (.node [v420,v0,v1,v2,v3,v4] .nil .nil))) (.node [v270,v271,v0,v66,v2,v3] (.node [v270,v271,v63,v0,v2,v3] (.node [v270,v47,v271,v0,v2,v3] .nil .nil) (.node [v270,v271,v0,v100,v2,v3] .nil .nil)) (.node [v270,v271,v0,v2,v3,v109] (.node [v270,v271,v0,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlrr : everyKey (rowOK 4 tree_4) tree_5llrlrr = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := .node [v44,v270,v2,v3,v5,v219] tree_5llrlrl tree_5llrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by
  change (_ && everyKey _ tree_5llrlrl && everyKey _ tree_5llrlrr) = true
  rw [ok_tree_5llrlrl, ok_tree_5llrlrr]
  decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v43,v0,v1,v132,v4,v184] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrll : BinaryTree (List W) := (.node [v421,v0,v1,v2,v3,v4] (.node [v422,v0,v1,v4,v5,v184] (.node [v270,v0,v423,v2,v3,v5] (.node [v270,v424,v0,v2,v3,v5] (.node [v270,v31,v0,v2,v3,v5] .nil .nil) (.node [v270,v0,v1,v2,v3,v150] .nil .nil)) (.node [v270,v0,v2,v3,v21,v5] (.node [v270,v0,v2,v3,v77,v5] .nil .nil) (.node [v270,v2,v3,v4,v18,v5] .nil .nil))) (.node [v51,v0,v1,v2,v3,v4] (.node [v51,v425,v0,v1,v2,v3] (.node [v51,v48,v50,v0,v1,v3] .nil .nil) (.node [v51,v0,v1,v152,v3,v4] .nil .nil)) (.node [v51,v0,v1,v426,v3,v4] (.node [v51,v0,v1,v2,v3,v150] .nil .nil) (.node [v427,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v48,v50,v0,v1,v3,v5] (.node [v48,v47,v50,v0,v1,v3] (.node [v428,v0,v1,v2,v3,v4] (.node [v429,v0,v1,v2,v3,v4] .nil .nil) (.node [v48,v272,v0,v1,v5,v184] .nil .nil)) (.node [v48,v50,v0,v1,v66,v3] (.node [v48,v50,v63,v0,v1,v3] .nil .nil) (.node [v48,v50,v0,v1,v85,v3] .nil .nil))) (.node [v48,v14,v1,v2,v3,v4] (.node [v48,v50,v0,v1,v3,v12] (.node [v48,v50,v0,v1,v3,v86] .nil .nil) (.node [v48,v13,v0,v1,v3,v5] .nil .nil)) (.node [v48,v0,v1,v160,v3,v4] (.node [v48,v0,v1,v152,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrll : everyKey (rowOK 4 tree_4) tree_5llrrll = true := by decide +kernel
def tree_5llrrlr : BinaryTree (List W) := (.node [v272,v26,v0,v1,v2,v5] (.node [v430,v0,v1,v2,v431,v4] (.node [v48,v0,v1,v3,v88,v5] (.node [v48,v0,v1,v432,v3,v5] (.node [v48,v0,v1,v2,v3,v150] .nil .nil) (.node [v48,v0,v1,v433,v3,v5] .nil .nil)) (.node [v48,v0,v1,v4,v9,v5] (.node [v48,v0,v1,v3,v11,v5] .nil .nil) (.node [v434,v0,v1,v66,v3,v4] .nil .nil))) (.node [v272,v273,v0,v1,v2,v65] (.node [v272,v273,v63,v0,v1,v2] (.node [v272,v47,v273,v0,v1,v2] .nil .nil) (.node [v272,v273,v0,v1,v66,v2] .nil .nil)) (.node [v272,v273,v0,v1,v2,v64] (.node [v272,v273,v0,v1,v2,v5] .nil .nil) (.node [v272,v273,v0,v1,v2,v12] .nil .nil)))) (.node [v435,v0,v1,v2,v3,v4] (.node [v272,v0,v1,v2,v88,v5] (.node [v272,v0,v1,v2,v3,v112] (.node [v272,v0,v1,v436,v2,v5] .nil .nil) (.node [v272,v0,v1,v2,v437,v5] .nil .nil)) (.node [v272,v0,v1,v4,v11,v5] (.node [v272,v0,v1,v2,v9,v5] .nil .nil) (.node [v438,v0,v1,v2,v3,v12] .nil .nil))) (.node [v439,v0,v1,v2,v3,v4] (.node [v440,v0,v1,v2,v3,v4] (.node [v441,v0,v1,v2,v3,v4] .nil .nil) (.node [v439,v54,v0,v1,v2,v3] .nil .nil)) (.node [v442,v0,v1,v2,v3,v4] (.node [v442,v55,v0,v1,v2,v3] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrlr : everyKey (rowOK 4 tree_4) tree_5llrrlr = true := by decide +kernel
def tree_5llrrl : BinaryTree (List W) := .node [v48,v0,v1,v2,v3,v164] tree_5llrrll tree_5llrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by
  change (_ && everyKey _ tree_5llrrll && everyKey _ tree_5llrrlr) = true
  rw [ok_tree_5llrrll, ok_tree_5llrrlr]
  decide +kernel
def tree_5llrrrl : BinaryTree (List W) := (.node [v47,v102,v1,v103,v3,v4] (.node [v47,v58,v0,v1,v2,v4] (.node [v47,v276,v277,v0,v2,v4] (.node [v47,v46,v0,v1,v2,v3] (.node [v47,v55,v0,v1,v2,v3] .nil .nil) (.node [v47,v274,v275,v1,v2,v4] .nil .nil)) (.node [v47,v59,v0,v1,v2,v4] (.node [v47,v443,v0,v1,v2,v3] .nil .nil) (.node [v47,v278,v279,v0,v1,v4] .nil .nil))) (.node [v47,v280,v281,v0,v3,v4] (.node [v47,v75,v2,v3,v4,v219] (.node [v47,v56,v0,v1,v3,v4] .nil .nil) (.node [v47,v73,v72,v1,v3,v4] .nil .nil)) (.node [v47,v70,v0,v1,v3,v4] (.node [v47,v425,v0,v1,v2,v3] .nil .nil) (.node [v47,v69,v0,v1,v2,v4] .nil .nil)))) (.node [v47,v444,v0,v1,v2,v3] (.node [v47,v90,v0,v2,v3,v4] (.node [v47,v61,v0,v2,v3,v4] (.node [v47,v445,v0,v1,v2,v3] .nil .nil) (.node [v47,v282,v283,v2,v3,v4] .nil .nil)) (.node [v47,v284,v1,v2,v285,v4] (.node [v47,v108,v1,v2,v3,v4] .nil .nil) (.node [v47,v114,v1,v2,v3,v118] .nil .nil))) (.node [v47,v0,v200,v2,v3,v4] (.node [v47,v0,v292,v293,v3,v4] (.node [v47,v89,v1,v2,v3,v4] .nil .nil) (.node [v47,v0,v407,v1,v2,v3] .nil .nil)) (.node [v47,v0,v209,v2,v3,v4] (.node [v47,v0,v136,v2,v294,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrl : everyKey (rowOK 4 tree_4) tree_5llrrrl = true := by decide +kernel
def tree_5llrrrr : BinaryTree (List W) := (.node [v47,v0,v1,v2,v3,v77] (.node [v47,v0,v1,v446,v2,v3] (.node [v47,v0,v92,v2,v3,v4] (.node [v47,v0,v10,v2,v3,v4] (.node [v47,v0,v447,v1,v2,v3] .nil .nil) (.node [v47,v0,v448,v2,v3,v4] .nil .nil)) (.node [v47,v0,v1,v132,v4,v184] (.node [v47,v0,v1,v134,v2,v4] .nil .nil) (.node [v47,v0,v1,v155,v3,v157] .nil .nil))) (.node [v47,v0,v1,v2,v17,v4] (.node [v47,v0,v1,v2,v148,v181] (.node [v47,v0,v1,v76,v3,v4] .nil .nil) (.node [v47,v0,v1,v2,v449,v3] .nil .nil)) (.node [v47,v0,v1,v2,v121,v4] (.node [v47,v0,v1,v2,v450,v4] .nil .nil) .nil))) (.node [v47,v0,v1,v2,v3,v451] (.node [v47,v0,v1,v2,v3,v452] (.node [v47,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v3,v88] .nil .nil) (.node [v47,v0,v1,v2,v3,v453] .nil .nil)) (.node [v47,v0,v1,v2,v3,v112] (.node [v47,v0,v1,v2,v3,v454] .nil .nil) (.node [v47,v0,v1,v2,v3,v455] .nil .nil))) (.node [v47,v0,v1,v2,v456,v4] (.node [v47,v0,v1,v2,v3,v457] (.node [v47,v0,v1,v2,v3,v150] .nil .nil) (.node [v47,v0,v1,v2,v3,v12] .nil .nil)) (.node [v47,v0,v1,v2,v4,v9] (.node [v47,v0,v1,v2,v140,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrrr : everyKey (rowOK 4 tree_4) tree_5llrrrr = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := .node [v47,v0,v147,v2,v3,v194] tree_5llrrrl tree_5llrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by
  change (_ && everyKey _ tree_5llrrrl && everyKey _ tree_5llrrrr) = true
  rw [ok_tree_5llrrrl, ok_tree_5llrrrr]
  decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v47,v54,v0,v1,v2,v3] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v270,v271,v0,v2,v3,v12] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v458,v0,v1,v2,v3,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrllll : BinaryTree (List W) := (.node [v459,v0,v1,v2,v3,v12] (.node [v460,v0,v1,v2,v3,v77] (.node [v47,v97,v1,v2,v3,v4] (.node [v47,v0,v210,v2,v3,v4] (.node [v47,v0,v461,v2,v3,v4] .nil .nil) (.node [v47,v0,v2,v3,v4,v21] .nil .nil)) (.node [v462,v0,v1,v2,v3,v88] (.node [v47,v1,v2,v3,v4,v18] .nil .nil) (.node [v462,v0,v1,v2,v3,v4] .nil .nil))) (.node [v463,v0,v1,v2,v3,v4] (.node [v464,v0,v1,v2,v3,v4] (.node [v460,v0,v1,v2,v3,v4] .nil .nil) (.node [v465,v0,v1,v2,v3,v4] .nil .nil)) (.node [v466,v0,v1,v2,v3,v4] (.node [v467,v0,v1,v2,v3,v4] .nil .nil) (.node [v468,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v54,v0,v1,v2,v121,v5] (.node [v54,v70,v0,v1,v3,v5] (.node [v54,v58,v0,v1,v2,v5] (.node [v469,v0,v1,v2,v3,v12] .nil .nil) (.node [v54,v75,v2,v3,v5,v219] .nil .nil)) (.node [v54,v0,v1,v66,v2,v3] (.node [v54,v63,v0,v1,v2,v3] .nil .nil) (.node [v54,v0,v1,v76,v3,v5] .nil .nil))) (.node [v470,v0,v1,v2,v3,v4] (.node [v54,v0,v1,v2,v3,v5] (.node [v54,v0,v1,v2,v3,v217] .nil .nil) (.node [v54,v0,v1,v2,v3,v12] .nil .nil)) (.node [v55,v90,v0,v2,v3,v5] (.node [v471,v0,v1,v2,v3,v12] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllll : everyKey (rowOK 4 tree_4) tree_5lrllll = true := by decide +kernel
def tree_5lrlllr : BinaryTree (List W) := (.node [v46,v0,v1,v2,v3,v472] (.node [v55,v97,v1,v2,v3,v5] (.node [v55,v0,v1,v66,v2,v3] (.node [v55,v0,v92,v2,v3,v5] (.node [v55,v89,v1,v2,v3,v5] .nil .nil) (.node [v55,v0,v1,v132,v5,v184] .nil .nil)) (.node [v55,v0,v1,v2,v3,v5] (.node [v55,v0,v1,v2,v3,v94] .nil .nil) (.node [v55,v0,v1,v2,v3,v12] .nil .nil))) (.node [v473,v0,v1,v2,v3,v5] (.node [v474,v0,v1,v2,v3,v5] (.node [v475,v0,v1,v2,v3,v12] .nil .nil) (.node [v476,v0,v1,v2,v3,v5] .nil .nil)) (.node [v477,v0,v1,v2,v3,v5] (.node [v478,v0,v1,v2,v3,v5] .nil .nil) (.node [v46,v0,v1,v2,v3] .nil .nil)))) (.node [v479,v0,v1,v2,v3,v4] (.node [v480,v0,v136,v2,v4,v5] (.node [v46,v0,v1,v2,v3,v5] (.node [v46,v0,v1,v2,v3,v4] .nil .nil) (.node [v46,v0,v1,v2,v3,v12] .nil .nil)) (.node [v481,v0,v1,v2,v3,v4] (.node [v482,v0,v1,v2,v3,v4] .nil .nil) (.node [v483,v0,v1,v2,v3,v4] .nil .nil))) (.node [v274,v484,v1,v2,v4,v5] (.node [v274,v63,v275,v1,v2,v4] (.node [v485,v0,v486,v1,v2,v4] .nil .nil) (.node [v274,v199,v275,v1,v2,v4] .nil .nil)) (.node [v274,v275,v1,v66,v2,v4] (.node [v274,v275,v209,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlllr : everyKey (rowOK 4 tree_4) tree_5lrlllr = true := by decide +kernel
def tree_5lrlll : BinaryTree (List W) := .node [v55,v63,v0,v1,v2,v3] tree_5lrllll tree_5lrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by
  change (_ && everyKey _ tree_5lrllll && everyKey _ tree_5lrlllr) = true
  rw [ok_tree_5lrllll, ok_tree_5lrlllr]
  decide +kernel
def tree_5lrllrl : BinaryTree (List W) := (.node [v276,v0,v1,v4,v11,v5] (.node [v276,v277,v63,v0,v2,v4] (.node [v274,v33,v1,v2,v4,v5] (.node [v274,v275,v1,v2,v4,v12] (.node [v274,v275,v1,v2,v4,v207] .nil .nil) (.node [v274,v275,v210,v2,v4,v5] .nil .nil)) (.node [v487,v0,v1,v2,v3,v4] (.node [v488,v63,v1,v2,v3,v4] .nil .nil) (.node [v489,v0,v1,v2,v3,v4] .nil .nil))) (.node [v276,v90,v0,v2,v4,v5] (.node [v276,v277,v0,v2,v4,v5] (.node [v276,v277,v0,v66,v2,v4] .nil .nil) (.node [v276,v277,v0,v2,v4,v12] .nil .nil)) (.node [v276,v89,v1,v2,v4,v5] (.node [v276,v25,v0,v2,v4,v5] .nil .nil) (.node [v276,v0,v1,v2,v88,v5] .nil .nil)))) (.node [v273,v0,v1,v2,v3,v150] (.node [v490,v0,v1,v2,v4,v5] (.node [v276,v0,v210,v2,v4,v5] (.node [v276,v0,v491,v2,v4,v5] .nil .nil) (.node [v492,v0,v1,v2,v4,v5] .nil .nil)) (.node [v273,v26,v0,v1,v2,v5] (.node [v493,v0,v1,v2,v3,v4] .nil .nil) (.node [v273,v0,v10,v2,v4,v5] .nil .nil))) (.node [v494,v0,v1,v2,v3,v4] (.node [v495,v0,v1,v2,v3,v4] (.node [v273,v0,v1,v2,v496,v5] .nil .nil) (.node [v497,v0,v1,v2,v3,v4] .nil .nil)) (.node [v498,v0,v2,v4,v21,v5] (.node [v498,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrl : everyKey (rowOK 4 tree_4) tree_5lrllrl = true := by decide +kernel
def tree_5lrllrr : BinaryTree (List W) := (.node [v278,v279,v0,v1,v4,v95] (.node [v378,v0,v486,v1,v2,v4] (.node [v59,v0,v1,v2,v4,v12] (.node [v59,v0,v1,v66,v2,v4] (.node [v59,v0,v147,v2,v194,v5] .nil .nil) (.node [v59,v0,v1,v2,v4,v5] .nil .nil)) (.node [v378,v60,v0,v1,v2,v4] (.node [v499,v500,v0,v1,v2,v4] .nil .nil) (.node [v378,v500,v0,v1,v2,v4] .nil .nil))) (.node [v278,v279,v0,v1,v66,v4] (.node [v378,v0,v1,v2,v400,v4] (.node [v378,v0,v501,v1,v2,v4] .nil .nil) (.node [v278,v279,v63,v0,v1,v4] .nil .nil)) (.node [v278,v279,v0,v1,v4,v5] (.node [v278,v279,v0,v1,v93,v4] .nil .nil) .nil))) (.node [v58,v63,v0,v1,v2,v4] (.node [v278,v0,v1,v502,v4,v5] (.node [v278,v23,v0,v1,v4,v5] (.node [v278,v279,v0,v1,v4,v12] .nil .nil) (.node [v278,v0,v1,v133,v3,v4] .nil .nil)) (.node [v58,v70,v0,v1,v4,v5] (.node [v58,v75,v2,v4,v5,v219] .nil .nil) (.node [v58,v277,v0,v2,v4,v5] .nil .nil))) (.node [v58,v0,v1,v2,v77,v5] (.node [v58,v0,v1,v66,v2,v4] (.node [v58,v0,v136,v2,v4,v5] .nil .nil) (.node [v58,v0,v1,v76,v4,v5] .nil .nil)) (.node [v58,v0,v1,v2,v4,v5] (.node [v58,v0,v1,v2,v4,v217] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllrr : everyKey (rowOK 4 tree_4) tree_5lrllrr = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := .node [v59,v63,v0,v1,v2,v4] tree_5lrllrl tree_5lrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by
  change (_ && everyKey _ tree_5lrllrl && everyKey _ tree_5lrllrr) = true
  rw [ok_tree_5lrllrl, ok_tree_5lrllrr]
  decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v274,v275,v1,v2,v4,v5] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrll : BinaryTree (List W) := (.node [v503,v0,v1,v2,v3,v4] (.node [v504,v0,v1,v66,v3,v4] (.node [v505,v0,v1,v2,v4,v5] (.node [v506,v0,v1,v2,v4,v5] (.node [v58,v0,v210,v2,v4,v5] .nil .nil) (.node [v506,v0,v1,v2,v4,v12] .nil .nil)) (.node [v507,v0,v1,v2,v4,v5] (.node [v508,v0,v1,v2,v4,v5] .nil .nil) (.node [v509,v0,v1,v2,v4,v5] .nil .nil))) (.node [v60,v0,v1,v2,v4,v5] (.node [v60,v0,v1,v2,v3,v4] (.node [v60,v0,v1,v2,v510,v4] .nil .nil) (.node [v60,v0,v1,v2,v4] .nil .nil)) (.node [v511,v0,v1,v2,v17,v4] (.node [v60,v0,v1,v2,v4,v512] .nil .nil) (.node [v511,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v56,v0,v1,v3,v4,v5] (.node [v56,v62,v0,v1,v3,v4] (.node [v513,v0,v1,v2,v3,v4] (.node [v513,v56,v0,v1,v3,v4] .nil .nil) (.node [v514,v0,v1,v2,v3,v4] .nil .nil)) (.node [v56,v0,v1,v66,v3,v4] (.node [v56,v63,v0,v1,v3,v4] .nil .nil) (.node [v56,v0,v1,v148,v181,v5] .nil .nil))) (.node [v26,v0,v1,v2,v148,v5] (.node [v56,v0,v1,v3,v4,v12] (.node [v56,v0,v1,v3,v4,v67] .nil .nil) (.node [v515,v0,v1,v3,v4,v5] .nil .nil)) (.node [v26,v0,v1,v2,v4,v5] (.node [v26,v0,v1,v2,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrll : everyKey (rowOK 4 tree_4) tree_5lrlrll = true := by decide +kernel
def tree_5lrlrlr : BinaryTree (List W) := (.node [v75,v124,v1,v2,v3,v4] (.node [v516,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v2,v3,v4] (.node [v517,v0,v1,v2,v3,v4] (.node [v26,v0,v1,v2,v5] .nil .nil) (.node [v62,v0,v1,v2,v148,v181] .nil .nil)) (.node [v518,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v3,v4,v11] .nil .nil) (.node [v519,v0,v1,v2,v3,v4] .nil .nil))) (.node [v520,v0,v1,v2,v3,v4] (.node [v521,v0,v1,v2,v3,v4] (.node [v522,v0,v1,v2,v3,v4] .nil .nil) (.node [v523,v0,v1,v2,v3,v4] .nil .nil)) (.node [v75,v70,v3,v4,v5,v219] (.node [v524,v0,v2,v3,v4,v189] .nil .nil) (.node [v75,v63,v2,v3,v4,v219] .nil .nil)))) (.node [v75,v2,v3,v4,v12,v219] (.node [v75,v2,v121,v4,v5,v219] (.node [v75,v76,v3,v4,v5,v219] (.node [v75,v66,v2,v3,v4,v219] .nil .nil) (.node [v75,v2,v32,v3,v4,v5] .nil .nil)) (.node [v75,v2,v3,v4,v217,v219] (.node [v75,v2,v3,v77,v5,v219] .nil .nil) (.node [v75,v2,v3,v4,v5,v219] .nil .nil))) (.node [v525,v2,v3,v4,v5,v219] (.node [v526,v0,v1,v2,v3,v4] (.node [v527,v63,v1,v2,v3,v4] .nil .nil) (.node [v528,v0,v1,v2,v3,v4] .nil .nil)) (.node [v529,v0,v79,v1,v3,v4] (.node [v530,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrlr : everyKey (rowOK 4 tree_4) tree_5lrlrlr = true := by decide +kernel
def tree_5lrlrl : BinaryTree (List W) := .node [v26,v0,v1,v2,v181,v5] tree_5lrlrll tree_5lrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by
  change (_ && everyKey _ tree_5lrlrll && everyKey _ tree_5lrlrlr) = true
  rw [ok_tree_5lrlrll, ok_tree_5lrlrlr]
  decide +kernel
def tree_5lrlrrl : BinaryTree (List W) := (.node [v78,v102,v1,v2,v3,v4] (.node [v73,v72,v1,v3,v4,v5] (.node [v73,v195,v72,v1,v3,v4] (.node [v73,v0,v79,v1,v3,v4] (.node [v73,v124,v1,v2,v3,v4] .nil .nil) (.node [v73,v0,v1,v133,v3,v4] .nil .nil)) (.node [v73,v72,v1,v66,v3,v4] (.node [v73,v531,v1,v3,v4,v5] .nil .nil) (.node [v73,v72,v1,v214,v3,v4] .nil .nil))) (.node [v73,v6,v1,v3,v4,v5] (.node [v73,v72,v1,v3,v4,v216] (.node [v73,v72,v1,v3,v4,v212] .nil .nil) (.node [v73,v72,v1,v3,v4,v12] .nil .nil)) (.node [v532,v0,v1,v2,v3,v4] (.node [v71,v0,v1,v2,v3,v4] .nil .nil) (.node [v78,v98,v1,v2,v3,v4] .nil .nil)))) (.node [v533,v0,v1,v2,v3,v4] (.node [v78,v72,v1,v2,v3,v4] (.node [v78,v0,v1,v2,v3,v4] (.node [v78,v63,v1,v2,v3,v4] .nil .nil) (.node [v78,v534,v1,v2,v3,v4] .nil .nil)) (.node [v535,v0,v1,v2,v3,v4] (.node [v78,v304,v1,v2,v3,v4] .nil .nil) (.node [v536,v0,v1,v2,v3,v4] .nil .nil))) (.node [v280,v281,v0,v134,v4,v5] (.node [v537,v0,v1,v2,v3,v4] (.node [v538,v0,v1,v2,v3,v4] .nil .nil) (.node [v280,v281,v63,v0,v3,v4] .nil .nil)) (.node [v280,v281,v0,v135,v3,v4] (.node [v280,v281,v0,v66,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrl : everyKey (rowOK 4 tree_4) tree_5lrlrrl = true := by decide +kernel
def tree_5lrlrrr : BinaryTree (List W) := (.node [v50,v0,v1,v2,v3,v112] (.node [v539,v540,v0,v2,v3,v4] (.node [v280,v0,v34,v3,v4,v5] (.node [v280,v281,v0,v3,v4,v12] (.node [v280,v281,v0,v3,v4,v139] .nil .nil) (.node [v280,v281,v0,v140,v4,v5] .nil .nil)) (.node [v280,v0,v541,v3,v4,v5] (.node [v280,v0,v1,v160,v3,v4] .nil .nil) (.node [v542,v0,v1,v2,v3,v4] .nil .nil))) (.node [v543,v0,v1,v2,v3,v4] (.node [v544,v0,v1,v2,v3,v4] (.node [v539,v327,v0,v2,v3,v4] .nil .nil) (.node [v545,v0,v1,v2,v3,v4] .nil .nil)) (.node [v50,v0,v1,v133,v3,v4] (.node [v50,v13,v0,v1,v3,v5] .nil .nil) .nil))) (.node [v279,v0,v10,v2,v4,v5] (.node [v335,v0,v79,v1,v3,v4] (.node [v546,v0,v1,v2,v3,v4] (.node [v547,v0,v1,v2,v3,v4] .nil .nil) (.node [v335,v80,v0,v1,v3,v4] .nil .nil)) (.node [v279,v23,v0,v1,v4,v5] (.node [v335,v0,v1,v152,v3,v4] .nil .nil) (.node [v279,v548,v0,v1,v4,v5] .nil .nil))) (.node [v70,v0,v1,v66,v3,v4] (.node [v279,v0,v1,v160,v3,v4] (.node [v279,v0,v1,v549,v4,v5] .nil .nil) (.node [v70,v63,v0,v1,v3,v4] .nil .nil)) (.node [v70,v0,v1,v121,v4,v5] (.node [v70,v0,v1,v550,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrrr : everyKey (rowOK 4 tree_4) tree_5lrlrrr = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := .node [v280,v281,v0,v3,v4,v5] tree_5lrlrrl tree_5lrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by
  change (_ && everyKey _ tree_5lrlrrl && everyKey _ tree_5lrlrrr) = true
  rw [ok_tree_5lrlrrl, ok_tree_5lrlrrr]
  decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v73,v63,v72,v1,v3,v4] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v58,v0,v1,v2,v4,v12] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrlll : BinaryTree (List W) := (.node [v80,v0,v1,v2,v3,v4] (.node [v551,v0,v1,v3,v4,v5] (.node [v70,v0,v1,v3,v4,v12] (.node [v70,v0,v1,v3,v4,v5] (.node [v70,v0,v1,v3,v4,v217] .nil .nil) (.node [v70,v0,v1,v3,v4,v552] .nil .nil)) (.node [v553,v0,v1,v66,v3,v4] (.node [v554,v0,v1,v66,v3,v4] .nil .nil) (.node [v555,v0,v1,v3,v4,v5] .nil .nil))) (.node [v556,v0,v1,v3,v4,v5] (.node [v557,v0,v1,v3,v4,v5] (.node [v551,v0,v1,v3,v4,v12] .nil .nil) (.node [v557,v0,v1,v3,v4,v12] .nil .nil)) (.node [v558,v0,v1,v2,v3,v4] (.node [v559,v0,v1,v2,v3,v4] .nil .nil) (.node [v80,v0,v1,v66,v3,v4] .nil .nil)))) (.node [v560,v0,v1,v2,v3,v4] (.node [v561,v0,v1,v2,v3,v4] (.node [v80,v0,v1,v3,v4,v5] (.node [v80,v0,v1,v3,v4] .nil .nil) (.node [v80,v0,v1,v3,v4,v562] .nil .nil)) (.node [v563,v0,v1,v2,v3,v4] (.node [v564,v0,v1,v2,v3,v4] .nil .nil) (.node [v565,v0,v1,v2,v3,v4] .nil .nil))) (.node [v13,v0,v1,v3,v4,v5] (.node [v13,v0,v1,v155,v3,v5] (.node [v566,v0,v1,v2,v4,v5] .nil .nil) (.node [v13,v0,v1,v2,v3,v5] .nil .nil)) (.node [v13,v0,v1,v3,v5] (.node [v13,v0,v1,v3,v157,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlll : everyKey (rowOK 4 tree_4) tree_5lrrlll = true := by decide +kernel
def tree_5lrrllr : BinaryTree (List W) := (.node [v567,v0,v1,v66,v2,v3] (.node [v568,v0,v1,v2,v4,v5] (.node [v69,v0,v1,v2,v4,v5] (.node [v69,v0,v1,v155,v157,v5] (.node [v69,v63,v0,v1,v2,v4] .nil .nil) (.node [v69,v0,v1,v66,v2,v4] .nil .nil)) (.node [v69,v0,v1,v2,v4,v12] (.node [v69,v0,v1,v2,v4,v87] .nil .nil) (.node [v568,v0,v1,v66,v2,v4] .nil .nil))) (.node [v84,v0,v1,v2,v4,v9] (.node [v84,v0,v1,v155,v3,v157] (.node [v569,v0,v1,v2,v3,v4] .nil .nil) (.node [v84,v0,v1,v2,v3,v4] .nil .nil)) (.node [v570,v0,v1,v2,v3,v4] (.node [v571,v0,v1,v2,v3,v4] .nil .nil) (.node [v572,v0,v1,v2,v3,v12] .nil .nil)))) (.node [v573,v0,v1,v2,v3,v4] (.node [v23,v0,v1,v3,v4,v5] (.node [v23,v0,v1,v132,v4,v5] (.node [v567,v0,v1,v2,v3,v5] .nil .nil) (.node [v23,v0,v1,v2,v4,v5] .nil .nil)) (.node [v23,v0,v1,v4,v5,v184] (.node [v23,v0,v1,v4,v5] .nil .nil) (.node [v574,v0,v1,v2,v3,v4] .nil .nil))) (.node [v575,v0,v1,v2,v3,v4] (.node [v281,v0,v576,v3,v4,v5] (.node [v281,v0,v34,v3,v4,v5] .nil .nil) (.node [v577,v0,v1,v66,v3,v4] .nil .nil)) (.node [v578,v0,v1,v2,v3,v4] (.node [v579,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrllr : everyKey (rowOK 4 tree_4) tree_5lrrllr = true := by decide +kernel
def tree_5lrrll : BinaryTree (List W) := .node [v69,v84,v0,v1,v2,v4] tree_5lrrlll tree_5lrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by
  change (_ && everyKey _ tree_5lrrlll && everyKey _ tree_5lrrllr) = true
  rw [ok_tree_5lrrlll, ok_tree_5lrrllr]
  decide +kernel
def tree_5lrrlrl : BinaryTree (List W) := (.node [v102,v63,v1,v103,v3,v4] (.node [v98,v0,v1,v2,v3,v7] (.node [v98,v0,v145,v2,v3,v4] (.node [v98,v102,v1,v103,v3,v4] (.node [v580,v0,v1,v2,v3,v4] .nil .nil) (.node [v98,v0,v79,v1,v3,v4] .nil .nil)) (.node [v98,v0,v1,v581,v2,v3] (.node [v98,v0,v1,v153,v2,v4] .nil .nil) (.node [v98,v0,v1,v2,v3,v4] .nil .nil))) (.node [v98,v1,v2,v582,v3,v4] (.node [v98,v0,v1,v583,v3,v4] (.node [v98,v0,v1,v2,v178,v4] .nil .nil) (.node [v98,v0,v2,v191,v3,v4] .nil .nil)) (.node [v584,v0,v1,v2,v3,v4] (.node [v585,v0,v1,v2,v3,v4] .nil .nil) (.node [v120,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v102,v1,v586,v3,v4,v5] (.node [v102,v0,v1,v2,v3,v7] (.node [v102,v0,v79,v1,v3,v4] (.node [v102,v126,v1,v2,v3,v4] .nil .nil) (.node [v102,v0,v1,v133,v3,v4] .nil .nil)) (.node [v102,v1,v66,v103,v3,v4] (.node [v102,v6,v1,v3,v4,v5] .nil .nil) (.node [v102,v1,v213,v103,v3,v4] .nil .nil))) (.node [v587,v63,v1,v2,v3,v4] (.node [v102,v1,v103,v3,v4,v5] (.node [v102,v1,v588,v3,v4,v5] .nil .nil) (.node [v102,v1,v103,v3,v4,v12] .nil .nil)) (.node [v589,v0,v1,v2,v3,v4] (.node [v590,v0,v1,v66,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrl : everyKey (rowOK 4 tree_4) tree_5lrrlrl = true := by decide +kernel
def tree_5lrrlrr : BinaryTree (List W) := (.node [v591,v0,v2,v3,v4,v5] (.node [v592,v0,v1,v3,v4,v5] (.node [v593,v0,v1,v2,v3,v4] (.node [v594,v0,v1,v2,v3,v4] (.node [v595,v0,v1,v2,v3,v4] .nil .nil) (.node [v596,v0,v1,v2,v3,v4] .nil .nil)) (.node [v597,v0,v1,v2,v3,v4] (.node [v597,v0,v1,v134,v2,v4] .nil .nil) (.node [v598,v0,v1,v3,v4,v5] .nil .nil))) (.node [v277,v0,v2,v599,v4,v5] (.node [v277,v0,v76,v3,v4,v5] (.node [v277,v25,v0,v2,v4,v5] .nil .nil) (.node [v277,v0,v2,v3,v77,v5] .nil .nil)) (.node [v277,v2,v3,v4,v18,v5] (.node [v277,v0,v2,v140,v4,v5] .nil .nil) .nil))) (.node [v600,v0,v1,v2,v3,v4] (.node [v271,v0,v1,v2,v3,v112] (.node [v601,v0,v1,v2,v3,v4] (.node [v602,v0,v2,v3,v4,v5] .nil .nil) (.node [v271,v31,v0,v2,v3,v5] .nil .nil)) (.node [v271,v0,v2,v3,v603,v5] (.node [v271,v0,v2,v17,v4,v5] .nil .nil) (.node [v604,v0,v1,v2,v3,v4] .nil .nil))) (.node [v61,v63,v0,v2,v3,v4] (.node [v605,v0,v2,v3,v4,v5] (.node [v606,v0,v1,v2,v3,v4] .nil .nil) (.node [v605,v0,v2,v4,v9,v5] .nil .nil)) (.node [v61,v0,v2,v148,v181,v5] (.node [v61,v0,v66,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlrr : everyKey (rowOK 4 tree_4) tree_5lrrlrr = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := .node [v607,v0,v1,v2,v3,v4] tree_5lrrlrl tree_5lrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by
  change (_ && everyKey _ tree_5lrrlrl && everyKey _ tree_5lrrlrr) = true
  rw [ok_tree_5lrrlrl, ok_tree_5lrrlrr]
  decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v608,v0,v1,v2,v3,v4] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrll : BinaryTree (List W) := (.node [v90,v63,v0,v2,v3,v4] (.node [v282,v119,v283,v2,v3,v4] (.node [v327,v0,v609,v2,v3,v4] (.node [v610,v0,v609,v2,v3,v4] (.node [v61,v0,v2,v3,v4,v12] .nil .nil) (.node [v327,v101,v0,v2,v3,v4] .nil .nil)) (.node [v327,v0,v404,v2,v3,v4] (.node [v327,v0,v611,v2,v3,v4] .nil .nil) (.node [v282,v63,v283,v2,v3,v4] .nil .nil))) (.node [v282,v283,v2,v3,v4,v218] (.node [v282,v283,v66,v2,v3,v4] (.node [v282,v126,v1,v2,v3,v4] .nil .nil) (.node [v282,v283,v2,v3,v4,v5] .nil .nil)) (.node [v282,v612,v2,v3,v4,v5] (.node [v282,v283,v2,v3,v4,v12] .nil .nil) (.node [v282,v2,v32,v3,v4,v5] .nil .nil)))) (.node [v90,v0,v2,v3,v4,v12] (.node [v90,v0,v66,v2,v3,v4] (.node [v90,v0,v136,v2,v4,v5] (.node [v90,v89,v2,v3,v4,v5] .nil .nil) (.node [v90,v0,v132,v4,v5,v184] .nil .nil)) (.node [v90,v0,v2,v3,v4,v94] (.node [v90,v0,v2,v3,v88,v5] .nil .nil) (.node [v90,v0,v2,v3,v4,v5] .nil .nil))) (.node [v613,v0,v2,v3,v4,v12] (.node [v90,v97,v2,v3,v4,v5] (.node [v90,v0,v2,v140,v4,v5] .nil .nil) (.node [v613,v0,v2,v3,v4,v5] .nil .nil)) (.node [v614,v0,v2,v3,v4,v5] (.node [v615,v0,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrll : everyKey (rowOK 4 tree_4) tree_5lrrrll = true := by decide +kernel
def tree_5lrrrlr : BinaryTree (List W) := (.node [v108,v147,v2,v3,v194,v5] (.node [v616,v0,v10,v2,v3,v4] (.node [v101,v0,v1,v2,v3,v4] (.node [v617,v63,v1,v2,v3,v4] (.node [v618,v0,v2,v3,v4,v5] .nil .nil) (.node [v101,v0,v619,v2,v3,v4] .nil .nil)) (.node [v101,v0,v2,v3,v4,v5] (.node [v101,v0,v2,v3,v4] .nil .nil) (.node [v101,v0,v2,v3,v4,v620] .nil .nil))) (.node [v621,v0,v1,v2,v3,v4] (.node [v622,v108,v1,v2,v3,v4] (.node [v616,v0,v1,v2,v3,v4] .nil .nil) (.node [v622,v0,v1,v2,v3,v4] .nil .nil)) (.node [v108,v63,v1,v2,v3,v4] (.node [v108,v107,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v31,v0,v2,v3,v4,v5] (.node [v108,v1,v2,v3,v4,v12] (.node [v108,v1,v2,v3,v4,v5] (.node [v108,v1,v66,v2,v3,v4] .nil .nil) (.node [v108,v1,v2,v3,v4,v110] .nil .nil)) (.node [v31,v0,v147,v2,v3,v5] (.node [v623,v1,v2,v3,v4,v5] .nil .nil) (.node [v31,v0,v1,v2,v3,v5] .nil .nil))) (.node [v624,v0,v1,v2,v3,v4] (.node [v31,v0,v2,v3,v5] (.node [v31,v0,v2,v3,v194,v5] .nil .nil) (.node [v625,v0,v1,v2,v3,v4] .nil .nil)) (.node [v107,v0,v1,v2,v3,v4] (.node [v107,v0,v147,v2,v3,v194] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrlr : everyKey (rowOK 4 tree_4) tree_5lrrrlr = true := by decide +kernel
def tree_5lrrrl : BinaryTree (List W) := .node [v626,v0,v2,v3,v4,v5] tree_5lrrrll tree_5lrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by
  change (_ && everyKey _ tree_5lrrrll && everyKey _ tree_5lrrrlr) = true
  rw [ok_tree_5lrrrll, ok_tree_5lrrrlr]
  decide +kernel
def tree_5lrrrrl : BinaryTree (List W) := (.node [v627,v0,v1,v2,v3,v4] (.node [v628,v1,v2,v3,v4,v5] (.node [v629,v0,v1,v2,v3,v4] (.node [v630,v0,v1,v2,v3,v4] (.node [v631,v0,v1,v2,v3,v4] .nil .nil) (.node [v632,v0,v1,v2,v3,v4] .nil .nil)) (.node [v633,v0,v1,v2,v3,v4] (.node [v633,v0,v209,v2,v3,v4] .nil .nil) (.node [v634,v283,v2,v3,v4,v5] .nil .nil))) (.node [v25,v0,v2,v3,v4,v5] (.node [v25,v0,v136,v2,v4,v5] (.node [v635,v1,v2,v3,v4,v5] .nil .nil) (.node [v25,v0,v1,v2,v4,v5] .nil .nil)) (.node [v25,v0,v2,v4,v5] (.node [v25,v0,v2,v294,v4,v5] .nil .nil) (.node [v636,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v284,v63,v1,v2,v285,v4] (.node [v637,v0,v1,v2,v3,v4] (.node [v99,v0,v1,v2,v3,v4] (.node [v99,v0,v136,v2,v294,v4] .nil .nil) (.node [v638,v0,v1,v2,v3,v4] .nil .nil)) (.node [v639,v0,v1,v2,v3,v4] (.node [v640,v0,v1,v2,v3,v4] .nil .nil) (.node [v641,v0,v1,v2,v642,v4] .nil .nil))) (.node [v284,v1,v2,v208,v285,v4] (.node [v284,v33,v1,v2,v4,v5] (.node [v284,v124,v1,v2,v3,v4] .nil .nil) (.node [v284,v1,v66,v2,v285,v4] .nil .nil)) (.node [v284,v1,v2,v643,v4,v5] (.node [v284,v1,v2,v644,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrrl = true := by decide +kernel
def tree_5lrrrrr : BinaryTree (List W) := (.node [v114,v200,v2,v3,v118,v5] (.node [v645,v1,v2,v3,v4,v5] (.node [v646,v0,v1,v2,v3,v4] (.node [v647,v63,v1,v2,v3,v4] (.node [v284,v1,v2,v285,v4,v12] .nil .nil) (.node [v648,v0,v1,v2,v3,v4] .nil .nil)) (.node [v649,v63,v1,v2,v3,v4] (.node [v650,v63,v1,v2,v3,v4] .nil .nil) (.node [v651,v1,v2,v3,v4,v5] .nil .nil))) (.node [v114,v0,v1,v2,v3,v125] (.node [v114,v63,v1,v2,v3,v118] (.node [v652,v0,v1,v2,v3,v112] .nil .nil) (.node [v114,v126,v1,v2,v3,v4] .nil .nil)) (.node [v114,v15,v1,v2,v3,v5] (.node [v114,v0,v1,v2,v3,v112] .nil .nil) .nil))) (.node [v114,v2,v3,v118,v21,v5] (.node [v114,v1,v2,v3,v18,v5] (.node [v114,v1,v66,v2,v3,v118] (.node [v114,v202,v1,v2,v3,v118] .nil .nil) (.node [v114,v1,v2,v3,v204,v118] .nil .nil)) (.node [v114,v1,v2,v3,v118,v205] (.node [v114,v1,v2,v3,v118,v5] .nil .nil) (.node [v114,v1,v2,v3,v118,v12] .nil .nil))) (.node [v116,v304,v1,v2,v3,v4] (.node [v116,v63,v1,v2,v3,v4] (.node [v653,v0,v1,v2,v3,v4] .nil .nil) (.node [v116,v0,v1,v2,v3,v4] .nil .nil)) (.node [v654,v0,v1,v2,v3,v4] (.node [v116,v1,v2,v3,v4,v118] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrrr = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := .node [v284,v1,v2,v285,v4,v5] tree_5lrrrrl tree_5lrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by
  change (_ && everyKey _ tree_5lrrrrl && everyKey _ tree_5lrrrrr) = true
  rw [ok_tree_5lrrrrl, ok_tree_5lrrrrr]
  decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v107,v1,v2,v3,v4,v18] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v61,v0,v2,v3,v4,v5] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v70,v0,v1,v3,v77,v5] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v47,v0,v1,v3,v4,v11] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rlllll : BinaryTree (List W) := (.node [v63,v0,v655,v2,v3,v4] (.node [v656,v89,v1,v2,v3,v4] (.node [v657,v283,v2,v3,v4,v5] (.node [v111,v63,v1,v2,v3,v4] (.node [v658,v0,v1,v2,v3,v4] .nil .nil) (.node [v111,v2,v3,v4,v5,v219] .nil .nil)) (.node [v117,v0,v1,v2,v3,v4] (.node [v659,v0,v1,v2,v3,v4] .nil .nil) (.node [v660,v63,v1,v2,v3,v4] .nil .nil))) (.node [v63,v0,v200,v2,v3,v4] (.node [v63,v89,v1,v2,v3,v4] (.node [v656,v0,v1,v2,v3,v4] .nil .nil) (.node [v63,v0,v292,v293,v3,v4] .nil .nil)) (.node [v63,v0,v136,v2,v294,v4] (.node [v63,v0,v661,v2,v3,v4] .nil .nil) (.node [v63,v0,v209,v2,v3,v4] .nil .nil)))) (.node [v63,v0,v1,v132,v4,v184] (.node [v63,v0,v92,v2,v3,v4] (.node [v63,v0,v147,v2,v3,v194] (.node [v63,v0,v145,v2,v3,v4] .nil .nil) (.node [v63,v0,v10,v2,v3,v4] .nil .nil)) (.node [v63,v0,v1,v153,v2,v4] (.node [v63,v0,v1,v134,v2,v4] .nil .nil) (.node [v63,v0,v1,v581,v2,v3] .nil .nil))) (.node [v63,v0,v1,v2,v148,v181] (.node [v63,v0,v1,v76,v3,v4] (.node [v63,v0,v1,v155,v3,v157] .nil .nil) (.node [v63,v0,v1,v2,v662,v3] .nil .nil)) (.node [v63,v0,v1,v2,v121,v4] (.node [v63,v0,v1,v2,v17,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllll : everyKey (rowOK 4 tree_4) tree_5rlllll = true := by decide +kernel
def tree_5rllllr : BinaryTree (List W) := (.node [v63,v663,v1,v2,v3,v4] (.node [v63,v0,v1,v2,v178,v4] (.node [v63,v0,v1,v2,v3,v664] (.node [v63,v0,v1,v2,v3,v88] (.node [v63,v0,v1,v2,v3,v77] .nil .nil) (.node [v63,v0,v1,v2,v3,v4] .nil .nil)) (.node [v63,v0,v1,v2,v3,v7] (.node [v63,v0,v1,v2,v3,v188] .nil .nil) (.node [v63,v0,v1,v2,v140,v4] .nil .nil))) (.node [v63,v0,v210,v2,v3,v4] (.node [v63,v0,v1,v3,v4,v11] (.node [v63,v0,v1,v2,v4,v9] .nil .nil) (.node [v63,v0,v665,v2,v3,v4] .nil .nil)) (.node [v63,v0,v2,v3,v4,v192] (.node [v63,v0,v2,v191,v3,v4] .nil .nil) (.node [v63,v0,v2,v3,v4,v21] .nil .nil)))) (.node [v63,v666,v1,v2,v3,v4] (.node [v63,v484,v1,v2,v3,v4] (.node [v63,v667,v1,v2,v3,v4] (.node [v63,v409,v1,v2,v3,v4] .nil .nil) (.node [v63,v668,v1,v2,v3,v4] .nil .nil)) (.node [v63,v206,v1,v2,v3,v4] (.node [v63,v669,v1,v2,v3,v4] .nil .nil) (.node [v63,v97,v1,v2,v3,v4] .nil .nil))) (.node [v63,v1,v2,v3,v670,v4] (.node [v63,v1,v2,v582,v3,v4] (.node [v63,v671,v1,v2,v3,v4] .nil .nil) (.node [v63,v1,v2,v586,v3,v4] .nil .nil)) (.node [v63,v1,v2,v3,v4,v18] (.node [v63,v1,v2,v3,v4,v672] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllllr : everyKey (rowOK 4 tree_4) tree_5rllllr = true := by decide +kernel
def tree_5rllll : BinaryTree (List W) := .node [v63,v0,v1,v2,v3,v673] tree_5rlllll tree_5rllllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by
  change (_ && everyKey _ tree_5rlllll && everyKey _ tree_5rllllr) = true
  rw [ok_tree_5rlllll, ok_tree_5rllllr]
  decide +kernel
def tree_5rlllrl : BinaryTree (List W) := (.node [v674,v0,v1,v2,v3,v4] (.node [v675,v97,v1,v2,v3,v4] (.node [v676,v0,v1,v2,v3,v4] (.node [v677,v0,v1,v2,v3,v4] (.node [v63,v1,v2,v3,v4,v678] .nil .nil) (.node [v679,v0,v1,v2,v3,v4] .nil .nil)) (.node [v680,v0,v1,v2,v3,v4] (.node [v681,v0,v1,v2,v3,v4] .nil .nil) (.node [v675,v0,v1,v2,v3,v4] .nil .nil))) (.node [v682,v0,v1,v2,v3,v4] (.node [v683,v0,v1,v2,v3,v4] (.node [v684,v0,v1,v2,v3,v4] .nil .nil) (.node [v685,v0,v1,v2,v3,v4] .nil .nil)) (.node [v686,v0,v1,v2,v3,v4] (.node [v119,v0,v1,v2,v3,v4] .nil .nil) (.node [v687,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v126,v45,v1,v2,v3,v4] (.node [v688,v0,v1,v2,v3,v4] (.node [v689,v0,v1,v2,v3,v4] (.node [v690,v0,v1,v2,v3,v4] .nil .nil) (.node [v691,v0,v1,v2,v3,v4] .nil .nil)) (.node [v126,v0,v1,v2,v3,v4] (.node [v692,v0,v1,v2,v3,v4] .nil .nil) (.node [v126,v72,v1,v2,v3,v4] .nil .nil))) (.node [v693,v0,v1,v2,v3,v4] (.node [v126,v1,v2,v3,v4,v219] (.node [v126,v1,v2,v3,v4,v678] .nil .nil) (.node [v694,v0,v1,v2,v3,v4] .nil .nil)) (.node [v695,v1,v2,v3,v4,v5] (.node [v696,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrl : everyKey (rowOK 4 tree_4) tree_5rlllrl = true := by decide +kernel
def tree_5rlllrr : BinaryTree (List W) := (.node [v697,v1,v2,v3,v4,v5] (.node [v124,v1,v2,v3,v4,v678] (.node [v124,v275,v1,v2,v3,v4] (.node [v698,v1,v2,v3,v4,v5] (.node [v339,v1,v2,v3,v4,v5] .nil .nil) (.node [v124,v0,v1,v2,v3,v4] .nil .nil)) (.node [v124,v1,v2,v103,v3,v4] (.node [v124,v283,v1,v2,v3,v4] .nil .nil) (.node [v124,v1,v2,v3,v4,v118] .nil .nil))) (.node [v14,v1,v2,v3,v4] (.node [v699,v0,v1,v2,v3,v4] (.node [v124,v1,v2,v3,v4,v700] .nil .nil) (.node [v14,v0,v1,v2,v3,v4] .nil .nil)) (.node [v14,v1,v2,v3,v4,v12] (.node [v14,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v89,v1,v2,v3,v4,v12] (.node [v89,v1,v66,v2,v3,v4] (.node [v89,v92,v2,v3,v4,v5] (.node [v89,v136,v1,v2,v4,v5] .nil .nil) (.node [v89,v1,v132,v4,v5,v184] .nil .nil)) (.node [v89,v1,v2,v3,v4,v94] (.node [v89,v1,v2,v3,v88,v5] .nil .nil) (.node [v89,v1,v2,v3,v4,v5] .nil .nil))) (.node [v701,v1,v2,v3,v4,v5] (.node [v702,v1,v2,v3,v4,v5] (.node [v703,v1,v2,v3,v4,v5] .nil .nil) (.node [v704,v1,v2,v3,v4,v5] .nil .nil)) (.node [v705,v1,v2,v3,v4,v5] (.node [v706,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllrr : everyKey (rowOK 4 tree_4) tree_5rlllrr = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := .node [v707,v0,v1,v2,v3,v4] tree_5rlllrl tree_5rlllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by
  change (_ && everyKey _ tree_5rlllrl && everyKey _ tree_5rlllrr) = true
  rw [ok_tree_5rlllrl, ok_tree_5rlllrr]
  decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v63,v1,v2,v3,v4,v708] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrll : BinaryTree (List W) := (.node [v0,v709,v1,v2,v3,v4] (.node [v0,v710,v1,v2,v3,v4] (.node [v711,v1,v2,v3,v4,v5] (.node [v712,v1,v2,v3,v4,v5] (.node [v713,v1,v2,v3,v4,v5] .nil .nil) (.node [v712,v1,v2,v3,v4,v12] .nil .nil)) (.node [v0,v714,v1,v2,v3,v4] (.node [v0,v715,v1,v2,v3,v4] .nil .nil) (.node [v0,v716,v1,v2,v3,v4] .nil .nil))) (.node [v0,v717,v1,v2,v3,v4] (.node [v0,v718,v1,v2,v3,v4] (.node [v0,v196,v1,v2,v3,v4] .nil .nil) (.node [v0,v719,v1,v2,v3,v4] .nil .nil)) (.node [v0,v720,v1,v2,v3,v4] (.node [v0,v721,v1,v2,v3,v4] .nil .nil) (.node [v0,v199,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v34,v3,v4,v5] (.node [v0,v34,v292,v3,v4,v5] (.node [v0,v722,v1,v2,v3,v4] (.node [v0,v723,v1,v2,v3,v4] .nil .nil) (.node [v0,v724,v1,v2,v3,v4] .nil .nil)) (.node [v0,v34,v2,v3,v4,v5] (.node [v0,v34,v1,v3,v4,v5] .nil .nil) (.node [v0,v34,v293,v3,v4,v5] .nil .nil))) (.node [v0,v725,v1,v2,v3,v4] (.node [v0,v726,v1,v2,v4,v5] (.node [v0,v727,v1,v2,v4,v5] .nil .nil) (.node [v0,v728,v1,v2,v3,v4] .nil .nil)) (.node [v0,v729,v1,v2,v3,v4] (.node [v0,v730,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrll : everyKey (rowOK 4 tree_4) tree_5rllrll = true := by decide +kernel
def tree_5rllrlr : BinaryTree (List W) := (.node [v0,v731,v1,v2,v3,v4] (.node [v0,v732,v1,v2,v3,v5] (.node [v0,v733,v1,v2,v3,v4] (.node [v0,v734,v1,v2,v3,v4] (.node [v0,v735,v1,v2,v3,v4] .nil .nil) (.node [v0,v736,v1,v2,v3,v4] .nil .nil)) (.node [v0,v737,v1,v2,v3,v4] (.node [v0,v738,v1,v2,v3,v4] .nil .nil) (.node [v0,v739,v1,v2,v3,v5] .nil .nil))) (.node [v0,v740,v1,v2,v3,v4] (.node [v0,v741,v1,v2,v3,v4] (.node [v0,v742,v1,v2,v3,v4] .nil .nil) (.node [v0,v743,v1,v2,v3,v4] .nil .nil)) (.node [v0,v72,v1,v160,v3,v4] (.node [v0,v744,v1,v2,v3,v4] .nil .nil) (.node [v0,v74,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v745,v1,v2,v3,v4] (.node [v0,v746,v1,v2,v3,v4] (.node [v0,v79,v1,v2,v3,v4] (.node [v0,v79,v1,v66,v3,v4] .nil .nil) (.node [v0,v747,v1,v2,v3,v4] .nil .nil)) (.node [v0,v748,v1,v2,v3,v4] (.node [v0,v749,v1,v2,v3,v4] .nil .nil) (.node [v0,v750,v1,v2,v3,v4] .nil .nil))) (.node [v0,v292,v122,v293,v3,v4] (.node [v0,v292,v1,v160,v3,v4] (.node [v0,v751,v2,v752,v3,v4] .nil .nil) (.node [v0,v292,v66,v293,v3,v4] .nil .nil)) (.node [v0,v292,v753,v3,v4,v5] (.node [v0,v292,v754,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrlr : everyKey (rowOK 4 tree_4) tree_5rllrlr = true := by decide +kernel
def tree_5rllrl : BinaryTree (List W) := .node [v0,v195,v1,v2,v3,v4] tree_5rllrll tree_5rllrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by
  change (_ && everyKey _ tree_5rllrll && everyKey _ tree_5rllrlr) = true
  rw [ok_tree_5rllrll, ok_tree_5rllrlr]
  decide +kernel
def tree_5rllrrl : BinaryTree (List W) := (.node [v0,v15,v1,v2,v3,v5] (.node [v0,v755,v1,v3,v4,v5] (.node [v0,v756,v1,v2,v3,v4] (.node [v0,v757,v1,v66,v3,v4] (.node [v0,v292,v293,v3,v4,v12] .nil .nil) (.node [v0,v758,v1,v2,v3,v4] .nil .nil)) (.node [v0,v759,v1,v66,v3,v4] (.node [v0,v760,v1,v66,v3,v4] .nil .nil) (.node [v0,v761,v1,v3,v4,v5] .nil .nil))) (.node [v0,v762,v1,v2,v3,v4] (.node [v0,v763,v1,v2,v3,v4] (.node [v0,v764,v1,v2,v3,v4] .nil .nil) (.node [v0,v765,v1,v2,v3,v4] .nil .nil)) (.node [v0,v766,v1,v2,v3,v4] (.node [v0,v45,v1,v2,v3,v150] .nil .nil) (.node [v0,v767,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v768,v1,v2,v3,v4] (.node [v0,v769,v1,v2,v3,v4] (.node [v0,v283,v2,v17,v4,v5] (.node [v0,v206,v1,v2,v3,v4] .nil .nil) (.node [v0,v770,v1,v2,v3,v4] .nil .nil)) (.node [v0,v771,v1,v2,v3,v4] (.node [v0,v772,v1,v2,v3,v4] .nil .nil) (.node [v0,v773,v1,v2,v3,v4] .nil .nil))) (.node [v0,v200,v2,v3,v4,v5] (.node [v0,v200,v202,v2,v3,v4] (.node [v0,v774,v2,v3,v4,v5] .nil .nil) (.node [v0,v200,v66,v2,v3,v4] .nil .nil)) (.node [v0,v200,v2,v3,v4,v12] (.node [v0,v200,v2,v3,v4,v205] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrl : everyKey (rowOK 4 tree_4) tree_5rllrrl = true := by decide +kernel
def tree_5rllrrr : BinaryTree (List W) := (.node [v0,v136,v775,v2,v4,v5] (.node [v0,v776,v2,v3,v4,v5] (.node [v0,v202,v2,v3,v4,v21] (.node [v0,v777,v1,v2,v3,v4] (.node [v0,v778,v1,v2,v3,v4] .nil .nil) (.node [v0,v202,v1,v2,v3,v4] .nil .nil)) (.node [v0,v779,v1,v2,v3,v4] (.node [v0,v780,v1,v2,v3,v4] .nil .nil) (.node [v0,v33,v1,v2,v4,v5] .nil .nil))) (.node [v0,v136,v1,v2,v88,v5] (.node [v0,v781,v1,v2,v3,v4] (.node [v0,v782,v2,v3,v4,v5] .nil .nil) (.node [v0,v6,v1,v3,v4,v5] .nil .nil)) (.node [v0,v136,v210,v2,v4,v5] (.node [v0,v136,v1,v4,v11,v5] .nil .nil) .nil))) (.node [v0,v136,v2,v783,v4,v5] (.node [v0,v136,v2,v140,v4,v5] (.node [v0,v136,v76,v3,v4,v5] (.node [v0,v136,v66,v2,v294,v4] .nil .nil) (.node [v0,v136,v2,v3,v77,v5] .nil .nil)) (.node [v0,v136,v2,v137,v4,v5] (.node [v0,v136,v2,v784,v4,v5] .nil .nil) (.node [v0,v136,v2,v785,v4,v5] .nil .nil))) (.node [v0,v136,v2,v294,v4,v113] (.node [v0,v136,v2,v786,v4,v5] (.node [v0,v136,v2,v787,v4,v5] .nil .nil) (.node [v0,v136,v2,v294,v4,v5] .nil .nil)) (.node [v0,v788,v1,v2,v3,v4] (.node [v0,v136,v2,v294,v4,v12] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrrr : everyKey (rowOK 4 tree_4) tree_5rllrrr = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := .node [v0,v661,v2,v3,v4,v5] tree_5rllrrl tree_5rllrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by
  change (_ && everyKey _ tree_5rllrrl && everyKey _ tree_5rllrrr) = true
  rw [ok_tree_5rllrrl, ok_tree_5rllrrr]
  decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v292,v293,v3,v4,v5] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v705,v1,v2,v3,v4,v12] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrlll : BinaryTree (List W) := (.node [v0,v147,v66,v2,v3,v194] (.node [v0,v209,v2,v3,v4,v12] (.node [v0,v789,v2,v3,v4,v5] (.node [v0,v790,v1,v2,v3,v4] (.node [v0,v791,v1,v2,v3,v4] .nil .nil) (.node [v0,v792,v2,v3,v4,v5] .nil .nil)) (.node [v0,v209,v2,v3,v4,v5] (.node [v0,v209,v66,v2,v3,v4] .nil .nil) (.node [v0,v209,v2,v3,v4,v793] .nil .nil))) (.node [v0,v145,v2,v3,v4,v5] (.node [v0,v655,v2,v3,v4,v5] (.node [v0,v794,v2,v3,v4,v5] .nil .nil) (.node [v0,v145,v66,v2,v3,v4] .nil .nil)) (.node [v0,v795,v2,v3,v4,v5] (.node [v0,v796,v2,v3,v4,v5] .nil .nil) (.node [v0,v147,v1,v2,v3,v150] .nil .nil)))) (.node [v0,v797,v1,v2,v3,v4] (.node [v0,v147,v2,v3,v21,v5] (.node [v0,v147,v2,v17,v194,v5] (.node [v0,v147,v2,v17,v4,v5] .nil .nil) (.node [v0,v147,v2,v3,v185,v5] .nil .nil)) (.node [v0,v147,v2,v3,v194,v110] (.node [v0,v147,v2,v3,v194,v5] .nil .nil) (.node [v0,v147,v2,v3,v194,v12] .nil .nil))) (.node [v0,v10,v66,v2,v3,v4] (.node [v0,v149,v2,v3,v4,v5] (.node [v0,v798,v1,v2,v3,v4] .nil .nil) (.node [v0,v149,v2,v4,v9,v5] .nil .nil)) (.node [v0,v10,v2,v148,v181,v5] (.node [v0,v10,v2,v148,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlll : everyKey (rowOK 4 tree_4) tree_5rlrlll = true := by decide +kernel
def tree_5rlrllr : BinaryTree (List W) := (.node [v0,v799,v2,v3,v4,v620] (.node [v0,v619,v2,v752,v3,v4] (.node [v0,v448,v2,v3,v4,v5] (.node [v0,v10,v2,v3,v4,v12] (.node [v0,v10,v2,v3,v4,v800] .nil .nil) (.node [v0,v10,v2,v4,v5,v184] .nil .nil)) (.node [v0,v801,v2,v3,v4,v5] (.node [v0,v802,v2,v3,v4,v5] .nil .nil) (.node [v0,v619,v416,v2,v3,v4] .nil .nil))) (.node [v0,v261,v2,v3,v4,v620] (.node [v0,v619,v2,v3,v4,v620] (.node [v0,v619,v2,v3,v4,v189] .nil .nil) (.node [v0,v250,v2,v3,v4,v620] .nil .nil)) (.node [v0,v803,v2,v3,v4,v620] (.node [v0,v296,v2,v3,v4,v5] .nil .nil) (.node [v0,v295,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v804,v2,v3,v4,v5] (.node [v0,v92,v2,v3,v88,v5] (.node [v0,v92,v132,v4,v5,v184] (.node [v0,v799,v2,v3,v4,v805] .nil .nil) (.node [v0,v92,v66,v2,v3,v4] .nil .nil)) (.node [v0,v92,v2,v3,v4,v5] (.node [v0,v92,v2,v3,v4,v94] .nil .nil) (.node [v0,v92,v2,v3,v4,v12] .nil .nil))) (.node [v0,v806,v2,v3,v4,v5] (.node [v0,v807,v2,v3,v4,v5] (.node [v0,v808,v2,v3,v4,v5] .nil .nil) (.node [v0,v809,v2,v3,v4,v5] .nil .nil)) (.node [v0,v810,v2,v3,v4,v5] (.node [v0,v811,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrllr : everyKey (rowOK 4 tree_4) tree_5rlrllr = true := by decide +kernel
def tree_5rlrll : BinaryTree (List W) := .node [v0,v10,v2,v3,v4,v5] tree_5rlrlll tree_5rlrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by
  change (_ && everyKey _ tree_5rlrlll && everyKey _ tree_5rlrllr) = true
  rw [ok_tree_5rlrlll, ok_tree_5rlrllr]
  decide +kernel
def tree_5rlrlrl : BinaryTree (List W) := (.node [v0,v1,v812,v66,v2,v4] (.node [v0,v1,v813,v2,v3,v4] (.node [v0,v1,v814,v2,v3,v4] (.node [v0,v815,v2,v3,v4,v5] (.node [v0,v816,v2,v3,v4,v12] .nil .nil) (.node [v0,v1,v817,v2,v3,v4] .nil .nil)) (.node [v0,v1,v818,v2,v3,v4] (.node [v0,v1,v100,v2,v3,v4] .nil .nil) (.node [v0,v1,v819,v2,v3,v4] .nil .nil))) (.node [v0,v1,v134,v2,v4,v5] (.node [v0,v1,v820,v2,v4,v5] (.node [v0,v1,v821,v2,v4,v5] .nil .nil) (.node [v0,v1,v134,v66,v2,v4] .nil .nil)) (.node [v0,v1,v134,v2,v4,v12] (.node [v0,v1,v134,v2,v4,v822] .nil .nil) (.node [v0,v1,v823,v2,v4,v5] .nil .nil)))) (.node [v0,v1,v581,v2,v3,v5] (.node [v0,v1,v824,v2,v4,v5] (.node [v0,v1,v153,v66,v2,v4] (.node [v0,v1,v812,v2,v4,v5] .nil .nil) (.node [v0,v1,v153,v2,v4,v5] .nil .nil)) (.node [v0,v1,v825,v2,v3,v12] (.node [v0,v1,v826,v2,v4,v5] .nil .nil) (.node [v0,v1,v581,v66,v2,v3] .nil .nil))) (.node [v0,v1,v827,v2,v3,v5] (.node [v0,v1,v828,v2,v3,v12] (.node [v0,v1,v829,v2,v3,v4] .nil .nil) (.node [v0,v1,v827,v66,v2,v3] .nil .nil)) (.node [v0,v1,v830,v2,v3,v4] (.node [v0,v1,v831,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrl : everyKey (rowOK 4 tree_4) tree_5rlrlrl = true := by decide +kernel
def tree_5rlrlrr : BinaryTree (List W) := (.node [v0,v1,v155,v2,v3,v164] (.node [v0,v1,v832,v2,v3,v4] (.node [v0,v1,v132,v4,v94,v184] (.node [v0,v1,v132,v160,v3,v4] (.node [v0,v1,v132,v66,v4,v184] .nil .nil) (.node [v0,v1,v132,v88,v5,v184] .nil .nil)) (.node [v0,v1,v132,v4,v12,v184] (.node [v0,v1,v132,v4,v5,v184] .nil .nil) (.node [v0,v1,v833,v66,v3,v4] .nil .nil))) (.node [v0,v1,v834,v2,v3,v150] (.node [v0,v1,v835,v4,v5,v184] (.node [v0,v1,v836,v2,v3,v4] .nil .nil) (.node [v0,v1,v837,v2,v3,v4] .nil .nil)) (.node [v0,v1,v155,v133,v3,v4] (.node [v0,v1,v155,v66,v3,v157] .nil .nil) .nil))) (.node [v0,v1,v838,v2,v3,v4] (.node [v0,v1,v155,v3,v157,v5] (.node [v0,v1,v155,v3,v83,v157] (.node [v0,v1,v155,v2,v3,v150] .nil .nil) (.node [v0,v1,v155,v3,v11,v5] .nil .nil)) (.node [v0,v1,v155,v3,v157,v12] (.node [v0,v1,v155,v3,v157,v87] .nil .nil) (.node [v0,v1,v155,v157,v9,v5] .nil .nil))) (.node [v0,v1,v839,v2,v3,v4] (.node [v0,v1,v152,v2,v3,v4] (.node [v0,v1,v152,v66,v3,v4] .nil .nil) (.node [v0,v1,v152,v3,v4,v157] .nil .nil)) (.node [v0,v1,v156,v2,v3,v4] (.node [v0,v1,v840,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlrr : everyKey (rowOK 4 tree_4) tree_5rlrlrr = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := .node [v0,v1,v841,v2,v4,v175] tree_5rlrlrl tree_5rlrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by
  change (_ && everyKey _ tree_5rlrlrl && everyKey _ tree_5rlrlrr) = true
  rw [ok_tree_5rlrlrl, ok_tree_5rlrlrr]
  decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v816,v2,v3,v4,v5] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrll : BinaryTree (List W) := (.node [v0,v1,v66,v2,v3,v174] (.node [v0,v1,v66,v2,v148,v181] (.node [v0,v1,v159,v4,v5,v184] (.node [v0,v1,v842,v66,v3,v4] (.node [v0,v1,v843,v2,v3,v4] .nil .nil) (.node [v0,v1,v159,v66,v3,v4] .nil .nil)) (.node [v0,v1,v844,v2,v3,v4] (.node [v0,v1,v844,v76,v3,v4] .nil .nil) (.node [v0,v1,v66,v76,v3,v4] .nil .nil))) (.node [v0,v1,v66,v2,v3,v88] (.node [v0,v1,v66,v2,v121,v4] (.node [v0,v1,v66,v2,v17,v4] .nil .nil) (.node [v0,v1,v66,v2,v3,v77] .nil .nil)) (.node [v0,v1,v66,v2,v3,v845] (.node [v0,v1,v66,v2,v3,v4] .nil .nil) (.node [v0,v1,v66,v2,v3,v7] .nil .nil)))) (.node [v0,v1,v66,v846,v3,v4] (.node [v0,v1,v66,v2,v4,v179] (.node [v0,v1,v66,v2,v140,v4] (.node [v0,v1,v66,v2,v847,v4] .nil .nil) (.node [v0,v1,v66,v2,v178,v4] .nil .nil)) (.node [v0,v1,v66,v848,v3,v4] (.node [v0,v1,v66,v2,v4,v9] .nil .nil) (.node [v0,v1,v66,v426,v3,v4] .nil .nil))) (.node [v0,v1,v66,v583,v3,v4] (.node [v0,v1,v66,v576,v3,v4] (.node [v0,v1,v66,v849,v3,v4] .nil .nil) (.node [v0,v1,v66,v850,v3,v4] .nil .nil)) (.node [v0,v1,v66,v851,v3,v4] (.node [v0,v1,v66,v588,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrll : everyKey (rowOK 4 tree_4) tree_5rlrrll = true := by decide +kernel
def tree_5rlrrlr : BinaryTree (List W) := (.node [v0,v1,v852,v2,v3,v4] (.node [v0,v1,v550,v2,v3,v4] (.node [v0,v1,v853,v2,v3,v4] (.node [v0,v1,v66,v3,v4,v854] (.node [v0,v1,v66,v3,v4,v11] .nil .nil) (.node [v0,v1,v66,v3,v4,v562] .nil .nil)) (.node [v0,v1,v855,v2,v3,v4] (.node [v0,v1,v856,v2,v3,v4] .nil .nil) (.node [v0,v1,v857,v2,v3,v4] .nil .nil))) (.node [v0,v1,v858,v2,v3,v4] (.node [v0,v1,v859,v2,v3,v4] (.node [v0,v1,v860,v2,v3,v4] .nil .nil) (.node [v0,v1,v861,v2,v3,v4] .nil .nil)) (.node [v0,v1,v93,v2,v3,v4] (.node [v0,v1,v862,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v863,v2,v3,v4] (.node [v0,v1,v864,v3,v4,v5] (.node [v0,v1,v865,v2,v3,v4] (.node [v0,v1,v866,v2,v3,v4] .nil .nil) (.node [v0,v1,v867,v2,v3,v4] .nil .nil)) (.node [v0,v1,v868,v2,v3,v4] (.node [v0,v1,v869,v2,v3,v4] .nil .nil) (.node [v0,v1,v870,v2,v3,v4] .nil .nil))) (.node [v0,v1,v133,v3,v4,v562] (.node [v0,v1,v871,v2,v3,v4] (.node [v0,v1,v872,v2,v3,v4] .nil .nil) (.node [v0,v1,v133,v2,v3,v4] .nil .nil)) (.node [v0,v1,v873,v2,v3,v4] (.node [v0,v1,v133,v3,v4,v184] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrlr : everyKey (rowOK 4 tree_4) tree_5rlrrlr = true := by decide +kernel
def tree_5rlrrl : BinaryTree (List W) := .node [v0,v1,v66,v3,v4,v874] tree_5rlrrll tree_5rlrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by
  change (_ && everyKey _ tree_5rlrrll && everyKey _ tree_5rlrrlr) = true
  rw [ok_tree_5rlrrll, ok_tree_5rlrrlr]
  decide +kernel
def tree_5rlrrrl : BinaryTree (List W) := (.node [v0,v1,v76,v3,v4,v217] (.node [v0,v1,v875,v2,v3,v4] (.node [v0,v1,v160,v103,v3,v4] (.node [v0,v1,v876,v2,v3,v4] (.node [v0,v1,v877,v3,v4,v5] .nil .nil) (.node [v0,v1,v160,v2,v3,v4] .nil .nil)) (.node [v0,v1,v160,v3,v4,v562] (.node [v0,v1,v160,v3,v4,v157] .nil .nil) (.node [v0,v1,v160,v3,v4,v878] .nil .nil))) (.node [v0,v1,v16,v3,v4,v12] (.node [v0,v1,v16,v3,v4] (.node [v0,v1,v16,v2,v3,v4] .nil .nil) (.node [v0,v1,v16,v3,v4,v5] .nil .nil)) (.node [v0,v1,v76,v121,v4,v5] (.node [v0,v1,v879,v3,v4,v5] .nil .nil) (.node [v0,v1,v76,v3,v77,v5] .nil .nil)))) (.node [v0,v1,v880,v3,v4,v5] (.node [v0,v1,v881,v3,v4,v5] (.node [v0,v1,v76,v3,v4,v12] (.node [v0,v1,v76,v3,v4,v5] .nil .nil) (.node [v0,v1,v882,v3,v4,v5] .nil .nil)) (.node [v0,v1,v883,v3,v4,v5] (.node [v0,v1,v884,v3,v4,v5] .nil .nil) (.node [v0,v1,v885,v3,v4,v5] .nil .nil))) (.node [v0,v1,v886,v3,v4,v12] (.node [v0,v1,v887,v3,v4,v12] (.node [v0,v1,v887,v3,v4,v5] .nil .nil) (.node [v0,v1,v886,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v888,v3,v4] (.node [v0,v1,v889,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrl : everyKey (rowOK 4 tree_4) tree_5rlrrrl = true := by decide +kernel
def tree_5rlrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v890,v3,v4] (.node [v0,v1,v2,v891,v3,v4] (.node [v0,v1,v2,v892,v3,v4] (.node [v0,v1,v2,v893,v3,v4] (.node [v0,v1,v2,v894,v3,v4] .nil .nil) (.node [v0,v1,v2,v85,v3,v4] .nil .nil)) (.node [v0,v1,v2,v895,v3,v4] (.node [v0,v1,v2,v896,v3,v4] .nil .nil) (.node [v0,v1,v2,v897,v3,v4] .nil .nil))) (.node [v0,v1,v2,v898,v3,v4] (.node [v0,v1,v2,v899,v3,v4] (.node [v0,v1,v2,v135,v3,v4] .nil .nil) (.node [v0,v1,v2,v900,v3,v4] .nil .nil)) (.node [v0,v1,v2,v901,v3,v4] (.node [v0,v1,v2,v902,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v903,v3,v4] (.node [v0,v1,v2,v904,v3,v4] (.node [v0,v1,v2,v214,v3,v4] (.node [v0,v1,v2,v905,v3,v4] .nil .nil) (.node [v0,v1,v2,v906,v3,v4] .nil .nil)) (.node [v0,v1,v2,v907,v3,v4] (.node [v0,v1,v2,v908,v3,v4] .nil .nil) (.node [v0,v1,v2,v909,v3,v4] .nil .nil))) (.node [v0,v1,v2,v910,v3,v5] (.node [v0,v1,v2,v662,v3,v5] (.node [v0,v1,v2,v911,v3,v12] .nil .nil) (.node [v0,v1,v2,v912,v3,v4] .nil .nil)) (.node [v0,v1,v2,v913,v3,v4] (.node [v0,v1,v2,v914,v3,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrrr : everyKey (rowOK 4 tree_4) tree_5rlrrrr = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := .node [v0,v1,v2,v915,v3,v4] tree_5rlrrrl tree_5rlrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by
  change (_ && everyKey _ tree_5rlrrrl && everyKey _ tree_5rlrrrr) = true
  rw [ok_tree_5rlrrrl, ok_tree_5rlrrrr]
  decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v291,v3,v4,v5] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v916,v66,v3,v4] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v917,v1,v2,v3,v4] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrllll : BinaryTree (List W) := (.node [v0,v1,v2,v918,v3,v4] (.node [v0,v1,v2,v919,v3,v4] (.node [v0,v1,v2,v920,v3,v4] (.node [v0,v1,v2,v921,v3,v4] (.node [v0,v1,v2,v922,v3,v4] .nil .nil) (.node [v0,v1,v2,v923,v3,v4] .nil .nil)) (.node [v0,v1,v2,v924,v3,v4] (.node [v0,v1,v2,v925,v3,v4] .nil .nil) (.node [v0,v1,v2,v926,v3,v4] .nil .nil))) (.node [v0,v1,v2,v927,v3,v4] (.node [v0,v1,v2,v213,v3,v4] (.node [v0,v1,v2,v928,v3,v4] .nil .nil) (.node [v0,v1,v2,v929,v3,v4] .nil .nil)) (.node [v0,v1,v2,v930,v3,v4] (.node [v0,v1,v2,v931,v3,v4] .nil .nil) (.node [v0,v1,v2,v932,v3,v4] .nil .nil)))) (.node [v0,v1,v2,v933,v3,v4] (.node [v0,v1,v2,v934,v3,v4] (.node [v0,v1,v2,v935,v3,v4] (.node [v0,v1,v2,v936,v3,v4] .nil .nil) (.node [v0,v1,v2,v937,v3,v4] .nil .nil)) (.node [v0,v1,v2,v122,v3,v4] (.node [v0,v1,v2,v938,v3,v4] .nil .nil) (.node [v0,v1,v2,v939,v3,v4] .nil .nil))) (.node [v0,v1,v2,v940,v3,v4] (.node [v0,v1,v2,v941,v3,v4] (.node [v0,v1,v2,v942,v3,v4] .nil .nil) (.node [v0,v1,v2,v943,v3,v4] .nil .nil)) (.node [v0,v1,v2,v148,v3,v112] (.node [v0,v1,v2,v944,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllll : everyKey (rowOK 4 tree_4) tree_5rrllll = true := by decide +kernel
def tree_5rrlllr : BinaryTree (List W) := (.node [v0,v1,v2,v510,v4,v175] (.node [v0,v1,v2,v17,v4,v5] (.node [v0,v1,v2,v148,v181,v12] (.node [v0,v1,v2,v148,v181,v5] (.node [v0,v1,v2,v148,v9,v5] .nil .nil) (.node [v0,v1,v2,v148,v181,v67] .nil .nil)) (.node [v0,v1,v2,v945,v3,v4] (.node [v0,v1,v2,v946,v3,v4] .nil .nil) (.node [v0,v1,v2,v190,v4,v5] .nil .nil))) (.node [v0,v1,v2,v947,v4,v5] (.node [v0,v1,v2,v17,v4,v12] (.node [v0,v1,v2,v17,v4,v948] .nil .nil) (.node [v0,v1,v2,v450,v4,v5] .nil .nil)) (.node [v0,v1,v2,v510,v431,v4] (.node [v0,v1,v2,v949,v4,v5] .nil .nil) (.node [v0,v1,v2,v510,v642,v4] .nil .nil)))) (.node [v0,v1,v2,v950,v4,v951] (.node [v0,v1,v2,v238,v4,v512] (.node [v0,v1,v2,v241,v4,v512] (.node [v0,v1,v2,v510,v4,v512] .nil .nil) (.node [v0,v1,v2,v344,v4,v5] .nil .nil)) (.node [v0,v1,v2,v347,v4,v5] (.node [v0,v1,v2,v952,v4,v512] .nil .nil) (.node [v0,v1,v2,v950,v4,v512] .nil .nil))) (.node [v0,v1,v2,v121,v4,v12] (.node [v0,v1,v2,v121,v4,v217] (.node [v0,v1,v2,v121,v77,v5] .nil .nil) (.node [v0,v1,v2,v121,v4,v5] .nil .nil)) (.node [v0,v1,v2,v953,v4,v5] (.node [v0,v1,v2,v954,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlllr : everyKey (rowOK 4 tree_4) tree_5rrlllr = true := by decide +kernel
def tree_5rrlll : BinaryTree (List W) := .node [v0,v1,v2,v148,v185,v5] tree_5rrllll tree_5rrlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by
  change (_ && everyKey _ tree_5rrllll && everyKey _ tree_5rrlllr) = true
  rw [ok_tree_5rrllll, ok_tree_5rrlllr]
  decide +kernel
def tree_5rrllrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v955,v4] (.node [v0,v1,v2,v3,v956,v4] (.node [v0,v1,v2,v957,v4,v5] (.node [v0,v1,v2,v958,v4,v5] (.node [v0,v1,v2,v959,v4,v5] .nil .nil) (.node [v0,v1,v2,v960,v4,v5] .nil .nil)) (.node [v0,v1,v2,v961,v4,v12] (.node [v0,v1,v2,v961,v4,v5] .nil .nil) (.node [v0,v1,v2,v962,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v963,v4] (.node [v0,v1,v2,v3,v65,v4] (.node [v0,v1,v2,v3,v964,v4] .nil .nil) (.node [v0,v1,v2,v3,v965,v4] .nil .nil)) (.node [v0,v1,v2,v3,v966,v12] (.node [v0,v1,v2,v3,v967,v4] .nil .nil) (.node [v0,v1,v2,v3,v673,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v968,v4] (.node [v0,v1,v2,v3,v969,v4] (.node [v0,v1,v2,v3,v970,v4] (.node [v0,v1,v2,v3,v971,v4] .nil .nil) (.node [v0,v1,v2,v3,v972,v4] .nil .nil)) (.node [v0,v1,v2,v3,v208,v4] (.node [v0,v1,v2,v3,v973,v4] .nil .nil) (.node [v0,v1,v2,v3,v974,v4] .nil .nil))) (.node [v0,v1,v2,v3,v975,v4] (.node [v0,v1,v2,v3,v976,v4] (.node [v0,v1,v2,v3,v977,v4] .nil .nil) (.node [v0,v1,v2,v3,v978,v4] .nil .nil)) (.node [v0,v1,v2,v3,v137,v12] (.node [v0,v1,v2,v3,v979,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrl : everyKey (rowOK 4 tree_4) tree_5rrllrl = true := by decide +kernel
def tree_5rrllrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v77,v217] (.node [v0,v1,v2,v3,v980,v12] (.node [v0,v1,v2,v3,v472,v12] (.node [v0,v1,v2,v3,v472,v112] (.node [v0,v1,v2,v3,v981,v4] .nil .nil) (.node [v0,v1,v2,v3,v472,v150] .nil .nil)) (.node [v0,v1,v2,v3,v226,v12] (.node [v0,v1,v2,v3,v982,v12] .nil .nil) (.node [v0,v1,v2,v3,v983,v12] .nil .nil))) (.node [v0,v1,v2,v3,v984,v12] (.node [v0,v1,v2,v3,v223,v12] (.node [v0,v1,v2,v3,v985,v4] .nil .nil) (.node [v0,v1,v2,v3,v986,v12] .nil .nil)) (.node [v0,v1,v2,v3,v987,v12] (.node [v0,v1,v2,v3,v988,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v88,v5] (.node [v0,v1,v2,v3,v989,v5] (.node [v0,v1,v2,v3,v77,v990] (.node [v0,v1,v2,v3,v77,v5] .nil .nil) (.node [v0,v1,v2,v3,v77,v12] .nil .nil)) (.node [v0,v1,v2,v3,v991,v5] (.node [v0,v1,v2,v3,v992,v5] .nil .nil) (.node [v0,v1,v2,v3,v88,v94] .nil .nil))) (.node [v0,v1,v2,v3,v993,v5] (.node [v0,v1,v2,v3,v88,v12] (.node [v0,v1,v2,v3,v88,v994] .nil .nil) (.node [v0,v1,v2,v3,v995,v5] .nil .nil)) (.node [v0,v1,v2,v3,v996,v5] (.node [v0,v1,v2,v3,v997,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllrr : everyKey (rowOK 4 tree_4) tree_5rrllrr = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := .node [v0,v1,v2,v3,v998,v5] tree_5rrllrl tree_5rrllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by
  change (_ && everyKey _ tree_5rrllrl && everyKey _ tree_5rrllrr) = true
  rw [ok_tree_5rrllrl, ok_tree_5rrllrr]
  decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v999,v4,v5] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1000] (.node [v0,v1,v2,v3,v4,v1001] (.node [v0,v1,v2,v3,v1002,v5] (.node [v0,v1,v2,v3,v1003,v5] (.node [v0,v1,v2,v3,v1004,v5] .nil .nil) (.node [v0,v1,v2,v3,v1005,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v125] (.node [v0,v1,v2,v3,v4,v1006] .nil .nil) (.node [v0,v1,v2,v3,v4,v164] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1007] (.node [v0,v1,v2,v3,v4,v1008] (.node [v0,v1,v2,v3,v4,v1009] .nil .nil) (.node [v0,v1,v2,v3,v4,v1010] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1011] (.node [v0,v1,v2,v3,v4,v1012] .nil .nil) (.node [v0,v1,v2,v3,v4,v1013] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1014] (.node [v0,v1,v2,v3,v4,v1015] (.node [v0,v1,v2,v3,v4,v7] (.node [v0,v1,v2,v3,v4,v1016] .nil .nil) (.node [v0,v1,v2,v3,v4,v1017] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1018] (.node [v0,v1,v2,v3,v4,v204] .nil .nil) (.node [v0,v1,v2,v3,v4,v1019] .nil .nil))) (.node [v0,v1,v2,v3,v4,v112] (.node [v0,v1,v2,v3,v4,v1020] (.node [v0,v1,v2,v3,v4,v1021] .nil .nil) (.node [v0,v1,v2,v3,v4,v193] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1022] (.node [v0,v1,v2,v3,v4,v1023] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrll : everyKey (rowOK 4 tree_4) tree_5rrlrll = true := by decide +kernel
def tree_5rrlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v217] (.node [v0,v1,v2,v3,v4,v1024] (.node [v0,v1,v2,v3,v4,v83] (.node [v0,v1,v2,v3,v4,v1025] (.node [v0,v1,v2,v3,v4,v20] .nil .nil) (.node [v0,v1,v2,v3,v4,v1026] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1027] (.node [v0,v1,v2,v3,v4,v1028] .nil .nil) (.node [v0,v1,v2,v3,v4,v1029] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1030] (.node [v0,v1,v2,v3,v4,v180] (.node [v0,v1,v2,v3,v4,v1031] .nil .nil) (.node [v0,v1,v2,v3,v4,v150] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1032] (.node [v0,v1,v2,v3,v4,v1033] .nil .nil) (.node [v0,v1,v2,v3,v4,v8] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1034] (.node [v0,v1,v2,v3,v4,v94] (.node [v0,v1,v2,v3,v4,v1035] (.node [v0,v1,v2,v3,v4,v1036] .nil .nil) (.node [v0,v1,v2,v3,v4,v1037] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1038] (.node [v0,v1,v2,v3,v4,v1039] .nil .nil) (.node [v0,v1,v2,v3,v4,v1040] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1041] (.node [v0,v1,v2,v3,v4,v1042] (.node [v0,v1,v2,v3,v4,v1043] .nil .nil) (.node [v0,v1,v2,v3,v4,v1044] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1045] (.node [v0,v1,v2,v3,v4,v1046] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrlr : everyKey (rowOK 4 tree_4) tree_5rrlrlr = true := by decide +kernel
def tree_5rrlrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1047] tree_5rrlrll tree_5rrlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by
  change (_ && everyKey _ tree_5rrlrll && everyKey _ tree_5rrlrlr) = true
  rw [ok_tree_5rrlrll, ok_tree_5rrlrlr]
  decide +kernel
def tree_5rrlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1048] (.node [v0,v1,v2,v3,v4,v1049] (.node [v0,v1,v2,v3,v4,v1050] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v1051] .nil .nil) (.node [v0,v1,v2,v3,v4,v1052] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1053] (.node [v0,v1,v2,v3,v4,v1054] .nil .nil) (.node [v0,v1,v2,v3,v4,v1055] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1056] (.node [v0,v1,v2,v3,v4,v1057] (.node [v0,v1,v2,v3,v4,v1058] .nil .nil) (.node [v0,v1,v2,v3,v4,v1059] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1060] (.node [v0,v1,v2,v3,v4,v1061] .nil .nil) (.node [v0,v1,v2,v3,v4,v1062] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1063] (.node [v0,v1,v2,v3,v4,v1064] (.node [v0,v1,v2,v3,v4,v1065] (.node [v0,v1,v2,v3,v4,v1066] .nil .nil) (.node [v0,v1,v2,v3,v4,v1067] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1068] (.node [v0,v1,v2,v3,v4,v1069] .nil .nil) (.node [v0,v1,v2,v3,v4,v64] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1070] (.node [v0,v1,v2,v3,v4,v1071] (.node [v0,v1,v2,v3,v4,v1072] .nil .nil) (.node [v0,v1,v2,v3,v4,v1073] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1074] (.node [v0,v1,v2,v3,v4,v1075] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrl : everyKey (rowOK 4 tree_4) tree_5rrlrrl = true := by decide +kernel
def tree_5rrlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v552] (.node [v0,v1,v2,v3,v4,v1076] (.node [v0,v1,v2,v3,v4,v212] (.node [v0,v1,v2,v3,v4,v1077] (.node [v0,v1,v2,v3,v4,v1078] .nil .nil) (.node [v0,v1,v2,v3,v4,v1079] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1080] (.node [v0,v1,v2,v3,v4,v1081] .nil .nil) (.node [v0,v1,v2,v3,v4,v139] .nil .nil))) (.node [v0,v1,v2,v3,v4,v95] (.node [v0,v1,v2,v3,v4,v1082] (.node [v0,v1,v2,v3,v4,v86] .nil .nil) (.node [v0,v1,v2,v3,v4,v1083] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1084] (.node [v0,v1,v2,v3,v4,v1085] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1086] (.node [v0,v1,v2,v3,v4,v1087] (.node [v0,v1,v2,v3,v4,v1088] (.node [v0,v1,v2,v3,v4,v1089] .nil .nil) (.node [v0,v1,v2,v3,v4,v1090] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1091] (.node [v0,v1,v2,v3,v4,v1092] .nil .nil) (.node [v0,v1,v2,v3,v4,v1093] .nil .nil))) (.node [v0,v1,v2,v3,v4,v205] (.node [v0,v1,v2,v3,v4,v1094] (.node [v0,v1,v2,v3,v4,v109] .nil .nil) (.node [v0,v1,v2,v3,v4,v1095] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1096] (.node [v0,v1,v2,v3,v4,v1097] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrrr : everyKey (rowOK 4 tree_4) tree_5rrlrrr = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1098] tree_5rrlrrl tree_5rrlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by
  change (_ && everyKey _ tree_5rrlrrl && everyKey _ tree_5rrlrrr) = true
  rw [ok_tree_5rrlrrl, ok_tree_5rrlrrr]
  decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1099] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v1100,v5] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v218] (.node [v0,v1,v2,v3,v4,v1101] (.node [v0,v1,v2,v3,v4,v1102] (.node [v0,v1,v2,v3,v4,v1103] (.node [v0,v1,v2,v3,v4,v1104] .nil .nil) (.node [v0,v1,v2,v3,v4,v1105] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1106] (.node [v0,v1,v2,v3,v4,v1107] .nil .nil) (.node [v0,v1,v2,v3,v4,v216] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1108] (.node [v0,v1,v2,v3,v4,v1109] (.node [v0,v1,v2,v3,v4,v1110] .nil .nil) (.node [v0,v1,v2,v3,v4,v207] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1111] (.node [v0,v1,v2,v3,v4,v203] .nil .nil) (.node [v0,v1,v2,v3,v4,v1112] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1113] (.node [v0,v1,v2,v3,v4,v1114] (.node [v0,v1,v2,v3,v4,v1115] (.node [v0,v1,v2,v3,v4,v1116] .nil .nil) (.node [v0,v1,v2,v3,v4,v1117] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1118] (.node [v0,v1,v2,v3,v4,v1119] .nil .nil) (.node [v0,v1,v2,v3,v4,v1120] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1121] (.node [v0,v1,v2,v3,v4,v1122] (.node [v0,v1,v2,v3,v4,v113] .nil .nil) (.node [v0,v1,v2,v3,v4,v1123] .nil .nil)) (.node [v0,v1,v2,v3,v4,v110] (.node [v0,v1,v2,v3,v4,v793] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlll : everyKey (rowOK 4 tree_4) tree_5rrrlll = true := by decide +kernel
def tree_5rrrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1124] (.node [v0,v1,v2,v3,v4,v1125] (.node [v0,v1,v2,v3,v4,v1126] (.node [v0,v1,v2,v3,v4,v1127] (.node [v0,v1,v2,v3,v4,v1128] .nil .nil) (.node [v0,v1,v2,v3,v4,v800] .nil .nil)) (.node [v0,v1,v2,v3,v4,v822] (.node [v0,v1,v2,v3,v4,v1129] .nil .nil) (.node [v0,v1,v2,v3,v4,v1130] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1131] (.node [v0,v1,v2,v3,v4,v87] (.node [v0,v1,v2,v3,v4,v1132] .nil .nil) (.node [v0,v1,v2,v3,v4,v1133] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1134] (.node [v0,v1,v2,v3,v4,v1135] .nil .nil) (.node [v0,v1,v2,v3,v4,v1136] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v1137] (.node [v0,v1,v2,v3,v4,v1138] (.node [v0,v1,v2,v3,v4,v67] (.node [v0,v1,v2,v3,v4,v1139] .nil .nil) (.node [v0,v1,v2,v3,v4,v1140] .nil .nil)) (.node [v0,v1,v2,v3,v4,v948] (.node [v0,v1,v2,v3,v4,v1141] .nil .nil) (.node [v0,v1,v2,v3,v4,v1142] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1143] (.node [v0,v1,v2,v3,v4,v1144] (.node [v0,v1,v2,v3,v4,v1145] .nil .nil) (.node [v0,v1,v2,v3,v4,v1146] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1147] (.node [v0,v1,v2,v3,v4,v1148] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrllr : everyKey (rowOK 4 tree_4) tree_5rrrllr = true := by decide +kernel
def tree_5rrrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1149] tree_5rrrlll tree_5rrrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by
  change (_ && everyKey _ tree_5rrrlll && everyKey _ tree_5rrrllr) = true
  rw [ok_tree_5rrrlll, ok_tree_5rrrllr]
  decide +kernel
def tree_5rrrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1150,v5] (.node [v0,v1,v2,v3,v4,v1151] (.node [v0,v1,v2,v3,v4,v994] (.node [v0,v1,v2,v3,v4,v1152] (.node [v0,v1,v2,v3,v4,v1153] .nil .nil) (.node [v0,v1,v2,v3,v4,v990] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1154] (.node [v0,v1,v2,v3,v4,v12] .nil .nil) (.node [v0,v1,v2,v3,v4,v1155] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1156] (.node [v0,v1,v2,v3,v4,v1157] (.node [v0,v1,v2,v3,v4,v1158] .nil .nil) (.node [v0,v1,v2,v3,v4,v1159] .nil .nil)) (.node [v0,v1,v2,v3,v1160,v5] (.node [v0,v1,v2,v3,v1161,v5] .nil .nil) (.node [v0,v1,v2,v3,v1162,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v664,v5] (.node [v0,v1,v2,v3,v164,v12] (.node [v0,v1,v2,v3,v1163,v5] (.node [v0,v1,v2,v3,v1164,v5] .nil .nil) (.node [v0,v1,v2,v3,v125,v12] .nil .nil)) (.node [v0,v1,v2,v3,v1165,v12] (.node [v0,v1,v2,v3,v1166,v12] .nil .nil) (.node [v0,v1,v2,v3,v1167,v5] .nil .nil))) (.node [v0,v1,v2,v3,v188,v5] (.node [v0,v1,v2,v3,v1168,v5] (.node [v0,v1,v2,v3,v1169,v12] .nil .nil) (.node [v0,v1,v2,v3,v1170,v5] .nil .nil)) (.node [v0,v1,v2,v3,v845,v5] (.node [v0,v1,v2,v3,v129,v12] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrl : everyKey (rowOK 4 tree_4) tree_5rrrlrl = true := by decide +kernel
def tree_5rrrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v348,v4,v5] (.node [v0,v1,v2,v3,v1171,v5] (.node [v0,v1,v2,v3,v112,v194] (.node [v0,v1,v2,v3,v7,v5] (.node [v0,v1,v2,v3,v7] .nil .nil) (.node [v0,v1,v2,v3,v1172,v12] .nil .nil)) (.node [v0,v1,v2,v3,v118,v150] (.node [v0,v1,v2,v3,v112,v157] .nil .nil) (.node [v0,v1,v2,v3,v1173,v5] .nil .nil))) (.node [v0,v1,v2,v1174,v4,v5] (.node [v0,v1,v2,v3,v161,v12] (.node [v0,v1,v2,v3,v174,v5] .nil .nil) (.node [v0,v1,v2,v3,v150,v181] .nil .nil)) (.node [v0,v1,v2,v1175,v4,v5] (.node [v0,v1,v2,v1176,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v140,v4,v5] (.node [v0,v1,v2,v1177,v4,v5] (.node [v0,v1,v2,v456,v4,v5] (.node [v0,v1,v2,v343,v4,v5] .nil .nil) (.node [v0,v1,v2,v1178,v4,v5] .nil .nil)) (.node [v0,v1,v2,v847,v4,v5] (.node [v0,v1,v2,v1179,v4,v5] .nil .nil) (.node [v0,v1,v2,v1180,v4,v5] .nil .nil))) (.node [v0,v1,v2,v178,v4,v5] (.node [v0,v1,v2,v1181,v4,v5] (.node [v0,v1,v2,v140,v4,v12] .nil .nil) (.node [v0,v1,v2,v1182,v4,v5] .nil .nil)) (.node [v0,v1,v2,v88,v9,v5] (.node [v0,v1,v2,v1183,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlrr : everyKey (rowOK 4 tree_4) tree_5rrrlrr = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1184,v12] tree_5rrrlrl tree_5rrrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by
  change (_ && everyKey _ tree_5rrrlrl && everyKey _ tree_5rrrlrr) = true
  rw [ok_tree_5rrrlrl, ok_tree_5rrrlrr]
  decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1185] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrll : BinaryTree (List W) := (.node [v0,v1,v1186,v3,v4,v5] (.node [v0,v1,v128,v3,v4,v5] (.node [v0,v1,v2,v4,v9,v12] (.node [v0,v1,v2,v4,v9,v5] (.node [v0,v1,v2,v4,v179,v5] .nil .nil) (.node [v0,v1,v2,v4,v9,v87] .nil .nil)) (.node [v0,v1,v1187,v3,v4,v5] (.node [v0,v1,v2,v4,v1188,v5] .nil .nil) (.node [v0,v1,v1189,v3,v4,v5] .nil .nil))) (.node [v0,v1,v1190,v3,v4,v5] (.node [v0,v1,v1191,v3,v4,v5] (.node [v0,v1,v128,v3,v4,v12] .nil .nil) (.node [v0,v1,v297,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1192,v3,v4,v5] (.node [v0,v1,v1193,v3,v4,v5] .nil .nil) (.node [v0,v1,v1194,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v3,v4,v11,v5] (.node [v0,v1,v3,v88,v11,v5] (.node [v0,v1,v148,v11,v181,v5] (.node [v0,v1,v1195,v3,v4,v5] .nil .nil) (.node [v0,v1,v1196,v4,v5,v184] .nil .nil)) (.node [v0,v1,v3,v4,v1026,v11] (.node [v0,v1,v3,v88,v157,v5] .nil .nil) (.node [v0,v1,v3,v4,v1197,v5] .nil .nil))) (.node [v0,v1,v4,v11,v181,v5] (.node [v0,v1,v3,v4,v11,v12] (.node [v0,v1,v3,v4,v11,v67] .nil .nil) (.node [v0,v1,v4,v161,v5,v184] .nil .nil)) (.node [v0,v1198,v2,v3,v4,v5] (.node [v0,v1,v4,v157,v9,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrll : everyKey (rowOK 4 tree_4) tree_5rrrrll = true := by decide +kernel
def tree_5rrrrlr : BinaryTree (List W) := (.node [v0,v66,v2,v3,v4,v21] (.node [v0,v665,v2,v3,v4,v5] (.node [v0,v461,v2,v3,v4,v5] (.node [v0,v298,v2,v3,v4,v5] (.node [v0,v1199,v2,v3,v4,v5] .nil .nil) (.node [v0,v356,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1200,v2,v3,v4,v5] (.node [v0,v1201,v2,v3,v4,v5] .nil .nil) (.node [v0,v1202,v2,v3,v4,v5] .nil .nil))) (.node [v0,v210,v2,v3,v4,v12] (.node [v0,v210,v66,v2,v3,v4] (.node [v0,v1203,v2,v3,v4,v5] .nil .nil) (.node [v0,v210,v2,v3,v4,v5] .nil .nil)) (.node [v0,v66,v2,v191,v3,v4] (.node [v0,v1204,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v2,v3,v77,v194,v5] (.node [v0,v2,v190,v4,v21,v5] (.node [v0,v2,v1205,v3,v4,v5] (.node [v0,v2,v32,v3,v4,v5] .nil .nil) (.node [v0,v2,v191,v3,v4,v5] .nil .nil)) (.node [v0,v2,v3,v1206,v4,v5] (.node [v0,v2,v17,v4,v5,v219] .nil .nil) (.node [v0,v2,v3,v77,v21,v5] .nil .nil))) (.node [v0,v2,v3,v4,v21,v12] (.node [v0,v2,v3,v4,v21,v5] (.node [v0,v2,v3,v4,v192,v5] .nil .nil) (.node [v0,v2,v3,v4,v21,v205] .nil .nil)) (.node [v1207,v1,v2,v3,v4,v5] (.node [v0,v2,v3,v4,v1208,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrlr : everyKey (rowOK 4 tree_4) tree_5rrrrlr = true := by decide +kernel
def tree_5rrrrl : BinaryTree (List W) := .node [v0,v1209,v2,v3,v4,v5] tree_5rrrrll tree_5rrrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by
  change (_ && everyKey _ tree_5rrrrll && everyKey _ tree_5rrrrlr) = true
  rw [ok_tree_5rrrrll, ok_tree_5rrrrlr]
  decide +kernel
def tree_5rrrrrl : BinaryTree (List W) := (.node [v304,v206,v1,v2,v3,v4] (.node [v72,v6,v1,v3,v4,v5] (.node [v352,v1,v2,v3,v4,v5] (.node [v182,v1,v2,v3,v4,v12] (.node [v182,v1,v2,v3,v4,v5] .nil .nil) (.node [v1210,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1211,v1,v2,v3,v4,v5] (.node [v1212,v1,v2,v3,v4,v5] .nil .nil) (.node [v1213,v1,v2,v3,v4,v5] .nil .nil))) (.node [v45,v15,v1,v2,v3,v5] (.node [v275,v33,v1,v2,v4,v5] (.node [v72,v1,v1214,v3,v4,v5] .nil .nil) (.node [v275,v1,v2,v1215,v4,v5] .nil .nil)) (.node [v15,v1,v2,v3,v118,v5] (.node [v15,v1,v2,v3,v4,v5] .nil .nil) (.node [v15,v1,v2,v3,v5] .nil .nil)))) (.node [v97,v1,v2,v3,v88,v5] (.node [v283,v2,v32,v3,v4,v5] (.node [v206,v1,v2,v3,v4,v5] (.node [v206,v1,v2,v3,v4] .nil .nil) (.node [v206,v1,v2,v3,v4,v678] .nil .nil)) (.node [v97,v1,v132,v4,v5,v184] (.node [v97,v92,v2,v3,v4,v5] .nil .nil) (.node [v97,v1,v66,v2,v3,v4] .nil .nil))) (.node [v97,v1,v2,v3,v4,v12] (.node [v97,v1,v2,v3,v4,v5] (.node [v97,v1,v2,v3,v4,v94] .nil .nil) (.node [v97,v1,v2,v3,v4,v1115] .nil .nil)) (.node [v1216,v1,v2,v3,v4,v5] (.node [v1217,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrrl = true := by decide +kernel
def tree_5rrrrrr : BinaryTree (List W) := (.node [v1,v2,v1218,v3,v4,v5] (.node [v6,v1,v103,v3,v4,v5] (.node [v33,v1,v2,v3,v4,v5] (.node [v1219,v1,v2,v3,v4,v12] (.node [v1219,v1,v2,v3,v4,v5] .nil .nil) (.node [v1220,v1,v2,v3,v4,v5] .nil .nil)) (.node [v33,v1,v2,v4,v5] (.node [v33,v1,v2,v285,v4,v5] .nil .nil) (.node [v6,v1,v2,v3,v4,v5] .nil .nil))) (.node [v1221,v2,v3,v4,v5,v219] (.node [v136,v2,v3,v4,v18,v5] (.node [v6,v1,v3,v4,v5] .nil .nil) (.node [v147,v2,v3,v18,v194,v5] .nil .nil)) (.node [v1,v2,v32,v3,v4,v5] (.node [v1,v66,v2,v3,v4,v18] .nil .nil) .nil))) (.node [v1,v2,v3,v4,v18,v110] (.node [v1,v2,v3,v77,v118,v5] (.node [v1,v2,v3,v1222,v4,v5] (.node [v1,v2,v1223,v3,v4,v5] .nil .nil) (.node [v1,v2,v3,v77,v18,v5] .nil .nil)) (.node [v1,v2,v3,v4,v1224,v5] (.node [v1,v2,v3,v4,v1015,v18] .nil .nil) (.node [v1,v2,v3,v4,v18,v5] .nil .nil))) (.node [v2,v3,v4,v129,v5,v219] (.node [v2,v32,v3,v4,v5] (.node [v1,v2,v3,v4,v18,v12] .nil .nil) (.node [v2,v32,v3,v4,v5,v219] .nil .nil)) (.node [v2,v3,v4,v118,v21,v5] (.node [v2,v3,v4,v18,v194,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrrr = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := .node [v1216,v1,v2,v3,v4,v12] tree_5rrrrrl tree_5rrrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by
  change (_ && everyKey _ tree_5rrrrrl && everyKey _ tree_5rrrrrr) = true
  rw [ok_tree_5rrrrrl, ok_tree_5rrrrrr]
  decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v1225,v1,v2,v3,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v88,v181,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1226] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v1227,v3,v4] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v1228,v63,v1,v2,v3,v4] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v28,v0,v1,v2,v3,v4,v12] (.node [v1229,v0,v1,v2,v3,v4,v5] (.node [v1230,v0,v1,v2,v3,v4,v12] (.node [v1230,v63,v0,v1,v2,v3,v4] (.node [v1230,v22,v0,v1,v2,v3,v4] (.node [v1230,v24,v0,v1,v2,v3,v4] .nil .nil) (.node [v1230,v47,v0,v1,v2,v3,v4] .nil .nil)) (.node [v1230,v0,v1,v2,v3,v4,v5] (.node [v1230,v0,v1,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v1231,v0,v1,v2,v3,v4,v5] (.node [v1232,v0,v1,v2,v3,v4,v5] (.node [v1233,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1234,v0,v1,v2,v3,v4,v5] (.node [v1235,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v29,v0,v1,v2,v3,v4,v5] (.node [v29,v24,v0,v1,v2,v3,v4] (.node [v1236,v0,v1,v2,v3,v4,v5] (.node [v1237,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v29,v0,v1,v2,v3,v4] (.node [v29,v44,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v28,v48,v0,v1,v2,v3,v4] (.node [v28,v22,v0,v1,v2,v3,v4] (.node [v29,v0,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v4,v5] (.node [v28,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v245,v0,v1,v2,v3,v4,v5] (.node [v237,v0,v1,v2,v3,v4,v5] (.node [v231,v0,v1,v2,v3,v4,v5] (.node [v229,v0,v1,v2,v3,v4,v12] (.node [v229,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v237,v24,v0,v1,v2,v3,v4] (.node [v231,v0,v1,v2,v3,v4,v12] .nil .nil) .nil)) (.node [v240,v22,v0,v1,v2,v3,v4] (.node [v1238,v0,v1,v2,v3,v4,v5] (.node [v1239,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v245,v24,v0,v1,v2,v3,v4] (.node [v240,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v249,v22,v0,v1,v2,v3,v4] (.node [v1240,v0,v1,v2,v3,v4,v5] (.node [v247,v0,v1,v2,v3,v4,v5] (.node [v247,v24,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1241,v0,v1,v2,v3,v4,v5] (.node [v1242,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v30,v22,v0,v1,v2,v3,v4] (.node [v30,v24,v0,v1,v2,v3,v4] (.node [v249,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v30,v0,v1,v2,v3,v4] (.node [v30,v102,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v24,v75,v0,v1,v2,v3,v4] (.node [v24,v377,v0,v1,v2,v3,v4] (.node [v266,v0,v1,v2,v3,v4,v5] (.node [v260,v24,v0,v1,v2,v3,v4] (.node [v1243,v0,v1,v2,v3,v4,v5] (.node [v1244,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v266,v24,v0,v1,v2,v3,v4] (.node [v260,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v24,v24,v0,v1,v2,v3,v4] (.node [v268,v0,v1,v2,v3,v4,v5] (.node [v268,v24,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v24,v22,v0,v1,v2,v3,v4] (.node [v24,v326,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v24,v47,v0,v1,v2,v3,v4] (.node [v24,v270,v0,v1,v2,v3,v4] (.node [v24,v44,v0,v1,v2,v3,v4] (.node [v24,v381,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v24,v272,v0,v1,v2,v3,v4] (.node [v24,v48,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v24,v273,v0,v1,v2,v3,v4] (.node [v24,v276,v0,v1,v2,v3,v4] (.node [v24,v274,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v24,v278,v0,v1,v2,v3,v4] (.node [v24,v378,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v24,v284,v0,v1,v2,v3,v4] (.node [v24,v281,v0,v1,v2,v3,v4] (.node [v24,v50,v0,v1,v2,v3,v4] (.node [v24,v280,v0,v1,v2,v3,v4] (.node [v24,v73,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v24,v279,v0,v1,v2,v3,v4] (.node [v24,v335,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v24,v271,v0,v1,v2,v3,v4] (.node [v24,v277,v0,v1,v2,v3,v4] (.node [v24,v102,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v24,v282,v0,v1,v2,v3,v4] (.node [v24,v327,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v24,v0,v72,v1,v2,v3,v4] (.node [v24,v63,v1,v2,v3,v4] (.node [v24,v63,v0,v1,v2,v3,v4] (.node [v24,v114,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v24,v0,v0,v1,v2,v3,v4] (.node [v24,v63,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v24,v0,v45,v1,v2,v3,v4] (.node [v24,v0,v275,v1,v2,v3,v4] (.node [v24,v0,v292,v1,v2,v3,v4] .nil .nil) .nil) (.node [v24,v0,v283,v1,v2,v3,v4] (.node [v24,v0,v304,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v30,v0,v1,v2,v3,v4,v5] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v24,v0,v1,v2,v3,v4,v157] (.node [v24,v0,v1,v2,v148,v3,v4] (.node [v24,v0,v1,v155,v2,v3,v4] (.node [v24,v0,v261,v1,v2,v3,v4] (.node [v24,v0,v619,v1,v2,v3,v4] (.node [v24,v0,v147,v1,v2,v3,v4] .nil .nil) .nil) (.node [v24,v0,v1,v132,v2,v3,v4] (.node [v24,v0,v1,v246,v2,v3,v4] .nil .nil) .nil)) (.node [v24,v0,v1,v2,v252,v3,v4] (.node [v24,v0,v1,v133,v2,v3,v4] (.node [v24,v0,v1,v66,v2,v3,v4] .nil .nil) .nil) (.node [v24,v0,v1,v2,v293,v3,v4] (.node [v24,v0,v1,v2,v103,v3,v4] .nil .nil) .nil))) (.node [v24,v0,v1,v2,v3,v472,v4] (.node [v24,v0,v1,v2,v3,v267,v4] (.node [v24,v0,v1,v2,v238,v3,v4] (.node [v24,v0,v1,v2,v510,v3,v4] .nil .nil) .nil) (.node [v24,v0,v1,v2,v3,v294,v4] (.node [v24,v0,v1,v2,v3,v285,v4] .nil .nil) .nil)) (.node [v24,v0,v1,v2,v3,v4,v125] (.node [v24,v0,v1,v2,v3,v4] (.node [v24,v0,v1,v2,v3,v223,v4] .nil .nil) .nil) (.node [v24,v0,v1,v2,v3,v4,v194] (.node [v24,v0,v1,v2,v3,v4,v118] .nil .nil) .nil)))) (.node [v317,v22,v0,v1,v2,v3,v4] (.node [v24,v0,v1,v2,v3,v4,v512] (.node [v24,v0,v1,v2,v3,v4,v678] (.node [v24,v0,v1,v2,v3,v4,v5] (.node [v24,v0,v1,v2,v3,v4,v181] .nil .nil) .nil) (.node [v24,v0,v1,v2,v3,v4,v562] (.node [v24,v0,v1,v2,v3,v4,v620] .nil .nil) .nil)) (.node [v24,v0,v1,v2,v3,v4,v184] (.node [v24,v0,v1,v2,v3,v4,v219] (.node [v24,v0,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v24,v304,v1,v2,v3,v4,v5] (.node [v24,v304,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v1245,v0,v1,v2,v3,v4,v5] (.node [v321,v0,v1,v2,v3,v4,v5] (.node [v321,v22,v0,v1,v2,v3,v4] (.node [v317,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1246,v0,v1,v2,v3,v4,v5] (.node [v1247,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v326,v22,v0,v1,v2,v3,v4] (.node [v1248,v0,v1,v2,v3,v4,v5] (.node [v1249,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v326,v327,v0,v1,v2,v3,v4] (.node [v326,v47,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v22,v278,v0,v1,v2,v3,v4] (.node [v22,v22,v0,v1,v2,v3,v4] (.node [v326,v0,v1,v2,v3,v4,v620] (.node [v326,v0,v619,v2,v3,v4,v5] (.node [v326,v63,v0,v1,v2,v3,v4] (.node [v326,v327,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v326,v0,v1,v2,v3,v4,v5] (.node [v326,v0,v1,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v324,v0,v1,v2,v3,v4,v5] (.node [v324,v22,v0,v1,v2,v3,v4] (.node [v326,v0,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v333,v0,v1,v2,v3,v4,v5] (.node [v333,v22,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v22,v272,v0,v1,v2,v3,v4] (.node [v22,v44,v0,v1,v2,v3,v4] (.node [v22,v381,v0,v1,v2,v3,v4] (.node [v22,v377,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v22,v48,v0,v1,v2,v3,v4] (.node [v22,v270,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v22,v276,v0,v1,v2,v3,v4] (.node [v22,v274,v0,v1,v2,v3,v4] (.node [v22,v47,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v22,v378,v0,v1,v2,v3,v4] (.node [v22,v273,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v22,v271,v0,v1,v2,v3,v4] (.node [v22,v335,v0,v1,v3,v4] (.node [v22,v280,v0,v1,v2,v3,v4] (.node [v22,v73,v0,v1,v2,v3,v4] (.node [v22,v75,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v22,v335,v0,v1,v2,v3,v4] (.node [v22,v50,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v22,v281,v0,v1,v2,v3,v4] (.node [v22,v279,v0,v1,v2,v3,v4] (.node [v22,v335,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v22,v277,v0,v1,v2,v3,v4] (.node [v22,v102,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v22,v126,v0,v1,v2,v3,v4] (.node [v22,v284,v0,v1,v2,v3,v4] (.node [v22,v282,v0,v1,v2,v3,v4] (.node [v22,v327,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v22,v63,v0,v1,v2,v3,v4] (.node [v22,v114,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v22,v0,v292,v1,v2,v3,v4] (.node [v22,v0,v72,v1,v2,v3,v4] (.node [v22,v0,v251,v1,v2,v3,v4] .nil .nil) .nil) (.node [v22,v0,v45,v1,v2,v3,v4] (.node [v22,v0,v275,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v326,v327,v0,v2,v3,v4] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v24,v0,v136,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v22,v0,v1,v2,v3,v4,v164] (.node [v22,v0,v1,v2,v2,v3,v4] (.node [v22,v0,v1,v322,v2,v3,v4] (.node [v22,v0,v147,v1,v2,v3,v4] (.node [v22,v0,v136,v1,v2,v3,v4] (.node [v22,v0,v283,v1,v2,v3,v4] .nil .nil) .nil) (.node [v22,v0,v250,v1,v2,v3,v4] (.node [v22,v0,v619,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v22,v0,v1,v66,v2,v3,v4] (.node [v22,v0,v1,v155,v2,v3,v4] (.node [v22,v0,v1,v132,v2,v3,v4] .nil .nil) .nil) (.node [v22,v0,v1,v66,v3,v4,v5] (.node [v22,v0,v1,v66,v3,v4] .nil .nil) .nil))) (.node [v22,v0,v1,v2,v3,v325,v4] (.node [v22,v0,v1,v2,v148,v3,v4] (.node [v22,v0,v1,v2,v293,v3,v4] (.node [v22,v0,v1,v2,v103,v3,v4] .nil .nil) .nil) (.node [v22,v0,v1,v2,v241,v3,v4] (.node [v22,v0,v1,v2,v510,v3,v4] .nil .nil) .nil)) (.node [v22,v0,v1,v2,v3,v472,v4] (.node [v22,v0,v1,v2,v3,v294,v4] (.node [v22,v0,v1,v2,v3,v285,v4] .nil .nil) .nil) (.node [v22,v0,v1,v2,v3,v4] (.node [v22,v0,v1,v2,v3,v226,v4] .nil .nil) .nil)))) (.node [v22,v0,v1,v2,v3,v4,v184] (.node [v22,v0,v1,v2,v3,v4,v678] (.node [v22,v0,v1,v2,v3,v4,v157] (.node [v22,v0,v1,v2,v3,v4,v194] (.node [v22,v0,v1,v2,v3,v4,v118] .nil .nil) .nil) (.node [v22,v0,v1,v2,v3,v4,v5] (.node [v22,v0,v1,v2,v3,v4,v181] .nil .nil) .nil)) (.node [v22,v0,v1,v2,v3,v4,v512] (.node [v22,v0,v1,v2,v3,v4,v562] (.node [v22,v0,v1,v2,v3,v4,v620] .nil .nil) .nil) (.node [v22,v0,v1,v2,v3,v4,v219] (.node [v22,v0,v1,v2,v3,v4,v12] .nil .nil) .nil))) (.node [v36,v0,v1,v2,v3,v4,v5] (.node [v37,v0,v1,v2,v3,v4,v5] (.node [v37,v0,v1,v2,v3,v4] (.node [v37,v0,v1,v2,v103,v3,v4] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v4] (.node [v36,v0,v1,v2,v293,v3,v4] .nil .nil) .nil)) (.node [v377,v378,v0,v1,v2,v3,v4] (.node [v377,v47,v0,v1,v2,v3,v4] (.node [v1250,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v377,v378,v0,v1,v2,v4,v5] (.node [v377,v378,v0,v1,v2,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v1251,v0,v1,v2,v3,v4,v5] (.node [v381,v47,v0,v1,v2,v3,v5] (.node [v40,v0,v1,v2,v3,v285,v4] (.node [v377,v0,v1,v2,v3,v4,v5] (.node [v377,v0,v1,v2,v510,v4,v5] (.node [v377,v0,v1,v66,v2,v3,v4] .nil .nil) .nil) (.node [v377,v0,v1,v2,v3,v4,v12] (.node [v377,v0,v1,v2,v3,v4,v512] .nil .nil) .nil)) (.node [v1252,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v381,v47,v0,v1,v2,v3,v4] (.node [v381,v47,v0,v1,v2,v3] .nil .nil) .nil))) (.node [v39,v0,v1,v2,v3,v4] (.node [v381,v0,v1,v2,v3,v472,v5] (.node [v381,v0,v1,v66,v2,v3,v4] (.node [v381,v63,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v381,v0,v1,v2,v3,v4,v12] (.node [v381,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v41,v0,v1,v2,v3,v4] (.node [v39,v0,v1,v2,v3,v4,v5] (.node [v39,v0,v1,v2,v3,v4,v118] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v4,v5] (.node [v41,v0,v1,v2,v3,v4,v157] .nil .nil) .nil)))) (.node [v399,v0,v1,v2,v3,v4,v5] (.node [v43,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4] (.node [v1253,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v43,v0,v1,v2,v3,v4] (.node [v38,v0,v1,v2,v3,v4,v219] .nil .nil) .nil)) (.node [v1254,v0,v1,v2,v3,v4,v5] (.node [v1255,v0,v1,v2,v3,v4,v5] (.node [v43,v0,v1,v2,v3,v4,v184] .nil .nil) .nil) (.node [v399,v47,v0,v1,v2,v3,v4] (.node [v1256,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v405,v0,v1,v2,v3,v4,v5] (.node [v1257,v0,v1,v2,v3,v4,v5] (.node [v398,v0,v1,v2,v3,v4,v5] (.node [v398,v47,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1258,v0,v1,v2,v3,v4,v5] (.node [v1259,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1260,v0,v1,v2,v3,v4,v5] (.node [v1261,v0,v1,v2,v3,v4,v5] (.node [v1262,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v403,v0,v1,v2,v3,v4,v5] (.node [v403,v47,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v377,v63,v0,v1,v2,v3,v4] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v1263,v0,v1,v2,v3,v4,v5] (.node [v44,v0,v45,v1,v2,v3,v5] (.node [v42,v0,v1,v2,v3,v4,v5] (.node [v42,v47,v0,v1,v2,v3,v4] (.node [v42,v44,v0,v1,v2,v3,v4] (.node [v1264,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v42,v0,v1,v2,v3,v4] (.node [v42,v63,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v44,v282,v1,v2,v3,v4,v5] (.node [v44,v47,v0,v1,v2,v3,v4] (.node [v44,v270,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v44,v63,v0,v1,v2,v3,v4] (.node [v44,v114,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v44,v45,v1,v2,v3,v4,v5] (.node [v44,v0,v1,v2,v3,v4,v5] (.node [v44,v0,v1,v66,v2,v3,v4] (.node [v44,v0,v147,v1,v2,v3,v5] .nil .nil) .nil) (.node [v44,v0,v1,v2,v3,v118,v5] (.node [v44,v0,v1,v2,v3,v4,v12] .nil .nil) .nil)) (.node [v417,v0,v1,v2,v3,v4,v5] (.node [v44,v1,v2,v3,v4,v5,v219] (.node [v44,v45,v1,v2,v3,v5] .nil .nil) .nil) (.node [v419,v0,v1,v2,v3,v4,v5] (.node [v419,v47,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v270,v63,v0,v1,v2,v3,v4] (.node [v415,v0,v1,v2,v3,v4,v5] (.node [v1265,v0,v1,v2,v3,v4,v5] (.node [v1266,v0,v1,v2,v3,v4,v5] (.node [v1267,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v415,v47,v0,v1,v2,v3,v4] (.node [v1268,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v270,v271,v0,v2,v3,v4,v5] (.node [v270,v271,v0,v1,v2,v3,v5] (.node [v270,v47,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v270,v114,v0,v1,v2,v3,v5] (.node [v270,v271,v0,v2,v3,v5] .nil .nil) .nil))) (.node [v270,v0,v1,v2,v3,v194,v5] (.node [v270,v0,v1,v66,v2,v3,v4] (.node [v270,v0,v147,v2,v3,v4,v5] (.node [v270,v0,v283,v2,v3,v4,v5] .nil .nil) .nil) (.node [v270,v0,v1,v2,v3,v4,v12] (.node [v270,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v422,v0,v1,v2,v3,v4,v5] (.node [v1269,v0,v1,v2,v3,v4,v5] (.node [v270,v0,v2,v3,v4,v5,v219] .nil .nil) .nil) (.node [v51,v47,v0,v1,v2,v3,v4] (.node [v51,v48,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v272,v279,v0,v1,v2,v4,v5] (.node [v48,v0,v1,v2,v148,v3,v5] (.node [v48,v50,v0,v1,v2,v3,v5] (.node [v48,v272,v0,v1,v2,v3,v5] (.node [v51,v0,v1,v2,v3,v4,v5] (.node [v51,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v48,v278,v0,v1,v3,v4,v5] (.node [v48,v47,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v48,v63,v0,v1,v2,v3,v4] (.node [v48,v50,v0,v1,v3,v5] (.node [v48,v50,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v48,v0,v1,v66,v2,v3,v4] (.node [v48,v0,v1,v155,v3,v4,v5] .nil .nil) .nil))) (.node [v430,v47,v0,v1,v2,v3,v4] (.node [v48,v0,v1,v2,v3,v157,v5] (.node [v48,v0,v1,v2,v3,v4,v12] (.node [v48,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v434,v0,v1,v2,v3,v4,v5] (.node [v48,v0,v1,v3,v4,v5,v184] .nil .nil) .nil)) (.node [v272,v273,v0,v1,v2,v3,v5] (.node [v272,v47,v0,v1,v2,v3,v4] (.node [v430,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v272,v273,v0,v1,v2,v5] (.node [v272,v273,v0,v1,v2,v4,v5] .nil .nil) .nil)))) (.node [v47,v274,v0,v1,v2,v3,v4] (.node [v272,v0,v1,v2,v3,v4,v12] (.node [v272,v0,v1,v66,v2,v3,v4] (.node [v272,v0,v1,v155,v2,v3,v5] (.node [v272,v63,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v272,v0,v1,v2,v3,v4,v5] (.node [v272,v0,v1,v2,v148,v4,v5] .nil .nil) .nil)) (.node [v1270,v0,v1,v2,v3,v4,v5] (.node [v272,v0,v1,v2,v4,v5,v184] (.node [v272,v0,v1,v2,v3,v181,v5] .nil .nil) .nil) (.node [v47,v47,v0,v1,v2,v3,v4] (.node [v438,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v47,v73,v0,v1,v2,v3,v4] (.node [v47,v378,v0,v1,v2,v3,v4] (.node [v47,v273,v0,v1,v2,v3,v4] (.node [v47,v276,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v47,v75,v0,v1,v2,v3,v4] (.node [v47,v278,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v47,v335,v0,v1,v2,v3,v4] (.node [v47,v50,v0,v1,v2,v3,v4] (.node [v47,v280,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v47,v281,v0,v1,v2,v3,v4] (.node [v47,v279,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v51,v0,v1,v66,v2,v3,v4] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v1271,v0,v1,v2,v3,v4,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v22,v0,v304,v1,v2,v3,v4] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v47,v0,v1,v66,v2,v3,v4] (.node [v47,v0,v275,v1,v2,v3,v4] (.node [v47,v114,v0,v1,v2,v3,v4] (.node [v47,v327,v0,v1,v2,v3,v4] (.node [v47,v271,v0,v1,v2,v3,v4] (.node [v47,v277,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v47,v284,v0,v1,v2,v3,v4] (.node [v47,v282,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v47,v0,v409,v1,v2,v3,v4] (.node [v47,v63,v0,v1,v2,v3,v4] (.node [v47,v116,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v47,v0,v292,v1,v2,v3,v4] (.node [v47,v0,v72,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v47,v0,v404,v1,v2,v3,v4] (.node [v47,v0,v283,v1,v2,v3,v4] (.node [v47,v0,v304,v1,v2,v3,v4] (.node [v47,v0,v45,v1,v2,v3,v4] .nil .nil) .nil) (.node [v47,v0,v147,v1,v2,v3,v4] (.node [v47,v0,v136,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v47,v0,v1,v132,v2,v3,v4] (.node [v47,v0,v1,v416,v2,v3,v4] (.node [v47,v0,v619,v1,v2,v3,v4] .nil .nil) .nil) (.node [v47,v0,v1,v152,v2,v3,v4] (.node [v47,v0,v1,v155,v2,v3,v4] .nil .nil) .nil)))) (.node [v47,v0,v1,v2,v3,v4,v4] (.node [v47,v0,v1,v2,v510,v3,v4] (.node [v47,v0,v1,v2,v293,v3,v4] (.node [v47,v0,v1,v2,v103,v3,v4] (.node [v47,v0,v1,v2,v426,v3,v4] .nil .nil) .nil) (.node [v47,v0,v1,v2,v400,v3,v4] (.node [v47,v0,v1,v2,v148,v3,v4] .nil .nil) .nil)) (.node [v47,v0,v1,v2,v3,v294,v4] (.node [v47,v0,v1,v2,v3,v285,v4] (.node [v47,v0,v1,v2,v3,v431,v4] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3,v4] (.node [v47,v0,v1,v2,v3,v472,v4] .nil .nil) .nil))) (.node [v47,v0,v1,v2,v3,v4,v678] (.node [v47,v0,v1,v2,v3,v4,v157] (.node [v47,v0,v1,v2,v3,v4,v194] (.node [v47,v0,v1,v2,v3,v4,v118] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v3,v4,v181] .nil .nil) .nil)) (.node [v47,v0,v1,v2,v3,v4,v512] (.node [v47,v0,v1,v2,v3,v4,v562] (.node [v47,v0,v1,v2,v3,v4,v620] .nil .nil) .nil) (.node [v47,v0,v1,v2,v3,v4,v219] (.node [v47,v0,v1,v2,v3,v4,v12] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v1272,v0,v1,v2,v3,v4,v5] (.node [v55,v0,v1,v2,v3,v4,v5] (.node [v1273,v0,v1,v2,v3,v4,v5] (.node [v459,v0,v1,v2,v3,v4,v5] (.node [v47,v0,v1,v2,v3,v12] (.node [v47,v0,v1,v2,v3,v5,v12] .nil .nil) .nil) (.node [v1274,v0,v1,v2,v3,v4,v5] (.node [v469,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v54,v0,v1,v2,v3,v5] (.node [v54,v0,v1,v2,v3,v4,v5] (.node [v1275,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v471,v0,v1,v2,v3,v4,v5] (.node [v54,v0,v1,v2,v3,v5,v219] .nil .nil) .nil))) (.node [v1276,v0,v1,v2,v3,v4,v5] (.node [v475,v0,v1,v2,v3,v4,v5] (.node [v55,v0,v1,v2,v3,v5,v184] (.node [v55,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v1277,v0,v1,v2,v3,v4,v5] (.node [v480,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1278,v0,v1,v2,v3,v4,v5] (.node [v1279,v0,v1,v2,v3,v4,v5] (.node [v1280,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1281,v0,v1,v2,v3,v4,v5] (.node [v1282,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v274,v0,v1,v66,v2,v3,v4] (.node [v274,v276,v0,v1,v2,v4,v5] (.node [v485,v63,v0,v1,v2,v3,v4] (.node [v1283,v0,v1,v2,v3,v4,v5] (.node [v1284,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1285,v0,v1,v2,v3,v4,v5] (.node [v485,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v274,v0,v275,v1,v2,v4,v5] (.node [v274,v63,v0,v1,v2,v3,v4] (.node [v274,v284,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v274,v0,v209,v2,v3,v4,v5] (.node [v274,v0,v136,v1,v2,v4,v5] .nil .nil) .nil))) (.node [v274,v275,v1,v2,v4,v5] (.node [v274,v0,v1,v2,v285,v4,v5] (.node [v274,v0,v1,v2,v3,v4,v12] (.node [v274,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v274,v275,v1,v2,v3,v4,v5] (.node [v274,v0,v210,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1286,v0,v1,v2,v3,v4,v5] (.node [v1287,v0,v1,v2,v3,v4,v5] (.node [v488,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1288,v0,v1,v2,v3,v4,v5] (.node [v1289,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v47,v0,v1,v2,v3,v4,v184] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v273,v0,v1,v2,v3,v4,v64] (.node [v276,v0,v1,v2,v294,v4,v5] (.node [v276,v63,v0,v1,v2,v3,v4] (.node [v276,v277,v0,v2,v3,v4,v5] (.node [v276,v277,v0,v1,v2,v4,v5] (.node [v276,v279,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v276,v284,v0,v1,v2,v4,v5] (.node [v276,v277,v0,v2,v4,v5] .nil .nil) .nil)) (.node [v276,v0,v1,v2,v148,v4,v5] (.node [v276,v0,v1,v66,v2,v3,v4] (.node [v276,v0,v136,v2,v3,v4,v5] .nil .nil) .nil) (.node [v276,v0,v1,v2,v3,v4,v12] (.node [v276,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v273,v63,v0,v1,v2,v3,v4] (.node [v1290,v0,v1,v2,v3,v4,v5] (.node [v1291,v0,v1,v2,v3,v4,v5] (.node [v276,v0,v1,v2,v4,v5,v184] .nil .nil) .nil) (.node [v1292,v0,v1,v2,v3,v4,v5] (.node [v1293,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v273,v0,v1,v2,v148,v3,v5] (.node [v273,v0,v1,v66,v2,v3,v4] (.node [v273,v0,v136,v1,v2,v4,v5] .nil .nil) .nil) (.node [v273,v0,v1,v2,v3,v4,v5] (.node [v273,v0,v1,v2,v3,v65,v4] .nil .nil) .nil)))) (.node [v378,v0,v1,v2,v510,v3,v4] (.node [v59,v0,v1,v2,v4,v5] (.node [v443,v0,v1,v2,v3,v4,v5] (.node [v273,v0,v1,v2,v4,v181,v5] (.node [v273,v0,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v59,v0,v1,v2,v4,v194,v5] (.node [v59,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v378,v327,v0,v1,v2,v3,v4] (.node [v499,v0,v1,v2,v3,v4,v5] (.node [v499,v0,v1,v66,v2,v3,v4] .nil .nil) .nil) (.node [v378,v0,v1,v66,v2,v3,v4] (.node [v378,v63,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v1294,v0,v1,v2,v3,v4,v5] (.node [v378,v0,v1,v2,v3,v4,v12] (.node [v378,v0,v1,v2,v3,v4,v620] (.node [v378,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1295,v0,v1,v2,v3,v4,v5] (.node [v378,v0,v1,v2,v4,v5,v512] .nil .nil) .nil)) (.node [v278,v279,v0,v1,v4,v5] (.node [v278,v279,v0,v1,v3,v4,v5] (.node [v278,v279,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v278,v0,v1,v132,v3,v4,v5] (.node [v278,v63,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v1296,v0,v1,v2,v3,v4,v5] (.node [v232,v0,v1,v2,v3,v4,v5] (.node [v1297,v0,v1,v2,v3,v4,v5] (.node [v278,v0,v1,v2,v4,v5,v184] (.node [v278,v0,v1,v2,v3,v4,v12] (.node [v278,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1298,v0,v1,v2,v3,v4,v5] (.node [v278,v0,v1,v3,v4,v157,v5] .nil .nil) .nil)) (.node [v58,v0,v1,v2,v4,v5] (.node [v58,v0,v1,v2,v3,v4,v5] (.node [v1299,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1300,v0,v1,v2,v3,v4,v5] (.node [v58,v0,v1,v2,v4,v5,v219] .nil .nil) .nil))) (.node [v56,v0,v1,v3,v4,v5] (.node [v504,v0,v1,v2,v3,v4,v5] (.node [v1301,v0,v1,v2,v3,v4,v5] (.node [v232,v0,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v56,v0,v1,v148,v3,v4,v5] (.node [v56,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v62,v0,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v2,v3,v4] (.node [v62,v0,v1,v2,v148,v3,v4] .nil .nil) .nil) (.node [v1302,v0,v1,v2,v3,v4,v5] (.node [v1303,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v75,v63,v0,v1,v2,v3,v4] (.node [v1304,v0,v1,v2,v3,v4,v5] (.node [v1305,v0,v1,v2,v3,v4,v5] (.node [v1306,v0,v1,v2,v3,v4,v5] (.node [v1307,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1308,v0,v1,v2,v3,v4,v5] (.node [v1309,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v524,v63,v0,v1,v2,v3,v4] (.node [v1310,v0,v1,v2,v3,v4,v5] (.node [v1311,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v75,v282,v1,v2,v3,v4,v5] (.node [v524,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v75,v1,v2,v3,v4,v5,v219] (.node [v75,v0,v1,v2,v3,v4,v5] (.node [v75,v0,v1,v66,v2,v3,v4] (.node [v75,v0,v283,v2,v3,v4,v5] .nil .nil) .nil) (.node [v75,v0,v2,v3,v4,v5,v219] (.node [v75,v0,v1,v2,v3,v4,v12] .nil .nil) .nil)) (.node [v1312,v0,v1,v2,v3,v4,v5] (.node [v527,v0,v1,v2,v3,v4,v5] (.node [v75,v2,v3,v4,v5,v219] .nil .nil) .nil) (.node [v1313,v0,v1,v2,v3,v4,v5] (.node [v1314,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v278,v0,v1,v66,v2,v3,v4] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v276,v273,v0,v1,v2,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v1315,v0,v1,v2,v3,v4,v5] (.node [v73,v0,v1,v2,v214,v3,v4] (.node [v73,v280,v0,v1,v3,v4,v5] (.node [v529,v63,v0,v1,v2,v3,v4] (.node [v1316,v0,v1,v2,v3,v4,v5] (.node [v1317,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1318,v0,v1,v2,v3,v4,v5] (.node [v529,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v73,v0,v72,v1,v3,v4,v5] (.node [v73,v63,v0,v1,v2,v3,v4] (.node [v73,v102,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v73,v0,v1,v66,v2,v3,v4] (.node [v73,v0,v292,v1,v3,v4,v5] .nil .nil) .nil))) (.node [v73,v72,v1,v3,v4,v5] (.node [v73,v0,v1,v2,v3,v4,v12] (.node [v73,v0,v1,v2,v3,v4,v212] (.node [v73,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v73,v72,v1,v2,v3,v4,v5] (.node [v73,v0,v1,v103,v3,v4,v5] .nil .nil) .nil)) (.node [v78,v0,v1,v2,v3,v4,v5] (.node [v78,v0,v1,v2,v3,v4] (.node [v78,v0,v1,v66,v2,v3,v4] .nil .nil) .nil) (.node [v1319,v0,v1,v2,v3,v4,v5] (.node [v1320,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v280,v0,v1,v2,v3,v4,v5] (.node [v280,v281,v0,v3,v4,v5] (.node [v1321,v0,v1,v2,v3,v4,v5] (.node [v1322,v0,v1,v2,v3,v4,v5] (.node [v1323,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v280,v281,v0,v2,v3,v4,v5] (.node [v280,v281,v0,v1,v3,v4,v5] .nil .nil) .nil)) (.node [v280,v0,v292,v2,v3,v4,v5] (.node [v280,v63,v0,v1,v2,v3,v4] (.node [v280,v102,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v280,v0,v1,v2,v135,v3,v4] (.node [v280,v0,v1,v66,v2,v3,v4] .nil .nil) .nil))) (.node [v1324,v0,v1,v2,v3,v4,v5] (.node [v280,v0,v1,v293,v3,v4,v5] (.node [v280,v0,v1,v2,v3,v4,v12] (.node [v280,v0,v1,v2,v3,v4,v139] .nil .nil) .nil) (.node [v539,v0,v1,v2,v3,v4,v5] (.node [v539,v0,v1,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v1325,v0,v1,v2,v3,v4,v5] (.node [v1326,v0,v1,v2,v3,v4,v5] (.node [v1327,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v50,v63,v0,v1,v2,v3,v4] (.node [v1328,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v279,v0,v1,v2,v3,v4,v5] (.node [v335,v0,v1,v2,v3,v4,v5] (.node [v50,v0,v1,v3,v4,v157,v5] (.node [v50,v0,v1,v2,v3,v4,v5] (.node [v50,v0,v1,v2,v85,v3,v4] (.node [v50,v0,v1,v66,v2,v3,v4] .nil .nil) .nil) (.node [v50,v0,v1,v2,v3,v4,v12] (.node [v50,v0,v1,v2,v3,v4,v86] .nil .nil) .nil)) (.node [v1329,v0,v1,v2,v3,v4,v5] (.node [v425,v0,v1,v2,v3,v4,v5] (.node [v425,v0,v1,v66,v2,v3,v4] .nil .nil) .nil) (.node [v335,v0,v1,v66,v2,v3,v4] (.node [v335,v63,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v225,v0,v1,v2,v3,v4,v12] (.node [v355,v0,v1,v2,v3,v4,v5] (.node [v335,v0,v1,v3,v4,v5,v562] (.node [v335,v0,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v225,v0,v1,v2,v3,v4,v5] (.node [v338,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v279,v0,v1,v132,v2,v4,v5] (.node [v279,v0,v136,v1,v2,v4,v5] (.node [v279,v63,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v279,v0,v1,v93,v2,v3,v4] (.node [v279,v0,v1,v66,v2,v3,v4] .nil .nil) .nil)))) (.node [v553,v0,v1,v2,v3,v4,v5] (.node [v1330,v0,v1,v2,v3,v4,v5] (.node [v279,v0,v1,v2,v4,v181,v5] (.node [v279,v0,v1,v2,v3,v4,v12] (.node [v279,v0,v1,v2,v3,v4,v95] .nil .nil) .nil) (.node [v1331,v0,v1,v2,v3,v4,v5] (.node [v279,v0,v1,v3,v4,v5,v184] .nil .nil) .nil)) (.node [v70,v0,v1,v3,v4,v5,v219] (.node [v70,v0,v1,v3,v4,v5] (.node [v70,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1332,v0,v1,v2,v3,v4,v5] (.node [v554,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v69,v0,v1,v2,v4,v5] (.node [v500,v0,v1,v2,v3,v4,v5] (.node [v500,v0,v1,v66,v2,v3,v4] (.node [v337,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v69,v0,v1,v2,v3,v4,v5] (.node [v69,v0,v1,v155,v2,v4,v5] .nil .nil) .nil)) (.node [v84,v0,v1,v2,v3,v4,v5] (.node [v84,v0,v1,v2,v3,v4] (.node [v84,v0,v1,v155,v2,v3,v4] .nil .nil) .nil) (.node [v1333,v0,v1,v2,v3,v4,v5] (.node [v572,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v50,v0,v1,v155,v2,v3,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v102,v284,v1,v2,v3,v4,v5] (.node [v281,v0,v1,v2,v3,v4,v5] (.node [v281,v277,v0,v2,v3,v4,v5] (.node [v540,v0,v1,v66,v2,v3,v4] (.node [v1334,v0,v1,v2,v3,v4,v5] (.node [v1335,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1336,v0,v1,v2,v3,v4,v5] (.node [v540,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v281,v0,v136,v2,v3,v4,v5] (.node [v281,v0,v292,v1,v3,v4,v5] (.node [v281,v63,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v281,v0,v1,v66,v2,v3,v4] (.node [v281,v0,v1,v134,v2,v4,v5] .nil .nil) .nil))) (.node [v1337,v0,v1,v2,v3,v4,v5] (.node [v281,v0,v2,v293,v3,v4,v5] (.node [v281,v0,v1,v2,v140,v4,v5] (.node [v281,v0,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v1338,v0,v1,v2,v3,v4,v5] (.node [v577,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v98,v0,v1,v66,v2,v3,v4] (.node [v98,v63,v0,v1,v2,v3,v4] (.node [v98,v102,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v98,v0,v1,v2,v3,v4,v5] (.node [v98,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v1339,v0,v1,v2,v3,v4,v5] (.node [v102,v0,v1,v2,v3,v4,v12] (.node [v102,v0,v292,v1,v3,v4,v5] (.node [v102,v0,v72,v1,v3,v4,v5] (.node [v102,v63,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v102,v0,v1,v2,v3,v4,v5] (.node [v102,v0,v1,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v102,v1,v2,v103,v3,v4,v5] (.node [v102,v275,v1,v2,v3,v4,v5] (.node [v102,v0,v1,v103,v3,v4,v5] .nil .nil) .nil) (.node [v1340,v0,v1,v2,v3,v4,v5] (.node [v102,v1,v103,v3,v4,v5] .nil .nil) .nil))) (.node [v1341,v0,v1,v2,v3,v4,v5] (.node [v1342,v0,v1,v2,v3,v4,v5] (.node [v590,v0,v1,v2,v3,v4,v5] (.node [v587,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v548,v0,v1,v2,v3,v4,v5] (.node [v1343,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1344,v0,v1,v2,v3,v4,v5] (.node [v1345,v0,v1,v2,v3,v4,v5] (.node [v1346,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v277,v63,v0,v1,v2,v3,v4] (.node [v277,v271,v0,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v61,v0,v2,v3,v4,v181,v5] (.node [v1347,v0,v1,v2,v3,v4,v5] (.node [v277,v0,v1,v2,v3,v4,v12] (.node [v277,v0,v147,v2,v3,v4,v5] (.node [v277,v0,v136,v1,v2,v4,v5] (.node [v277,v0,v283,v2,v3,v4,v5] .nil .nil) .nil) (.node [v277,v0,v1,v2,v3,v4,v5] (.node [v277,v0,v1,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v1348,v0,v1,v2,v3,v4,v5] (.node [v277,v0,v2,v3,v4,v5,v219] (.node [v277,v0,v2,v3,v294,v4,v5] .nil .nil) .nil) (.node [v1349,v0,v1,v2,v3,v4,v5] (.node [v1350,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v271,v0,v1,v2,v3,v4,v5] (.node [v271,v0,v147,v1,v2,v3,v5] (.node [v271,v0,v136,v2,v3,v4,v5] (.node [v271,v63,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v271,v0,v1,v66,v2,v3,v4] (.node [v271,v0,v1,v100,v2,v3,v4] .nil .nil) .nil)) (.node [v271,v0,v2,v3,v4,v194,v5] (.node [v271,v0,v1,v2,v3,v4,v12] (.node [v271,v0,v1,v2,v3,v4,v109] .nil .nil) .nil) (.node [v61,v0,v1,v2,v3,v4,v5] (.node [v445,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v1351,v0,v1,v2,v3,v4,v5] (.node [v327,v0,v1,v66,v2,v3,v4] (.node [v610,v0,v1,v2,v3,v4,v5] (.node [v610,v63,v0,v1,v2,v3,v4] (.node [v61,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v327,v0,v619,v1,v2,v3,v4] (.node [v327,v63,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v327,v0,v1,v2,v3,v4,v12] (.node [v327,v0,v1,v2,v3,v4,v512] (.node [v327,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1352,v0,v1,v2,v3,v4,v5] (.node [v327,v0,v2,v3,v4,v5,v620] .nil .nil) .nil))) (.node [v282,v0,v2,v3,v4,v5,v219] (.node [v282,v0,v1,v66,v2,v3,v4] (.node [v282,v0,v283,v2,v3,v4,v5] (.node [v282,v63,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v282,v0,v1,v2,v3,v4,v12] (.node [v282,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v282,v1,v2,v3,v4,v118,v5] (.node [v282,v283,v2,v3,v4,v5] (.node [v282,v283,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1353,v0,v1,v2,v3,v4,v5] (.node [v1354,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v277,v0,v292,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v1355,v0,v1,v2,v3,v4,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v525,v0,v1,v2,v3,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v47,v102,v0,v1,v2,v3,v4] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v641,v0,v1,v2,v3,v4,v5] (.node [v107,v0,v147,v1,v2,v3,v4] (.node [v230,v0,v1,v2,v3,v4,v12] (.node [v1356,v0,v1,v2,v3,v4,v5] (.node [v90,v0,v2,v3,v4,v5,v184] (.node [v90,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v230,v0,v1,v2,v3,v4,v5] (.node [v1357,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v108,v0,v1,v2,v3,v4,v5] (.node [v617,v0,v1,v2,v3,v4,v5] (.node [v1358,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v108,v1,v2,v3,v4,v5] (.node [v108,v147,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v99,v0,v136,v1,v2,v3,v4] (.node [v634,v0,v1,v2,v3,v4,v5] (.node [v107,v0,v1,v2,v3,v4,v5] (.node [v107,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v1359,v0,v1,v2,v3,v4,v5] (.node [v1360,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v1361,v0,v1,v2,v3,v4,v5] (.node [v99,v0,v1,v2,v3,v4,v5] (.node [v99,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v641,v63,v0,v1,v2,v3,v4] (.node [v1362,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v1363,v0,v1,v2,v3,v4,v5] (.node [v284,v0,v1,v2,v3,v4,v12] (.node [v284,v0,v136,v1,v2,v4,v5] (.node [v284,v0,v275,v1,v2,v4,v5] (.node [v284,v63,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v284,v0,v1,v2,v3,v4,v5] (.node [v284,v0,v1,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v284,v1,v2,v3,v285,v4,v5] (.node [v284,v72,v1,v2,v3,v4,v5] (.node [v284,v0,v1,v2,v285,v4,v5] .nil .nil) .nil) (.node [v1364,v0,v1,v2,v3,v4,v5] (.node [v284,v1,v2,v285,v4,v5] .nil .nil) .nil))) (.node [v649,v0,v1,v2,v3,v4,v5] (.node [v1365,v0,v1,v2,v3,v4,v5] (.node [v1366,v0,v1,v2,v3,v4,v5] (.node [v647,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v650,v0,v1,v2,v3,v4,v5] (.node [v1367,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v652,v0,v1,v2,v3,v4,v5] (.node [v652,v63,v0,v1,v2,v3,v4] (.node [v1368,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v114,v0,v45,v1,v2,v3,v5] (.node [v114,v63,v0,v1,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v63,v0,v79,v1,v2,v3,v4] (.node [v116,v0,v1,v2,v3,v4] (.node [v114,v0,v1,v2,v3,v4,v12] (.node [v114,v0,v1,v66,v2,v3,v4] (.node [v114,v0,v147,v1,v2,v3,v5] (.node [v114,v0,v202,v1,v2,v3,v4] .nil .nil) .nil) (.node [v114,v0,v1,v2,v3,v4,v205] (.node [v114,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v114,v1,v2,v3,v4,v118,v5] (.node [v114,v0,v2,v3,v4,v21,v5] (.node [v114,v0,v1,v2,v3,v118,v5] .nil .nil) .nil) (.node [v424,v0,v1,v2,v3,v4,v5] (.node [v114,v1,v2,v3,v118,v5] .nil .nil) .nil))) (.node [v657,v0,v1,v2,v3,v4,v5] (.node [v1369,v0,v1,v2,v3,v4,v5] (.node [v444,v0,v1,v2,v3,v4,v5] (.node [v116,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v111,v0,v1,v2,v3,v4,v5] (.node [v1228,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v63,v63,v0,v1,v2,v3,v4] (.node [v660,v0,v1,v2,v3,v4,v5] (.node [v1370,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v63,v0,v72,v1,v2,v3,v4] (.node [v63,v0,v0,v1,v2,v3,v4] .nil .nil) .nil)))) (.node [v63,v0,v1,v132,v2,v3,v4] (.node [v63,v0,v304,v1,v2,v3,v4] (.node [v63,v0,v486,v1,v2,v3,v4] (.node [v63,v0,v275,v1,v2,v3,v4] (.node [v63,v0,v292,v1,v2,v3,v4] .nil .nil) .nil) (.node [v63,v0,v407,v1,v2,v3,v4] (.node [v63,v0,v45,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v63,v0,v136,v1,v2,v3,v4] (.node [v63,v0,v609,v1,v2,v3,v4] (.node [v63,v0,v283,v1,v2,v3,v4] .nil .nil) .nil) (.node [v63,v0,v619,v1,v2,v3,v4] (.node [v63,v0,v147,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v63,v0,v1,v2,v148,v3,v4] (.node [v63,v0,v1,v2,v583,v3,v4] (.node [v63,v0,v1,v66,v2,v3,v4] (.node [v63,v0,v1,v155,v2,v3,v4] .nil .nil) .nil) (.node [v63,v0,v1,v2,v293,v3,v4] (.node [v63,v0,v1,v2,v103,v3,v4] .nil .nil) .nil)) (.node [v63,v0,v1,v2,v3,v285,v4] (.node [v63,v0,v1,v2,v3,v642,v4] (.node [v63,v0,v1,v2,v510,v3,v4] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v472,v4] (.node [v63,v0,v1,v2,v3,v294,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v114,v0,v200,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v126,v0,v1,v2,v3,v4,v5] (.node [v63,v0,v1,v2,v3,v4,v12] (.node [v63,v0,v1,v2,v3,v4,v5] (.node [v63,v0,v1,v2,v3,v4,v194] (.node [v63,v0,v1,v2,v3,v4,v118] (.node [v63,v0,v1,v2,v3,v4,v112] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v4,v181] (.node [v63,v0,v1,v2,v3,v4,v157] .nil .nil) .nil)) (.node [v63,v0,v1,v2,v3,v4,v620] (.node [v63,v0,v1,v2,v3,v4,v189] (.node [v63,v0,v1,v2,v3,v4,v678] .nil .nil) .nil) (.node [v63,v0,v1,v2,v3,v4,v512] (.node [v63,v0,v1,v2,v3,v4,v562] .nil .nil) .nil))) (.node [v119,v0,v1,v2,v3,v4] (.node [v63,v1,v2,v3,v4,v5,v678] (.node [v63,v0,v1,v2,v3,v4,v184] (.node [v63,v0,v1,v2,v3,v4,v219] .nil .nil) .nil) (.node [v119,v0,v283,v1,v2,v3,v4] (.node [v63,v1,v2,v3,v4,v678] .nil .nil) .nil)) (.node [v286,v0,v1,v2,v3,v4,v5] (.node [v287,v0,v1,v2,v3,v4,v5] (.node [v119,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v126,v0,v1,v2,v3,v4] (.node [v288,v0,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v1371,v1,v2,v3,v4,v5] (.node [v124,v0,v1,v2,v3,v4,v12] (.node [v299,v0,v1,v2,v3,v4,v5] (.node [v289,v0,v1,v2,v3,v4,v5] (.node [v290,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v124,v0,v1,v2,v3,v4,v5] (.node [v124,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v89,v1,v2,v3,v4,v5,v184] (.node [v89,v1,v2,v3,v4,v5] (.node [v89,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1372,v1,v2,v3,v4,v5] (.node [v0,v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v302,v1,v2,v3,v4,v5] (.node [v0,v251,v1,v2,v3,v4,v5] (.node [v0,v663,v1,v2,v3,v4,v5] (.node [v0,v1373,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v303,v1,v2,v3,v4,v5] (.node [v0,v301,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v196,v1,v2,v3,v4,v5] (.node [v0,v196,v1,v2,v3,v4] (.node [v0,v196,v45,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v667,v1,v2,v3,v4,v5] (.node [v0,v409,v1,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v1374,v1,v2,v3,v4,v5] (.node [v0,v1375,v1,v2,v3,v4,v5] (.node [v0,v668,v1,v2,v3,v4,v5] (.node [v0,v199,v275,v1,v2,v3,v4] (.node [v0,v1376,v1,v2,v3,v4,v5] (.node [v0,v414,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v199,v1,v2,v3,v4,v5] (.node [v0,v199,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v484,v1,v2,v3,v4,v5] (.node [v0,v1377,v1,v2,v3,v4,v5] (.node [v0,v1378,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1379,v1,v2,v3,v4,v5] (.node [v0,v1380,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v669,v1,v2,v3,v4,v5] (.node [v0,v195,v72,v1,v2,v3,v4] (.node [v0,v1381,v1,v2,v3,v4,v5] (.node [v0,v1382,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v195,v1,v2,v3,v4,v5] (.node [v0,v195,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v531,v1,v2,v3,v4,v5] (.node [v0,v1383,v1,v2,v3,v4,v5] (.node [v0,v1384,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1385,v1,v2,v3,v4,v5] (.node [v0,v1386,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v751,v1,v66,v2,v3,v4] (.node [v0,v72,v1,v2,v3,v4,v216] (.node [v0,v1387,v1,v2,v3,v4,v5] (.node [v0,v534,v1,v2,v3,v4,v5] (.node [v0,v534,v1,v66,v2,v3,v4] .nil .nil) .nil) (.node [v0,v72,v1,v2,v3,v4,v5] (.node [v0,v72,v1,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v79,v1,v2,v3,v4,v5] (.node [v0,v79,v1,v2,v3,v4] (.node [v0,v72,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v0,v1388,v1,v2,v3,v4,v5] (.node [v0,v1389,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v292,v1,v293,v3,v4,v5] (.node [v0,v292,v1,v66,v2,v3,v4] (.node [v0,v292,v136,v2,v3,v4,v5] (.node [v0,v751,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v292,v1,v2,v3,v4,v12] (.node [v0,v292,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1390,v1,v2,v3,v4,v5] (.node [v0,v292,v293,v3,v4,v5] (.node [v0,v292,v2,v293,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1391,v1,v2,v3,v4,v5] (.node [v0,v1392,v1,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v1393,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v63,v0,v1,v2,v3,v4] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v304,v1,v2,v3,v4,v12] (.node [v0,v486,v1,v2,v3,v4,v5] (.node [v0,v1394,v1,v2,v3,v4,v5] (.node [v0,v760,v1,v2,v3,v4,v5] (.node [v0,v1395,v1,v2,v3,v4,v5] (.node [v0,v1396,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1397,v1,v2,v3,v4,v5] (.node [v0,v759,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v275,v1,v2,v3,v4,v5] (.node [v0,v275,v1,v66,v2,v3,v4] (.node [v0,v1398,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v275,v1,v2,v3,v4,v12] (.node [v0,v275,v1,v2,v3,v4,v207] .nil .nil) .nil))) (.node [v0,v45,v1,v2,v3,v4,v203] (.node [v0,v1399,v1,v2,v3,v4,v5] (.node [v0,v1400,v1,v2,v3,v4,v5] (.node [v0,v1401,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v45,v1,v2,v3,v4,v5] (.node [v0,v45,v1,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1402,v1,v2,v3,v4,v5] (.node [v0,v407,v1,v2,v3,v4,v5] (.node [v0,v45,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v0,v304,v1,v2,v3,v4,v5] (.node [v0,v304,v1,v66,v2,v3,v4] .nil .nil) .nil)))) (.node [v0,v97,v1,v2,v3,v4,v5] (.node [v0,v283,v1,v66,v2,v3,v4] (.node [v0,v224,v1,v2,v3,v4,v5] (.node [v0,v305,v1,v2,v3,v4,v5] (.node [v0,v306,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v283,v136,v2,v3,v4,v5] (.node [v0,v224,v1,v2,v3,v4,v12] .nil .nil) .nil)) (.node [v0,v283,v1,v2,v3,v4,v12] (.node [v0,v283,v1,v2,v3,v4,v218] (.node [v0,v283,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1403,v1,v2,v3,v4,v5] (.node [v0,v283,v2,v3,v4,v194,v5] .nil .nil) .nil))) (.node [v0,v609,v1,v2,v3,v4,v5] (.node [v0,v1404,v1,v2,v3,v4,v5] (.node [v0,v666,v1,v2,v3,v4,v5] (.node [v0,v1405,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v307,v1,v2,v3,v4,v5] (.node [v0,v671,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v202,v1,v2,v3,v4] (.node [v0,v200,v2,v3,v4,v5] (.node [v0,v200,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1406,v1,v2,v3,v4,v5] (.node [v0,v202,v1,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v209,v1,v2,v3,v4,v5] (.node [v0,v136,v1,v2,v294,v4,v5] (.node [v0,v136,v147,v2,v3,v4,v5] (.node [v0,v1407,v1,v2,v3,v4,v5] (.node [v0,v1408,v1,v2,v3,v4,v5] (.node [v0,v1409,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1410,v1,v2,v3,v4,v5] (.node [v0,v1411,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v136,v1,v2,v3,v4,v5] (.node [v0,v136,v1,v2,v148,v4,v5] (.node [v0,v136,v1,v66,v2,v3,v4] .nil .nil) .nil) (.node [v0,v136,v1,v2,v3,v4,v12] (.node [v0,v136,v1,v2,v3,v4,v113] .nil .nil) .nil))) (.node [v0,v1412,v1,v2,v3,v4,v5] (.node [v0,v136,v2,v3,v4,v5,v219] (.node [v0,v136,v2,v3,v294,v4,v5] (.node [v0,v136,v1,v2,v4,v5,v184] .nil .nil) .nil) (.node [v0,v1413,v1,v2,v3,v4,v5] (.node [v0,v136,v2,v294,v4,v5] .nil .nil) .nil)) (.node [v0,v1414,v1,v2,v3,v4,v5] (.node [v0,v501,v1,v2,v3,v4,v5] (.node [v0,v611,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1415,v1,v2,v3,v4,v5] (.node [v0,v1416,v1,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v404,v1,v2,v3,v4,v5] (.node [v0,v147,v1,v2,v3,v4,v110] (.node [v0,v1417,v1,v2,v3,v4,v5] (.node [v0,v1418,v1,v2,v3,v4,v5] (.node [v0,v209,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v147,v1,v2,v3,v4,v5] (.node [v0,v147,v1,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v147,v2,v3,v4,v194,v5] (.node [v0,v147,v1,v2,v3,v194,v5] (.node [v0,v147,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v0,v413,v1,v2,v3,v4,v5] (.node [v0,v147,v2,v3,v194,v5] .nil .nil) .nil))) (.node [v0,v1419,v1,v2,v3,v4,v5] (.node [v0,v1420,v1,v2,v3,v4,v5] (.node [v0,v1421,v1,v2,v3,v4,v5] (.node [v0,v447,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v612,v1,v2,v3,v4,v5] (.node [v0,v1221,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v10,v2,v3,v4,v5] (.node [v0,v10,v2,v3,v4,v181,v5] (.node [v0,v10,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v619,v1,v2,v3,v4,v5] (.node [v0,v619,v1,v66,v2,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v1422,v1,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v1423,v2,v3,v4,v5] (.node [v0,v799,v1,v2,v3,v4,v5] (.node [v0,v1424,v1,v2,v3,v4,v5] (.node [v0,v619,v2,v3,v4,v620] (.node [v0,v619,v2,v3,v4,v5,v620] (.node [v0,v619,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v0,v1425,v1,v2,v3,v4,v5] (.node [v0,v1426,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1427,v1,v2,v3,v4,v5] (.node [v0,v250,v1,v2,v3,v4,v5] (.node [v0,v1428,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v803,v1,v2,v3,v4,v5] (.node [v0,v261,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v1429,v2,v3,v4,v5] (.node [v0,v92,v2,v3,v4,v5] (.node [v0,v92,v1,v2,v3,v4,v5] (.node [v0,v799,v1,v2,v3,v4,v12] .nil .nil) .nil) (.node [v0,v1,v1,v2,v3,v4,v5] (.node [v0,v92,v2,v3,v4,v5,v184] .nil .nil) .nil)) (.node [v0,v1,v1430,v2,v3,v4,v5] (.node [v0,v1,v1431,v2,v3,v4,v5] (.node [v0,v1,v1432,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1433,v2,v3,v4,v5] (.node [v0,v1,v322,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v1,v1434,v2,v3,v4,v5] (.node [v0,v1,v423,v2,v3,v4,v5] (.node [v0,v1,v100,v2,v3,v4] (.node [v0,v1,v1435,v2,v3,v4,v5] (.node [v0,v1,v246,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1436,v2,v3,v4,v5] (.node [v0,v1,v100,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v491,v2,v3,v4,v5] (.node [v0,v1,v1437,v2,v3,v4,v5] (.node [v0,v1,v416,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1438,v2,v3,v4,v5] (.node [v0,v1,v1439,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v1440,v2,v3,v4,v5] (.node [v0,v1,v134,v2,v3,v4,v5] (.node [v0,v1,v1441,v2,v3,v4,v5] (.node [v0,v1,v210,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v825,v2,v3,v4,v5] (.node [v0,v1,v134,v2,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v1442,v2,v3,v4,v5] (.node [v0,v1,v1443,v2,v3,v4,v5] (.node [v0,v1,v828,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1444,v2,v3,v4,v5] (.node [v0,v1,v541,v2,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v155,v2,v3,v4,v87] (.node [v0,v1,v1445,v2,v3,v4,v5] (.node [v0,v1,v132,v2,v3,v4,v12] (.node [v0,v1,v841,v2,v3,v4,v5] (.node [v0,v1,v841,v66,v2,v3,v4] (.node [v0,v1,v1446,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v132,v2,v3,v4,v5] (.node [v0,v1,v132,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v132,v4,v5,v184] (.node [v0,v1,v132,v3,v4,v5,v184] (.node [v0,v1,v132,v2,v4,v5,v184] .nil .nil) .nil) (.node [v0,v1,v1447,v2,v3,v4,v5] (.node [v0,v1,v833,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v1448,v2,v3,v4,v5] (.node [v0,v1,v1449,v2,v3,v4,v5] (.node [v0,v1,v835,v2,v3,v4,v5] (.node [v0,v1,v1450,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1451,v2,v3,v4,v5] (.node [v0,v1,v1452,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v155,v66,v2,v3,v4] (.node [v0,v1,v834,v2,v3,v4,v5] (.node [v0,v1,v834,v66,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v155,v2,v3,v4,v5] (.node [v0,v1,v155,v2,v148,v3,v5] .nil .nil) .nil)))) (.node [v0,v1,v1453,v2,v3,v4,v5] (.node [v0,v1,v436,v2,v3,v4,v5] (.node [v0,v1,v155,v2,v4,v9,v5] (.node [v0,v1,v155,v2,v3,v157,v5] (.node [v0,v1,v155,v2,v3,v4,v12] .nil .nil) .nil) (.node [v0,v1,v155,v3,v157,v5] (.node [v0,v1,v155,v3,v4,v157,v5] .nil .nil) .nil)) (.node [v0,v1,v446,v2,v3,v4,v5] (.node [v0,v1,v152,v2,v3,v4,v5] (.node [v0,v1,v152,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v1454,v2,v3,v4,v5] (.node [v0,v1,v549,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v66,v2,v582,v3,v4] (.node [v0,v1,v159,v2,v3,v4,v5] (.node [v0,v1,v842,v2,v3,v4,v5] (.node [v0,v1,v916,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v66,v2,v2,v3,v4] (.node [v0,v1,v66,v66,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v66,v2,v293,v3,v4] (.node [v0,v1,v66,v2,v752,v3,v4] (.node [v0,v1,v66,v2,v103,v3,v4] .nil .nil) .nil) (.node [v0,v1,v66,v2,v510,v3,v4] (.node [v0,v1,v66,v2,v148,v3,v4] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v775,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v619,v1,v2,v3,v4,v620] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v757,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v341,v2,v3,v4,v5] (.node [v0,v1,v66,v2,v3,v4,v562] (.node [v0,v1,v66,v2,v3,v4,v150] (.node [v0,v1,v66,v2,v3,v4] (.node [v0,v1,v66,v2,v3,v472,v4] (.node [v0,v1,v66,v2,v3,v294,v4] .nil .nil) .nil) (.node [v0,v1,v66,v2,v3,v4,v194] (.node [v0,v1,v66,v2,v3,v4,v118] .nil .nil) .nil)) (.node [v0,v1,v66,v2,v3,v4,v5] (.node [v0,v1,v66,v2,v3,v4,v181] (.node [v0,v1,v66,v2,v3,v4,v157] .nil .nil) .nil) (.node [v0,v1,v66,v2,v3,v4,v620] (.node [v0,v1,v66,v2,v3,v4,v678] .nil .nil) .nil))) (.node [v0,v1,v66,v3,v4,v5,v562] (.node [v0,v1,v66,v2,v3,v4,v12] (.node [v0,v1,v66,v2,v3,v4,v512] (.node [v0,v1,v66,v2,v3,v4,v175] .nil .nil) .nil) (.node [v0,v1,v66,v2,v3,v4,v184] (.node [v0,v1,v66,v2,v3,v4,v219] .nil .nil) .nil)) (.node [v0,v1,v93,v2,v3,v4,v5] (.node [v0,v1,v93,v2,v3,v4] (.node [v0,v1,v66,v3,v4,v562] .nil .nil) .nil) (.node [v0,v1,v342,v2,v3,v4,v5] (.node [v0,v1,v340,v2,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v2,v3,v4,v5] (.node [v0,v1,v160,v2,v3,v4] (.node [v0,v1,v133,v2,v3,v4,v5] (.node [v0,v1,v133,v2,v3,v4] (.node [v0,v1,v354,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v346,v2,v3,v4,v5] (.node [v0,v1,v345,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v76,v2,v3,v4,v5] (.node [v0,v1,v160,v2,v3,v4,v12] (.node [v0,v1,v160,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v76,v3,v4,v5,v219] (.node [v0,v1,v76,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v349,v3,v4,v5] (.node [v0,v1,v2,v1455,v3,v4,v5] (.node [v0,v1,v2,v1456,v3,v4,v5] (.node [v0,v1,v2,v1457,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v252,v3,v4,v5] (.node [v0,v1,v2,v848,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v85,v3,v4] (.node [v0,v1,v2,v350,v3,v4,v5] (.node [v0,v1,v2,v351,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v426,v3,v4,v5] (.node [v0,v1,v2,v85,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v1458,v3,v4,v5] (.node [v0,v1,v2,v1459,v3,v4,v5] (.node [v0,v1,v2,v135,v3,v4,v5] (.node [v0,v1,v2,v1460,v3,v4,v5] (.node [v0,v1,v2,v432,v3,v4,v5] (.node [v0,v1,v2,v1461,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v135,v3,v4] (.node [v0,v1,v2,v1462,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1463,v3,v4,v5] (.node [v0,v1,v2,v1464,v3,v4,v5] (.node [v0,v1,v2,v849,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1465,v3,v4,v5] (.node [v0,v1,v2,v576,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v1466,v3,v4,v5] (.node [v0,v1,v2,v850,v3,v4,v5] (.node [v0,v1,v2,v214,v3,v4,v5] (.node [v0,v1,v2,v214,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v1214,v3,v4,v5] (.node [v0,v1,v2,v1467,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1468,v3,v4,v5] (.node [v0,v1,v2,v911,v3,v4,v5] (.node [v0,v1,v2,v1469,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1470,v3,v4,v5] (.node [v0,v1,v2,v1471,v3,v4,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v103,v3,v4,v12] (.node [v0,v1,v2,v213,v3,v4,v5] (.node [v0,v1,v2,v1472,v3,v4,v5] (.node [v0,v1,v2,v1473,v3,v4,v5] (.node [v0,v1,v2,v1474,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v213,v3,v4] (.node [v0,v1,v2,v213,v103,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v586,v3,v4,v5] (.node [v0,v1,v2,v583,v3,v4,v5] (.node [v0,v1,v2,v582,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v103,v3,v4,v5] (.node [v0,v1,v2,v588,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v122,v293,v3,v4] (.node [v0,v1,v2,v1475,v3,v4,v5] (.node [v0,v1,v2,v1476,v3,v4,v5] (.node [v0,v1,v2,v1477,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1478,v3,v4,v5] (.node [v0,v1,v2,v1479,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v752,v3,v4,v5] (.node [v0,v1,v2,v122,v3,v4,v5] (.node [v0,v1,v2,v122,v3,v4] .nil .nil) .nil) (.node [v0,v1,v2,v754,v3,v4,v5] (.node [v0,v1,v2,v851,v3,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v846,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v510,v4,v5,v512] (.node [v0,v1,v2,v449,v3,v4,v5] (.node [v0,v1,v2,v148,v3,v4,v12] (.node [v0,v1,v2,v1480,v3,v4,v5] (.node [v0,v1,v2,v293,v3,v4,v12] (.node [v0,v1,v2,v293,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v148,v3,v4,v67] (.node [v0,v1,v2,v148,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v148,v181,v5] (.node [v0,v1,v2,v148,v4,v181,v5] (.node [v0,v1,v2,v148,v3,v181,v5] .nil .nil) .nil) (.node [v0,v1,v2,v400,v3,v4,v5] (.node [v0,v1,v2,v433,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v17,v4,v194,v5] (.node [v0,v1,v2,v1481,v3,v4,v5] (.node [v0,v1,v2,v1482,v3,v4,v5] (.node [v0,v1,v2,v502,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v17,v3,v4,v5] (.node [v0,v1,v2,v1483,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v510,v3,v4,v5] (.node [v0,v1,v2,v1196,v3,v4,v5] (.node [v0,v1,v2,v17,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v510,v3,v4,v12] (.node [v0,v1,v2,v510,v3,v4,v512] .nil .nil) .nil)))) (.node [v0,v1,v2,v121,v3,v4,v5] (.node [v0,v1,v2,v1484,v3,v4,v5] (.node [v0,v1,v2,v1485,v3,v4,v5] (.node [v0,v1,v2,v1486,v3,v4,v5] (.node [v0,v1,v2,v510,v4,v512] .nil .nil) .nil) (.node [v0,v1,v2,v1487,v3,v4,v5] (.node [v0,v1,v2,v241,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v1488,v3,v4,v5] (.node [v0,v1,v2,v952,v3,v4,v5] (.node [v0,v1,v2,v238,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v950,v3,v4,v12] (.node [v0,v1,v2,v950,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1489,v4,v5] (.node [v0,v1,v2,v3,v3,v4,v5] (.node [v0,v1,v2,v121,v4,v5,v219] (.node [v0,v1,v2,v121,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1490,v4,v5] (.node [v0,v1,v2,v3,v1491,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1492,v4,v5] (.node [v0,v1,v2,v3,v267,v4,v5] (.node [v0,v1,v2,v3,v1493,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v325,v4,v5] (.node [v0,v1,v2,v3,v1494,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v208,v4,v5] (.node [v0,v1,v2,v3,v966,v4,v5] (.node [v0,v1,v2,v3,v1495,v4,v5] (.node [v0,v1,v2,v3,v1496,v4,v5] (.node [v0,v1,v2,v3,v65,v4,v5] (.node [v0,v1,v2,v3,v65,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v431,v4,v5] (.node [v0,v1,v2,v3,v437,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1497,v4,v5] (.node [v0,v1,v2,v3,v1498,v4,v5] (.node [v0,v1,v2,v3,v599,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1499,v4,v5] (.node [v0,v1,v2,v3,v140,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v1500,v4,v5] (.node [v0,v1,v2,v3,v1215,v4,v5] (.node [v0,v1,v2,v3,v1501,v4,v5] (.node [v0,v1,v2,v3,v1502,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v784,v4,v5] (.node [v0,v1,v2,v3,v1503,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v1504,v4,v5] (.node [v0,v1,v2,v3,v1505,v4,v5] (.node [v0,v1,v2,v3,v1506,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v208,v4] (.node [v0,v1,v2,v3,v208,v285,v4] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v1507,v4,v5] (.node [v0,v1,v2,v3,v285,v4,v12] (.node [v0,v1,v2,v3,v644,v4,v5] (.node [v0,v1,v2,v3,v642,v4,v5] (.node [v0,v1,v2,v3,v670,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v285,v4,v5] (.node [v0,v1,v2,v3,v643,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v783,v4,v5] (.node [v0,v1,v2,v3,v785,v4,v5] (.node [v0,v1,v2,v3,v137,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1508,v4,v5] (.node [v0,v1,v2,v3,v1509,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v472,v4,v12] (.node [v0,v1,v2,v3,v294,v4,v5] (.node [v0,v1,v2,v3,v786,v4,v5] (.node [v0,v1,v2,v3,v787,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v472,v4,v5] (.node [v0,v1,v2,v3,v294,v4,v12] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v982,v4,v5] (.node [v0,v1,v2,v3,v472,v12] (.node [v0,v1,v2,v3,v472,v5,v12] .nil .nil) .nil) (.node [v0,v1,v2,v3,v983,v4,v5] (.node [v0,v1,v2,v3,v226,v4,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v1510,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v753,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1511,v5] (.node [v0,v1,v2,v3,v4,v4,v12] (.node [v0,v1,v2,v3,v77,v5] (.node [v0,v1,v2,v3,v984,v4,v5] (.node [v0,v1,v2,v3,v986,v4,v5] (.node [v0,v1,v2,v3,v223,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v77,v4,v5] (.node [v0,v1,v2,v3,v987,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v88,v5] (.node [v0,v1,v2,v3,v88,v4,v5] (.node [v0,v1,v2,v3,v77,v5,v219] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v4,v5] (.node [v0,v1,v2,v3,v88,v5,v184] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v1165,v5] (.node [v0,v1,v2,v3,v4,v164] (.node [v0,v1,v2,v3,v4,v125,v5] (.node [v0,v1,v2,v3,v4,v125] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1166,v5] (.node [v0,v1,v2,v3,v4,v164,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1169,v5] (.node [v0,v1,v2,v3,v4,v1512,v5] (.node [v0,v1,v2,v3,v4,v496,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v453,v5] (.node [v0,v1,v2,v3,v4,v1513,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v1514,v5] (.node [v0,v1,v2,v3,v4,v603,v5] (.node [v0,v1,v2,v3,v4,v1515,v5] (.node [v0,v1,v2,v3,v4,v1516,v5] (.node [v0,v1,v2,v3,v4,v452,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v129,v5] (.node [v0,v1,v2,v3,v4,v1517,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1518,v5] (.node [v0,v1,v2,v3,v4,v1184,v5] (.node [v0,v1,v2,v3,v4,v1519,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1172,v5] (.node [v0,v1,v2,v3,v4,v454,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v112,v5] (.node [v0,v1,v2,v3,v4,v204,v5] (.node [v0,v1,v2,v3,v4,v204,v118] (.node [v0,v1,v2,v3,v4,v204] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v112] (.node [v0,v1,v2,v3,v4,v672,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v118,v12] (.node [v0,v1,v2,v3,v4,v118,v5] (.node [v0,v1,v2,v3,v4,v18,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v455,v5] (.node [v0,v1,v2,v3,v4,v1520,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v9,v5] (.node [v0,v1,v2,v3,v4,v83] (.node [v0,v1,v2,v3,v4,v1521,v5] (.node [v0,v1,v2,v3,v4,v1522,v5] (.node [v0,v1,v2,v3,v4,v1523,v5] (.node [v0,v1,v2,v3,v4,v1524,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1525,v5] (.node [v0,v1,v2,v3,v4,v185,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v194,v5] (.node [v0,v1,v2,v3,v4,v21,v5] (.node [v0,v1,v2,v3,v4,v451,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v161,v5] (.node [v0,v1,v2,v3,v4,v194,v12] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v11,v5] (.node [v0,v1,v2,v3,v4,v874,v5] (.node [v0,v1,v2,v3,v4,v83,v5] (.node [v0,v1,v2,v3,v4,v83,v157] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v150,v5] (.node [v0,v1,v2,v3,v4,v150] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v1526,v5] (.node [v0,v1,v2,v3,v4,v157,v12] (.node [v0,v1,v2,v3,v4,v157,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v457,v5] (.node [v0,v1,v2,v3,v4,v1527,v5] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1528] (.node [v0,v1,v2,v3,v4,v217,v219] (.node [v0,v1,v2,v3,v4,v1529,v5] (.node [v0,v1,v2,v3,v4,v181,v12] (.node [v0,v1,v2,v3,v4,v181,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v217,v5] (.node [v0,v1,v2,v3,v4,v217] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v94,v184] (.node [v0,v1,v2,v3,v4,v94,v5] (.node [v0,v1,v2,v3,v4,v94] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v5] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v64] (.node [v0,v1,v2,v3,v4,v5,v1530] (.node [v0,v1,v2,v3,v4,v5,v1531] (.node [v0,v1,v2,v3,v4,v5,v1532] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1533] (.node [v0,v1,v2,v3,v4,v5,v1534] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v212] (.node [v0,v1,v2,v3,v4,v5,v1535] (.node [v0,v1,v2,v3,v4,v5,v1536] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v86] (.node [v0,v1,v2,v3,v4,v5,v139] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1537,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1538] (.node [v0,v1,v2,v3,v4,v5,v207] (.node [v0,v1,v2,v3,v4,v5,v1539] (.node [v0,v1,v2,v3,v4,v5,v1540] (.node [v0,v1,v2,v3,v4,v5,v1541] (.node [v0,v1,v2,v3,v4,v5,v1542] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1543] (.node [v0,v1,v2,v3,v4,v5,v109] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v678] (.node [v0,v1,v2,v3,v4,v5,v708] (.node [v0,v1,v2,v3,v4,v5,v205] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1544] (.node [v0,v1,v2,v3,v4,v5,v216] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v620] (.node [v0,v1,v2,v3,v4,v5,v113] (.node [v0,v1,v2,v3,v4,v5,v218] (.node [v0,v1,v2,v3,v4,v5,v203] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v189] (.node [v0,v1,v2,v3,v4,v5,v110] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v854] (.node [v0,v1,v2,v3,v4,v5,v87] (.node [v0,v1,v2,v3,v4,v5,v1545] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1546] (.node [v0,v1,v2,v3,v4,v5,v562] .nil .nil) .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1547] (.node [v0,v1,v2,v3,v4,v5,v12] (.node [v0,v1,v2,v3,v4,v5,v512] (.node [v0,v1,v2,v3,v4,v5,v175] (.node [v0,v1,v2,v3,v4,v5,v67] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1548] (.node [v0,v1,v2,v3,v4,v5,v1549] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v219] (.node [v0,v1,v2,v3,v4,v5,v878] (.node [v0,v1,v2,v3,v4,v5,v700] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1550] (.node [v0,v1,v2,v3,v4,v5,v184] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v5,v1551] (.node [v0,v1,v2,v3,v4,v5,v1552] (.node [v0,v1,v2,v3,v4,v5,v1553] (.node [v0,v1,v2,v3,v4,v5,v1554] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1555] (.node [v0,v1,v2,v3,v4,v5,v1556] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v5,v951] (.node [v0,v1,v2,v3,v4,v5,v1557] (.node [v0,v1,v2,v3,v4,v5,v805] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1558] (.node [v0,v1,v2,v3,v4,v5,v1559] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v12,v219] (.node [v0,v1,v2,v3,v4,v113] (.node [v0,v1,v2,v3,v4,v205] (.node [v0,v1,v2,v3,v4,v86] (.node [v0,v1,v2,v3,v4,v139] (.node [v0,v1,v2,v3,v4,v212] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v109] (.node [v0,v1,v2,v3,v4,v95] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v207] (.node [v0,v1,v2,v3,v4,v216] (.node [v0,v1,v2,v3,v4,v678,v12] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v218] (.node [v0,v1,v2,v3,v4,v203] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v67] (.node [v0,v1,v2,v3,v4,v620,v12] (.node [v0,v1,v2,v3,v4,v620,v512] (.node [v0,v1,v2,v3,v4,v110] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v562,v12] (.node [v0,v1,v2,v3,v4,v87] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v12,v12] (.node [v0,v1,v2,v3,v4,v12] (.node [v0,v1,v2,v3,v4,v512,v12] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v12,v878] (.node [v0,v1,v2,v3,v4,v12,v700] .nil .nil) .nil)))) (.node [v0,v2,v3,v4,v194,v5,v219] (.node [v0,v1,v2,v4,v181,v5,v184] (.node [v0,v1,v2,v3,v4,v12,v951] (.node [v0,v1,v2,v3,v4,v12,v805] (.node [v0,v1,v2,v3,v4,v12,v184] .nil .nil) .nil) (.node [v0,v1,v2,v4,v9,v5] (.node [v0,v1,v2,v140,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v3,v4,v157,v5,v184] (.node [v0,v1,v3,v4,v11,v5] (.node [v0,v1,v148,v3,v4,v11,v5] .nil .nil) .nil) (.node [v0,v2,v3,v4,v21,v5] (.node [v0,v210,v2,v3,v4,v5] .nil .nil) .nil))) (.node [v283,v1,v2,v3,v4,v5,v219] (.node [v275,v1,v2,v3,v285,v4,v5] (.node [v72,v1,v2,v103,v3,v4,v5] (.node [v72,v275,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v304,v1,v2,v3,v4,v5,v678] (.node [v45,v1,v2,v3,v4,v118,v5] .nil .nil) .nil)) (.node [v147,v1,v2,v3,v4,v18,v5] (.node [v97,v1,v2,v3,v4,v5,v184] (.node [v97,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1,v2,v3,v4,v118,v5,v219] (.node [v1,v2,v3,v4,v18,v5] .nil .nil) .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v64] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v95] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v980,v4,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v66,v2,v3,v285,v4] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v90,v0,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v378,v0,v1,v2,v3,v4,v5] (.node [v270,v0,v1,v2,v3,v4,v5] (.node [v22,v0,v1,v2,v3,v4,v5] (.node [v326,v0,v1,v2,v3,v4,v5] (.node [v24,v0,v1,v2,v3,v4,v5] (.node [v24,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v22,v0,v1,v2,v3,v4] .nil .nil)) (.node [v381,v0,v1,v2,v3,v4,v5] (.node [v377,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v44,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v47,v0,v1,v2,v3,v4,v5] (.node [v272,v0,v1,v2,v3,v4,v5] (.node [v48,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v47,v0,v1,v2,v3,v4] .nil .nil)) (.node [v276,v0,v1,v2,v3,v4,v5] (.node [v274,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v273,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v102,v0,v1,v2,v3,v4,v5] (.node [v50,v0,v1,v2,v3,v4,v5] (.node [v73,v0,v1,v2,v3,v4,v5] (.node [v75,v0,v1,v2,v3,v4,v5] (.node [v278,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v280,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v279,v0,v1,v2,v3,v4,v5] (.node [v335,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v281,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v282,v0,v1,v2,v3,v4,v5] (.node [v271,v0,v1,v2,v3,v4,v5] (.node [v277,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v327,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v114,v0,v1,v2,v3,v4,v5] (.node [v284,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v63,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v510,v3,v4,v5] (.node [v0,v619,v1,v2,v3,v4,v5] (.node [v0,v304,v1,v2,v3,v4,v5] (.node [v0,v275,v1,v2,v3,v4,v5] (.node [v0,v292,v1,v2,v3,v4,v5] (.node [v0,v72,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v45,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v136,v1,v2,v3,v4,v5] (.node [v0,v283,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v147,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v66,v2,v3,v4,v5] (.node [v0,v1,v155,v2,v3,v4,v5] (.node [v0,v1,v132,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v66,v2,v3,v4] .nil .nil)) (.node [v0,v1,v2,v293,v3,v4,v5] (.node [v0,v1,v2,v103,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v148,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v678] (.node [v0,v1,v2,v3,v4,v118,v5] (.node [v0,v1,v2,v3,v294,v4,v5] (.node [v0,v1,v2,v3,v285,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v472,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v157,v5] (.node [v0,v1,v2,v3,v4,v194,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v181,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v12] (.node [v0,v1,v2,v3,v4,v5,v562] (.node [v0,v1,v2,v3,v4,v5,v620] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v512] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v184] (.node [v0,v1,v2,v3,v4,v5,v219] .nil .nil) (.node [v0,v1,v2,v3,v4,v12] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v63,v0,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [14, 11]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4007708672) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_123247

open PEqualNP.Outside.L_meta_123247 in
theorem PEqualNP.Outside.L_meta_123247 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 4007708672) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4007708672) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4007717024 * 2 ^ 32 + 4007708672) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

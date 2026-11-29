import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83535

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

abbrev W := BitVec 104
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 52 := ((x >>> 52) ^^^ x).setWidth 52
def cuts (ws : List W) : BitVec 52 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 52) ++ (0 : BitVec 52)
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

def differs (i : Fin 52) (w : W) : Prop :=
  w.getLsbD (52+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 52) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 52+i.val < 104 := by omega
  have hi' : i.val < 104 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 52) :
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
  change (cuts ws)[j] = (BitVec.allOnes 52)[j]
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
  · change reachable av (BitVec.allOnes 104 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 104)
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

private def bit (k : Fin 104) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 104) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 104) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#104)[k.val] = false; simp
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
    (row : ∀ j : Fin 104, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
    (width : ins.length = 6) (rejection : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z n ins.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0)) : n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ ins, holds ins.toFinset u := fun u hu =>
    .inr (.inr ⟨u,List.mem_toFinset.mpr hu,.inl rfl⟩)
  have evaluate (k : Fin 104) :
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
    (row : ∀ j : Fin 104, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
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

def v0 : W := 0x3fe03fe3fe3ff2b6036c2b61b6
def v1 : W := 0xcc7fc7fcc7e3f8c5b85b8c5a2d
def v2 : W := 0xf07ff8ff07fc77037687703743
def v3 : W := 0xff83ff1ff83f8d682db1d682d8
def v4 : W := 0xfffc001fffc00fdec000fdec00
def v5 : W := 0xffffffe000000fffdffe000000
def v6 : W := 0xff83ff03f81f8d680db0d680d8
def v7 : W := 0x3383c7e33823f71b785b71b62d
def v8 : W := 0xf80071f07fc78fca979703743
def v9 : W := 0x7c00fff83f8297f24fd682d8
def v10 : W := 0x3ffffffc000211ffefdec00
def v11 : W := 0x7fff0007ff82b6edb12b6ed8
def v12 : W := 0xffc07e0ffc3fa6b5b36a6b59b
def v13 : W := 0xf83f8e0f83c78ddb6878ddb43
def v14 : W := 0x3380381cc7e3f73a67a58c5a2d
def v15 : W := 0x3f83ff03f83f80200db0020090
def v16 : W := 0x3c003f03c01f8fc6cedcfc6d6e
def v17 : W := 0x33fc38e33fdc75ad95ea5ad8f5
def v18 : W := 0x3f803f03f83f80200120020090
def v19 : W := 0xffe3ffe3fe3ffffe0ffc2b61b6
def v20 : W := 0xf07ff8ff07fc77035686702502
def v21 : W := 0xcc7fc7fcc7e3f8c5985a8c4824
def v22 : W := 0xffffc71fffc00fdec810fdec00
def v23 : W := 0xff83ff03f83f8d680db05280d0
def v24 : W := 0xff83ff03f83f88600930020090
def v25 : W := 0xff83ff03f83f852005a0020090
def v26 : W := 0xff83ff03f83f8d680db0020090
def v27 : W := 0xff83ff1ff83f8d680db0d68090
def v28 : W := 0xff83ff03f83f8d680db0868098
def v29 : W := 0xffffc01fffc00fdecc90fdec00
def v30 : W := 0xc063c0fc06007fde2eddfde36e
def v31 : W := 0xc01c3ffc01fffd68c36cd68db6
def v32 : W := 0xfffff81fffc00fdec480fdec00
def v33 : W := 0xc01fc003fe3ffd49dc922b61b6
def v34 : W := 0xf39ff81f39dc0a73bb37a73b9b
def v35 : W := 0xcf9fc71cf9c385b575eb5b56f5
def v36 : W := 0x1f07fc70002001703743
def v37 : W := 0xf800700000008fc8978000000
def v38 : W := 0x1c01c000002001841a09
def v39 : W := 0x3fe3ff00000002b61b6
def v40 : W := 0xc01fc00000000d49dc92000000
def v41 : W := 0x3c70002001001343
def v42 : W := 0x23f000200100122d
def v43 : W := 0x3f800020010202d8
def v44 : W := 0x1c01c000002001501641
def v45 : W := 0x1c000000002001d48248
def v46 : W := 0x1cc7e3f00020018c5a2d
def v47 : W := 0xcc7fc7e0000008c5985a000000
def v48 : W := 0x1cc02380002001840208
def v49 : W := 0x1c07e070002001001201
def v50 : W := 0x338038000000073a47a4000000
def v51 : W := 0x1f003c00002001500240
def v52 : W := 0x1ffe3ff0002001ffe3fe
def v53 : W := 0x1ff83f80002001d682d8
def v54 : W := 0x7c00e000000297d24e000000
def v55 : W := 0xf07ff8e0000007035686000000
def v56 : W := 0x1fc7fff0002001fc7f6f
def v57 : W := 0xff83ff0000000d680db0000000
def v58 : W := 0x1ffffc70002001fdff43
def v59 : W := 0x1fffe3f0002001fdfe2d
def v60 : W := 0x1fffc000000000fdec00
def v61 : W := 0x3ffe0000000211ffe000000
def v62 : W := 0x1ffffff00020017b77f7
def v63 : W := 0x1fffff80002001ffeed8
def v64 : W := 0x3ffe0003ff02137ef0213f7
def v65 : W := 0x3f8e0000000011686000000
def v66 : W := 0x3c000000000011c92000000
def v67 : W := 0x1ffffff0002001f6b7db
def v68 : W := 0x1ffffff0002001dedafd
def v69 : W := 0x3fe0003ff020036c0201b6
def v70 : W := 0xc01c001c01c00d48c000d48c00
def v71 : W := 0x3c7e00023f001385b00122d
def v72 : W := 0x338000033800071a400071a400
def v73 : W := 0x3c7e000000001185a000000
def v74 : W := 0x3ff00000000200db0000000
def v75 : W := 0x3f8e0003c70013687001343
def v76 : W := 0xf800000f80008dc80008dc800
def v77 : W := 0x3ff00003f80202db10202d8
def v78 : W := 0x7c000007c00296c000296c00
def v79 : W := 0x3ffe0003ff0211ffe0201b6
def v80 : W := 0xffffffffffc00fffdffefdec00
def v81 : W := 0x7c00e006007297d24e296126
def v82 : W := 0xffffffe3fe3fffffdffe2b61b6
def v83 : W := 0x6000e006007296024c296126
def v84 : W := 0x3ffe0003ff0213dfb0212fd
def v85 : W := 0x3ffe0003ff0213b7f0213bf
def v86 : W := 0x3ffe0003ff0213fb70213db
def v87 : W := 0xc003c01c00000d482c91d48248
def v88 : W := 0x7c00e007c07297524e297527
def v89 : W := 0x7c00e007c072035206203503
def v90 : W := 0xf800700f80388680930868098
def v91 : W := 0x7c00e007c07085904a085825
def v92 : W := 0x33803803381c052805a05280d0
def v93 : W := 0x7c00fcc7e3f085b04b8c5a2d
def v94 : W := 0x7c00e007c07297924e297927
def v95 : W := 0x1ffffff0002001af7bbf
def v96 : W := 0x33803803381c02320324232192
def v97 : W := 0xc01fc01c01c00841b813841a09
def v98 : W := 0xf800700f80388ec89788ec8bc
def v99 : W := 0xc6007e0c623f0840048084024
def v100 : W := 0xfffffffffffffaf7bb7faf7bbf
def v101 : W := 0xc000700c00388c488588c482c
def v102 : W := 0x30003803001c07024684702542
def v103 : W := 0x7fffe0000002b7dffe000000
def v104 : W := 0xc00071cc7e3f8c4a8598c5a2d
def v105 : W := 0xf800700f80380b401680b40b4
def v106 : W := 0xc01fc01c01c005017483501641
def v107 : W := 0xc6007fcc7e3f08420498c5a2d
def v108 : W := 0x3000381f07fc77026685703743
def v109 : W := 0xf80071ff83f88682931d682d8
def v110 : W := 0xf800700f80388f489788f48bc
def v111 : W := 0xf83ffe0000008fd9ffe000000
def v112 : W := 0x306038ff07fc72022205703743
def v113 : W := 0x306038e3063c72020204202102
def v114 : W := 0xfffffffffffff7b777ef7b77f7
def v115 : W := 0x3f803f1ff83f80202121d682d8
def v116 : W := 0x3383ffe00000073b5ffe000000
def v117 : W := 0x33803803381c073247a47325d2
def v118 : W := 0x33803803381c072a47a472a5d2
def v119 : W := 0x3380381ff83f852825a1d682d8
def v120 : W := 0xffe3fffffe3ffffe2ffdffe3fe
def v121 : W := 0x3fe00003fe0002960000296000
def v122 : W := 0xfffc3ffffffffffec36cffedb6
def v123 : W := 0x3f83ff03f83f80202db10202d8
def v124 : W := 0x3f803fe3f83ff020036c0201b6
def v125 : W := 0x3fe03fe3fe3ff0a401680a40b4
def v126 : W := 0x3fe03fe0000002b6036c000000
def v127 : W := 0xc07fc0fc07e070013003001201
def v128 : W := 0xfc7fffffc7ffffc7fedffc7f6f
def v129 : W := 0xc01fc000000005015482000000
def v130 : W := 0x3fe3ffe0000002b71ffe000000
def v131 : W := 0x3fe03ffffffff2b6236d7b77f7
def v132 : W := 0x3fe03ffffe3ff2b6236dffe3fe
def v133 : W := 0x3fe03ffffffff2b6236daf7bbf
def v134 : W := 0xc003c00000000d480c90000000
def v135 : W := 0x3fe3ffe3fe3ff2b71ffe2b61b6
def v136 : W := 0xc01fffe000000d69dffe000000
def v137 : W := 0xc01fc000000008419812000000
def v138 : W := 0xc01fc01c01c00d49dc92d48c00
def v139 : W := 0xc07fc0e000000fdfdede000000
def v140 : W := 0xc07fc0e0000000011002000000
def v141 : W := 0xcc03c71cc02388402811840208
def v142 : W := 0xfffffffffffffdedbdfbdedafd
def v143 : W := 0xc07ff8fc07fc70013687001343
def v144 : W := 0xc07fc7fc07e3f001385b00122d
def v145 : W := 0xcc03c700000008400810000000
def v146 : W := 0xcc7c001cc7e3f8c4a0018c5a2d
def v147 : W := 0xcc7c001cc7c008c480008c4800
def v148 : W := 0xffffc7ffffe3ffdff85bfdfe2d
def v149 : W := 0xcc7fc7e000000dcddcda000000
def v150 : W := 0xcc7fc7e000000ad7da5e000000
def v151 : W := 0xfffffffcc7e3ffffffff8c5a2d
def v152 : W := 0xcc7fc7e0c00388c5985a8c482c
def v153 : W := 0xcc7fc7e007c078c5985a085825
def v154 : W := 0x3fe03fe3fe3ff2220324222192
def v155 : W := 0x7c00ff07fc72037207703743
def v156 : W := 0xffffffff07fc7fffffff703743
def v157 : W := 0xcffc001cffc008dc80008dc800
def v158 : W := 0xcc7fffe0000008e59ffe000000
def v159 : W := 0xcc7fc7fcc7e3f085304b085225
def v160 : W := 0xcc7fc7fcc7c008c5985a8c4800
def v161 : W := 0xcc7fc7fcc7e3f8413813841209
def v162 : W := 0xcf9fc70000000dfdddfa000000
def v163 : W := 0xcf9c001cf9c00ddcc000ddcc00
def v164 : W := 0xf07c001f07c007024000702400
def v165 : W := 0xfffff8fffffc7fdff687fdff43
def v166 : W := 0xf003f800000005000480000000
def v167 : W := 0xcfffc7e0000008fd997a000000
def v168 : W := 0xf003f81f003c05002481500240
def v169 : W := 0xffffffffffffff6b7fb7f6b7db
def v170 : W := 0xf07c001f07fc77026001703743
def v171 : W := 0xf07ff8ff07fc72033207203303
def v172 : W := 0xf07ff8e3001c07035686702542
def v173 : W := 0xf07ff8e000000f4bde96000000
def v174 : W := 0xf07ff8e000000797d6ce000000
def v175 : W := 0xf07ff8e007c077035686203503
def v176 : W := 0xf07ff8ff07c007035686702400
def v177 : W := 0xf07ff8e3063c77035686202102
def v178 : W := 0xf39c001f39c00f5ac000f5ac00
def v179 : W := 0xf07fffe0000007235ffe000000
def v180 : W := 0xf07ff8ff07fc75013483501241
def v181 : W := 0xf3fc001f3fc0071a400071a400
def v182 : W := 0xf39ff80000000f7bdfb6000000
def v183 : W := 0xff83ff1ff8000d680db0d48000
def v184 : W := 0xff83ff0000000f7a4fb4000000
def v185 : W := 0xff80001ff8000d480000d48000
def v186 : W := 0xffffff1fffff8ffeedb1ffeed8
def v187 : W := 0xfc7fffe000000fc7dede000000
def v188 : W := 0xff80001ff83f8d482001d682d8
def v189 : W := 0xff83ff0000000dfc8df8000000
def v190 : W := 0xfffffffff83f8fffffffd682d8
def v191 : W := 0xff83ff03381c0d680db05280d0
def v192 : W := 0xff83ff00f8038d680db0868098
def v193 : W := 0xff9c001ff9c00d48c000d48c00
def v194 : W := 0xff83ff1ff83f88602931860298
def v195 : W := 0xff83ff1ff83f852025a15202d0
def v196 : W := 0xff83ffe000000d691ffe000000
def v197 : W := 0xffe3ffe000000ffe0ffc000000
def v198 : W := 0xff9fff0000000d69ddb2000000
def v199 : W := 0xfffc001fffc00ad68000ad6800
def v200 : W := 0xfffc001fffc007964000796400
def v201 : W := 0xfffc000000000fdec000000000
def v202 : W := 0xfffc001fffc00f4a4000f4a400
def v203 : W := 0xfffc001fffc00dcc8000dcc800
def v204 : W := 0xf3fff8e00000073b57a6000000
def v205 : W := 0xffffffe000000f6b5fb6000000
def v206 : W := 0xfffff8e000000fdfd686000000
def v207 : W := 0xffffc01fffc00fdfdc92fdec00
def v208 : W := 0xfffc001fffff8fdee001ffeed8
def v209 : W := 0xfffc001ffffc7fdee001fdff43
def v210 : W := 0xffffc00000000fdfdc92000000
def v211 : W := 0xffffc7ffffc00fdfd85afdec00
def v212 : W := 0xffffc7e000000fdfd85a000000
def v213 : W := 0xffffffe0000007b757ee000000
def v214 : W := 0xffffff0000000ffecdb0000000
def v215 : W := 0xfffff8ffffc00fdfd686fdec00
def v216 : W := 0xffffff1fffc00ffecdb0fdec00
def v217 : W := 0xffffffe000000ded9dfa000000
def v218 : W := 0xffffffe000000af79b7e000000
def v219 : W := 0xffffffe0c0038fffdffe8c482c
def v220 : W := 0xffffffe007c00fffdffe296c00
def v221 : W := 0xffffffe0003fffffdffe0201b6
def v222 : W := 0xffffffe006007fffdffe296126
def v223 : W := 0xffffffe007c07fffdffe203503
def v224 : W := 0xffffffe007c07fffdffe085825
def v225 : W := 0xffffffe0f8038fffdffe0b40b4
def v226 : W := 0xffffffe0f8000fffdffe8dc800
def v227 : W := 0xffffffe0c623ffffdffe084024
def v228 : W := 0xffffffe3001c0fffdffe702542
def v229 : W := 0xffffffe0f8038fffdffe868098
def v230 : W := 0xffffffffffffffffdffeffedb6
def v231 : W := 0xffffffe3fe3ffaf79b7e2b61b6
def v232 : W := 0xffffffe3f83f8fffdffe020090
def v233 : W := 0xffffffe3381c0fffdffe232192
def v234 : W := 0xffffffe338000fffdffe71a400
def v235 : W := 0xffffffe3381c0fffdffe5280d0
def v236 : W := 0xffffffe3fe3ff7b757ee2b61b6
def v237 : W := 0xffffffe3fe000fffdffe296000
def v238 : W := 0xffffffff07c00fffdffe702400
def v239 : W := 0xfffffffc01c00fffdffed48c00
def v240 : W := 0xfffffffcc7c00fffdffe8c4800
def v241 : W := 0xfffffffff8000fffdffed48000
def v242 : W := 0xf3fff8ff3ffc771b768771b743
def v243 : W := 0xfffc381fffdc0fdec684fded42
def v244 : W := 0xfffc071fffc38fdec858fdec2c
def v245 : W := 0xfffc00ffffc07fdec24cfded26
def v246 : W := 0xfffc07ffffe3ffdec048fdec24
def v247 : W := 0xff9fff1ff9ff8d68edb1d68ed8
def v248 : W := 0xfffc38fffffc7fdec204fded02
def v249 : W := 0x3ffc3fe3fffff2b6c36c2b6db6
def v250 : W := 0xcfffc7fcffe3f8ddb85b8dda2d
def v251 : W := 0xc01fc01c01c00d49bc93d49a49
def v252 : W := 0xc01fc01c01c00d497c93d49649
def v253 : W := 0xffffffe3063c7fffdffe202102
def v254 : W := 0xfffc001fffe3ffdee001fdfe2d
def v255 : W := 0xcc7fc7e0c623f8c5985a084024

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 104, Nat.testBit (3938510976 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_3 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4 : BinaryTree (List W) := (.node [v0,v1,v2,v6,v4] (.node [v7,v0,v2,v3,v5] (.node [v8,v0,v1,v3,v4] (.node [v9,v0,v1,v2,v4] (.node [v10,v0,v1,v2,v3] .nil .nil) (.node [v11,v0,v1,v2,v5] .nil .nil)) (.node [v12,v0,v1,v4,v5] (.node [v13,v0,v1,v3,v5] .nil .nil) (.node [v14,v0,v2,v3,v4] .nil .nil))) (.node [v15,v0,v1,v2,v4] (.node [v16,v0,v3,v4,v5] (.node [v17,v0,v2,v4,v5] .nil .nil) (.node [v18,v1,v2,v19,v4] .nil .nil)) (.node [v0,v1,v20,v3,v4] (.node [v0,v21,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v22] (.node [v0,v1,v2,v23,v4] (.node [v0,v1,v2,v24,v4] (.node [v0,v1,v2,v25,v4] .nil .nil) (.node [v0,v1,v2,v26,v4] .nil .nil)) (.node [v0,v1,v2,v27,v4] (.node [v0,v1,v2,v28,v4] .nil .nil) (.node [v0,v1,v2,v3,v29] .nil .nil))) (.node [v30,v1,v2,v4,v5] (.node [v31,v1,v2,v3,v5] (.node [v0,v1,v2,v3,v32] .nil .nil) (.node [v33,v1,v2,v3,v4] .nil .nil)) (.node [v2,v34,v3,v4,v5] (.node [v1,v35,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lll : BinaryTree (List W) := (.node [v36,v37,v0,v1,v3,v4] (.node [v38,v0,v1,v2,v3,v4] (.node [v39,v40,v1,v2,v3,v4] (.node [v41,v0,v1,v2,v3,v4] (.node [v42,v0,v1,v2,v3,v4] .nil .nil) (.node [v43,v0,v1,v2,v3,v4] .nil .nil)) (.node [v44,v0,v1,v2,v3,v4] (.node [v45,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v46,v0,v47,v2,v3,v4] (.node [v48,v0,v1,v2,v3,v4] (.node [v49,v0,v1,v2,v3,v4] .nil .nil) (.node [v46,v50,v0,v2,v3,v4] .nil .nil)) (.node [v51,v0,v1,v2,v3,v4] (.node [v46,v0,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v52,v0,v1,v2,v3,v4] (.node [v53,v54,v0,v1,v2,v4] (.node [v36,v0,v1,v2,v3,v4] (.node [v36,v0,v1,v55,v3,v4] .nil .nil) (.node [v56,v0,v1,v2,v3,v4] .nil .nil)) (.node [v53,v0,v1,v2,v3,v4] (.node [v53,v0,v1,v2,v57,v4] .nil .nil) .nil)) (.node [v58,v0,v1,v2,v3,v4] (.node [v59,v0,v1,v2,v3,v4] (.node [v60,v61,v0,v1,v2,v3] .nil .nil) .nil) (.node [v62,v0,v1,v2,v3,v4] (.node [v63,v0,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by decide +kernel
def tree_5llr : BinaryTree (List W) := (.node [v64,v0,v1,v2,v3,v5] (.node [v65,v0,v1,v2,v3,v4] (.node [v66,v0,v1,v2,v3,v4] (.node [v67,v0,v1,v2,v3,v4] (.node [v68,v0,v1,v2,v3,v4] .nil .nil) (.node [v69,v70,v1,v2,v3,v5] .nil .nil)) (.node [v71,v72,v0,v2,v3,v5] (.node [v73,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v61,v0,v1,v2,v3,v4] (.node [v74,v0,v1,v2,v3,v4] (.node [v75,v76,v0,v1,v3,v5] .nil .nil) (.node [v77,v78,v0,v1,v2,v5] .nil .nil)) (.node [v79,v0,v1,v2,v3,v4] (.node [v61,v0,v1,v2,v3,v80] .nil .nil) .nil))) (.node [v81,v0,v1,v2,v4,v82] (.node [v83,v0,v1,v2,v57,v4] (.node [v84,v0,v1,v2,v3,v5] (.node [v85,v0,v1,v2,v3,v5] .nil .nil) (.node [v86,v0,v1,v2,v3,v5] .nil .nil)) (.node [v81,v0,v1,v2,v4,v5] (.node [v83,v87,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v88,v0,v1,v2,v4,v5] (.node [v89,v90,v0,v1,v4,v5] (.node [v91,v92,v0,v2,v4,v5] .nil .nil) .nil) (.node [v93,v0,v1,v2,v3,v4] (.node [v94,v0,v1,v2,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v95,v0,v1,v2,v3,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := (.node [v96,v97,v2,v3,v4,v5] (.node [v98,v0,v1,v3,v4,v5] (.node [v99,v2,v3,v4,v5,v100] (.node [v101,v102,v0,v3,v4,v5] (.node [v103,v0,v1,v2,v3,v4] .nil .nil) (.node [v104,v0,v1,v2,v3,v4] .nil .nil)) (.node [v105,v106,v1,v3,v4,v5] (.node [v107,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v108,v0,v1,v2,v3,v4] (.node [v109,v0,v1,v2,v3,v4] (.node [v110,v0,v1,v3,v4,v5] .nil .nil) (.node [v111,v0,v1,v2,v3,v4] .nil .nil)) (.node [v112,v0,v1,v2,v3,v4] (.node [v113,v1,v3,v4,v5,v114] .nil .nil) .nil))) (.node [v115,v0,v1,v2,v3,v4] (.node [v116,v0,v1,v2,v3,v4] (.node [v117,v0,v2,v3,v4,v5] (.node [v118,v0,v2,v3,v4,v5] .nil .nil) (.node [v119,v0,v1,v2,v3,v4] .nil .nil)) (.node [v18,v1,v2,v120,v4,v5] (.node [v18,v0,v1,v2,v57,v4] .nil .nil) .nil)) (.node [v121,v1,v2,v3,v122,v5] (.node [v123,v0,v1,v2,v4,v5] (.node [v124,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v125,v1,v2,v3,v4,v5] (.node [v126,v1,v2,v3,v4,v82] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by decide +kernel
def tree_5lrr : BinaryTree (List W) := (.node [v0,v127,v128,v3,v4,v5] (.node [v0,v129,v1,v2,v3,v4] (.node [v0,v130,v1,v2,v3,v4] (.node [v0,v131,v1,v2,v3,v4] (.node [v0,v132,v1,v2,v3,v4] .nil .nil) (.node [v0,v133,v1,v2,v3,v4] .nil .nil)) (.node [v0,v134,v1,v2,v3,v4] (.node [v0,v135,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v136,v1,v2,v3,v4] (.node [v0,v40,v1,v2,v3,v4] (.node [v0,v137,v1,v2,v3,v4] .nil .nil) (.node [v0,v138,v1,v2,v3,v4] .nil .nil)) (.node [v0,v139,v1,v2,v3,v4] (.node [v0,v140,v1,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v47,v1,v2,v3,v4] (.node [v0,v141,v2,v4,v5,v142] (.node [v0,v143,v1,v3,v4,v5] (.node [v0,v144,v2,v3,v4,v5] .nil .nil) (.node [v0,v145,v1,v2,v3,v4] .nil .nil)) (.node [v0,v146,v1,v2,v3,v4] (.node [v0,v147,v2,v3,v148,v5] .nil .nil) .nil)) (.node [v0,v149,v1,v2,v3,v4] (.node [v0,v150,v1,v2,v3,v4] (.node [v0,v47,v2,v3,v4,v151] .nil .nil) .nil) (.node [v0,v152,v1,v2,v3,v4] (.node [v0,v153,v1,v2,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v154,v1,v2,v3,v4,v5] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v155,v0,v1,v2,v3,v4] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := (.node [v0,v1,v55,v3,v4,v156] (.node [v0,v1,v157,v2,v3,v5] (.node [v0,v1,v158,v2,v3,v4] (.node [v0,v159,v2,v3,v4,v5] (.node [v0,v160,v1,v2,v3,v4] .nil .nil) (.node [v0,v161,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v162,v2,v3,v4] (.node [v0,v1,v163,v2,v3,v5] .nil .nil) .nil)) (.node [v0,v1,v164,v3,v165,v5] (.node [v0,v1,v166,v2,v3,v4] (.node [v0,v1,v167,v2,v3,v4] .nil .nil) (.node [v0,v1,v168,v4,v5,v169] .nil .nil)) (.node [v0,v1,v55,v2,v3,v4] (.node [v0,v1,v170,v2,v3,v4] .nil .nil) .nil))) (.node [v0,v1,v171,v3,v4,v5] (.node [v0,v1,v172,v2,v3,v4] (.node [v0,v1,v173,v2,v3,v4] (.node [v0,v1,v174,v2,v3,v4] .nil .nil) (.node [v0,v1,v175,v2,v3,v4] .nil .nil)) (.node [v0,v1,v176,v2,v3,v4] (.node [v0,v1,v177,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v178,v3,v5] (.node [v0,v1,v2,v179,v3,v4] (.node [v0,v1,v180,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v181,v3,v5] (.node [v0,v1,v2,v182,v3,v4] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by decide +kernel
def tree_5rlr : BinaryTree (List W) := (.node [v0,v1,v2,v183,v3,v4] (.node [v0,v1,v2,v184,v3,v4] (.node [v0,v1,v2,v57,v3,v4] (.node [v0,v1,v2,v185,v186,v5] (.node [v0,v1,v2,v187,v3,v4] .nil .nil) (.node [v0,v1,v2,v188,v3,v4] .nil .nil)) (.node [v0,v1,v2,v189,v3,v4] (.node [v0,v1,v2,v57,v4,v190] .nil .nil) .nil)) (.node [v0,v1,v2,v26,v4] (.node [v0,v1,v2,v191,v3,v4] (.node [v0,v1,v2,v192,v3,v4] .nil .nil) (.node [v0,v1,v2,v26,v3,v4] .nil .nil)) (.node [v0,v1,v2,v26,v4,v82] (.node [v0,v1,v2,v26,v4,v5] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v19,v4] (.node [v0,v1,v2,v3,v193,v5] (.node [v0,v1,v2,v194,v4,v5] (.node [v0,v1,v2,v195,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v196,v4] .nil .nil)) (.node [v0,v1,v2,v3,v197,v4] (.node [v0,v1,v2,v3,v198,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v199,v5] (.node [v0,v1,v2,v3,v200,v5] (.node [v0,v1,v2,v3,v201,v80] .nil .nil) .nil) (.node [v0,v1,v2,v3,v202,v5] (.node [v0,v1,v2,v3,v203,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v1,v2,v204,v3,v4] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v205] (.node [v0,v1,v2,v3,v4,v206] (.node [v0,v1,v2,v3,v4,v207] (.node [v0,v1,v2,v3,v4,v208] (.node [v0,v1,v2,v3,v4,v209] .nil .nil) (.node [v0,v1,v2,v3,v4,v210] .nil .nil)) (.node [v0,v1,v2,v3,v4,v211] (.node [v0,v1,v2,v3,v4,v212] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v213] (.node [v0,v1,v2,v3,v4,v214] (.node [v0,v1,v2,v3,v4,v215] .nil .nil) (.node [v0,v1,v2,v3,v4,v216] .nil .nil)) (.node [v0,v1,v2,v3,v4,v217] (.node [v0,v1,v2,v3,v4,v218] .nil .nil) .nil))) (.node [v0,v1,v2,v3,v4,v219] (.node [v0,v1,v2,v3,v4,v220] (.node [v0,v1,v2,v3,v4,v221] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v222] .nil .nil)) (.node [v0,v1,v2,v3,v4,v223] (.node [v0,v1,v2,v3,v4,v224] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v225] (.node [v0,v1,v2,v3,v4,v226] (.node [v0,v1,v2,v3,v4,v227] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v228] (.node [v0,v1,v2,v3,v4,v229] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by decide +kernel
def tree_5rrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v230] (.node [v0,v1,v2,v3,v4,v231] (.node [v0,v1,v2,v3,v4,v232] (.node [v0,v1,v2,v3,v4,v233] (.node [v0,v1,v2,v3,v4,v234] .nil .nil) (.node [v0,v1,v2,v3,v4,v235] .nil .nil)) (.node [v0,v1,v2,v3,v4,v236] (.node [v0,v1,v2,v3,v4,v237] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v238] (.node [v0,v1,v2,v3,v4,v239] (.node [v0,v1,v2,v3,v4,v82] .nil .nil) (.node [v0,v1,v2,v3,v4,v240] .nil .nil)) (.node [v0,v1,v2,v3,v4,v80] (.node [v0,v1,v2,v3,v4,v241] .nil .nil) .nil))) (.node [v0,v1,v242,v3,v4,v5] (.node [v0,v1,v2,v3,v243,v5] (.node [v0,v1,v2,v3,v244,v5] (.node [v0,v1,v2,v3,v245,v5] .nil .nil) (.node [v0,v1,v2,v3,v246,v5] .nil .nil)) (.node [v0,v1,v2,v247,v4,v5] (.node [v0,v1,v2,v3,v248,v5] .nil .nil) .nil)) (.node [v40,v1,v2,v3,v4,v82] (.node [v249,v1,v2,v3,v4,v5] (.node [v0,v250,v2,v3,v4,v5] .nil .nil) .nil) (.node [v251,v1,v2,v3,v4,v5] (.node [v252,v1,v2,v3,v4,v5] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v253] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v254] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v0,v255,v1,v2,v3,v4] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6l : BinaryTree (List W) := (.node [v91,v0,v1,v2,v3,v4,v5] (.node [v69,v0,v1,v2,v3,v4,v5] (.node [v36,v0,v1,v2,v3,v4,v5] (.node [v46,v0,v1,v2,v3,v4,v5] (.node [v46,v0,v1,v2,v3,v4] (.node [v39,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v36,v0,v1,v2,v3,v4] .nil .nil)) (.node [v53,v0,v1,v2,v3,v4,v5] (.node [v53,v0,v1,v2,v3,v4] .nil .nil) (.node [v60,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v61,v0,v1,v2,v3,v4,v5] (.node [v77,v0,v1,v2,v3,v4,v5] (.node [v75,v0,v1,v2,v3,v4,v5] (.node [v71,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v61,v0,v1,v2,v3,v4] .nil .nil)) (.node [v78,v0,v1,v2,v3,v4,v5] (.node [v83,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v54,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v113,v0,v1,v2,v3,v4,v5] (.node [v37,v0,v1,v2,v3,v4,v5] (.node [v99,v0,v1,v2,v3,v4,v5] (.node [v101,v0,v1,v2,v3,v4,v5] (.node [v89,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v76,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v90,v0,v1,v2,v3,v4,v5] (.node [v105,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v102,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v18,v0,v1,v2,v3,v4,v5] (.node [v96,v0,v1,v2,v3,v4,v5] (.node [v50,v0,v1,v2,v3,v4,v5] (.node [v72,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v92,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v126,v0,v1,v2,v3,v4,v5] (.node [v121,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v87,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by decide +kernel
def tree_6r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v120,v4,v5] (.node [v0,v47,v1,v2,v3,v4,v5] (.node [v0,v127,v1,v2,v3,v4,v5] (.node [v0,v106,v1,v2,v3,v4,v5] (.node [v0,v40,v1,v2,v3,v4,v5] (.node [v0,v40,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v97,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v147,v1,v2,v3,v4,v5] (.node [v0,v141,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v47,v1,v2,v3,v4] .nil .nil))) (.node [v0,v1,v2,v128,v3,v4,v5] (.node [v0,v1,v55,v2,v3,v4] (.node [v0,v1,v164,v2,v3,v4,v5] (.node [v0,v1,v168,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v55,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v57,v3,v4] (.node [v0,v1,v2,v185,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v57,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v190] (.node [v0,v1,v2,v3,v4,v186,v5] (.node [v0,v1,v2,v3,v4,v148,v5] (.node [v0,v1,v2,v3,v4,v122,v5] (.node [v0,v1,v2,v3,v201,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v165,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v151] (.node [v0,v1,v2,v3,v4,v5,v82] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v156] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v142] (.node [v0,v1,v2,v3,v4,v5,v114] (.node [v0,v1,v2,v3,v4,v5,v80] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v100] .nil .nil)) (.node [v0,v1,v2,v3,v4,v82] (.node [v0,v1,v2,v3,v4,v5,v169] .nil .nil) (.node [v0,v1,v2,v3,v4,v80] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by decide +kernel
def tree_6 : BinaryTree (List W) := .node [v0,v70,v1,v2,v3,v4,v5] tree_6l tree_6r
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
def gates6 : List Gate := [⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [8, 13]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 9 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3938510976 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 14, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_83535

open PEqualNP.Outside.L_meta_83535 in
theorem PEqualNP.Outside.L_meta_83535 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3938510976 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3938510976 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3938510976 * 2 ^ 32 + 3938494592) 9 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩

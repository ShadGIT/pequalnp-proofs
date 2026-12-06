import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61171

namespace K61171

theorem graph_injective {R U V : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    {f g : U →ₗ[R] V} (h : f.graph = g.graph) : f = g := by
  ext u
  have hm : (u, f u) ∈ f.graph := (f.mem_graph_iff _).2 rfl
  rw [h] at hm
  exact (g.mem_graph_iff _).1 hm

theorem exists_graph {R U V : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (S : Submodule R (U × V))
    (h : Function.Bijective ((LinearMap.fst R U V).comp S.subtype)) :
    ∃ f : U →ₗ[R] V, f.graph = S := by
  classical
  let e : S ≃ₗ[R] U :=
    LinearEquiv.ofBijective ((LinearMap.fst R U V).comp S.subtype) h
  let f : U →ₗ[R] V := ((LinearMap.snd R U V).comp S.subtype).comp e.symm.toLinearMap
  have hf (u : U) : ((e.symm u : S) : U × V) = (u, f u) := by
    apply Prod.ext
    · change e (e.symm u) = u
      exact e.apply_symm_apply u
    · rfl
  refine ⟨f, ?_⟩
  ext x
  constructor
  · intro hx
    have hg : x.2 = f x.1 := (f.mem_graph_iff x).1 hx
    have he : x = ((e.symm x.1 : S) : U × V) := by
      rw [hf]
      exact Prod.ext rfl hg
    rw [he]
    exact (e.symm x.1).property
  · intro hx
    let y : S := ⟨x, hx⟩
    have hy : e y = x.1 := rfl
    have he : e.symm x.1 = y := by rw [← hy, e.symm_apply_apply]
    apply (f.mem_graph_iff x).2
    change x.2 = ((e.symm x.1 : S) : U × V).2
    rw [he]

theorem card_linearMaps {F U V : Type*} [Field F] [Finite F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V] :
    Nat.card (U →ₗ[F] V) = Nat.card F ^ (Module.finrank F U * Module.finrank F V) := by
  classical
  calc
    Nat.card (U →ₗ[F] V) = Nat.card (Fin (Module.finrank F U) → V) :=
      Nat.card_congr (((Module.finBasis F U).constr F).toEquiv.symm)
    _ = Nat.card F ^ (Module.finrank F U * Module.finrank F V) := by
      rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := F) (V := V), ← pow_mul, Nat.mul_comm]

theorem graph_fst_bijective {R U V : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (f : U →ₗ[R] V) :
    Function.Bijective ((LinearMap.fst R U V).comp f.graph.subtype) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    have ha := (f.mem_graph_iff a.val).1 a.property
    have hb := (f.mem_graph_iff b.val).1 b.property
    change a.val.1 = b.val.1 at hab
    exact Prod.ext hab (ha.trans ((congrArg f hab).trans hb.symm))
  · intro u
    exact ⟨⟨(u, f u), (f.mem_graph_iff _).2 rfl⟩, rfl⟩

theorem card_graph_submodules {F U V : Type*} [Field F] [Finite F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V] :
    Nat.card {S : Submodule F (U × V) //
      Function.Bijective ((LinearMap.fst F U V).comp S.subtype)} =
      Nat.card F ^ (Module.finrank F U * Module.finrank F V) := by
  classical
  let f : (U →ₗ[F] V) → {S : Submodule F (U × V) //
      Function.Bijective ((LinearMap.fst F U V).comp S.subtype)} :=
    fun m => ⟨m.graph, graph_fst_bijective m⟩
  have hb : Function.Bijective f := by
    constructor
    · intro a b h
      exact graph_injective (congrArg Subtype.val h)
    · intro S
      obtain ⟨g, hg⟩ := exists_graph S.val S.property
      exact ⟨g, Subtype.ext hg⟩
  exact (Nat.card_congr (Equiv.ofBijective f hb).symm).trans card_linearMaps

theorem quot_fst_bijective {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (Q : Submodule F V) (S : Submodule F (U × V))
    (hproj : Function.Surjective ((LinearMap.fst F U V).comp S.subtype))
    (hvert : ∀ v, (0, v) ∈ S → v ∈ Q) :
    let M := S.map ((LinearMap.id : U →ₗ[F] U).prodMap Q.mkQ)
    Function.Bijective ((LinearMap.fst F U (V ⧸ Q)).comp M.subtype) := by
  let L : (U × V) →ₗ[F] (U × (V ⧸ Q)) :=
    (LinearMap.id : U →ₗ[F] U).prodMap Q.mkQ
  let M := S.map L
  let f := (LinearMap.fst F U (V ⧸ Q)).comp M.subtype
  change Function.Bijective f
  constructor
  · apply LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 ?_)
    intro z hz
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 z.property
    have hz' : z.val.1 = 0 := hz
    have hx' : x.1 = 0 := by
      change (L x).1 = 0
      rw [hxe]
      exact hz'
    have hv : x.2 ∈ Q := hvert x.2 (by simpa only [← hx', Prod.eta] using hx)
    apply Subtype.ext
    rw [← hxe]
    exact Prod.ext hx' ((Submodule.Quotient.mk_eq_zero Q).2 hv)
  · intro u
    obtain ⟨x, hx⟩ := hproj u
    exact ⟨⟨L x.val, Submodule.mem_map.2 ⟨x.val, x.property, rfl⟩⟩, hx⟩

noncomputable def quotGraph_card_equiv {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (Q : Submodule F V) :
    {S : Submodule F (U × V) //
      Function.Surjective ((LinearMap.fst F U V).comp S.subtype) ∧
        ∀ v, (0, v) ∈ S ↔ v ∈ Q} ≃
    {M : Submodule F (U × (V ⧸ Q)) //
      Function.Bijective ((LinearMap.fst F U (V ⧸ Q)).comp M.subtype)} := by
  classical
  let L : (U × V) →ₗ[F] (U × (V ⧸ Q)) :=
    (LinearMap.id : U →ₗ[F] U).prodMap Q.mkQ
  let forward := fun S : {S : Submodule F (U × V) //
      Function.Surjective ((LinearMap.fst F U V).comp S.subtype) ∧
        ∀ v, (0, v) ∈ S ↔ v ∈ Q} =>
    (⟨S.val.map L, quot_fst_bijective Q S.val S.property.1
      (fun v => (S.property.2 v).1)⟩ :
    {M : Submodule F (U × (V ⧸ Q)) //
      Function.Bijective ((LinearMap.fst F U (V ⧸ Q)).comp M.subtype)})
  have hL : Function.Surjective L := by
    intro z
    obtain ⟨v,hv⟩ := Q.mkQ_surjective z.2
    exact ⟨(z.1,v), Prod.ext rfl hv⟩
  have hker (S : Submodule F (U × V)) (h : ∀ v, (0, v) ∈ S ↔ v ∈ Q) :
      LinearMap.ker L ≤ S := by
    intro x hx
    have H : L x = 0 := hx
    have h₁ : x.1 = 0 := congrArg Prod.fst H
    have h₂ : Q.mkQ x.2 = 0 := congrArg Prod.snd H
    have he : x = (0, x.2) := Prod.ext h₁ rfl
    rw [he]
    exact (h x.2).2 ((Submodule.Quotient.mk_eq_zero Q).1 h₂)
  apply Equiv.ofBijective forward
  constructor
  · intro S T h
    apply Subtype.ext
    have hh : S.val.map L = T.val.map L := congrArg Subtype.val h
    have hs : (S.val.map L).comap L = S.val := by
      rw [Submodule.comap_map_eq, sup_eq_left.mpr (hker S.val S.property.2)]
    have ht : (T.val.map L).comap L = T.val := by
      rw [Submodule.comap_map_eq, sup_eq_left.mpr (hker T.val T.property.2)]
    exact hs.symm.trans ((congrArg (Submodule.comap L) hh).trans ht)
  · intro M
    let S := M.val.comap L
    have hsurj : Function.Surjective ((LinearMap.fst F U V).comp S.subtype) := by
      intro u
      obtain ⟨z,hz⟩ := M.property.2 u
      obtain ⟨x,hx⟩ := hL z.val
      have hxS : x ∈ S := by
        change L x ∈ M.val
        rw [hx]
        exact z.property
      exact ⟨⟨x,hxS⟩, (congrArg Prod.fst hx).trans hz⟩
    have hvertical (v : V) : (0,v) ∈ S ↔ v ∈ Q := by
      constructor
      · intro hv
        let z : M.val := ⟨L (0,v), hv⟩
        have hzero : (LinearMap.fst F U (V ⧸ Q)).comp M.val.subtype z =
            (LinearMap.fst F U (V ⧸ Q)).comp M.val.subtype 0 := rfl
        have hz : z = 0 := M.property.1 hzero
        have hpair : L (0,v) = 0 := congrArg Subtype.val hz
        exact (Submodule.Quotient.mk_eq_zero Q).1 (congrArg Prod.snd hpair)
      · intro hv
        change L (0,v) ∈ M.val
        have hpair : L (0,v) = 0 :=
          Prod.ext rfl ((Submodule.Quotient.mk_eq_zero Q).2 hv)
        rw [hpair]
        exact M.val.zero_mem
    exact ⟨⟨S,hsurj,hvertical⟩,
      Subtype.ext (Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.2 hL]; exact le_top))⟩

theorem card_fixed_vertical {F U V : Type*} [Field F] [Finite F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (Q : Submodule F V) :
    Nat.card {S : Submodule F (U × V) //
      Function.Surjective ((LinearMap.fst F U V).comp S.subtype) ∧
        ∀ v, (0, v) ∈ S ↔ v ∈ Q} =
    Nat.card F ^ (Module.finrank F U * (Module.finrank F V - Module.finrank F Q)) := by
  have hd : Module.finrank F (V ⧸ Q) = Module.finrank F V - Module.finrank F Q :=
    Nat.eq_sub_of_add_eq (Submodule.finrank_quotient_add_finrank Q)
  exact (Nat.card_congr (quotGraph_card_equiv Q)).trans
    (by simpa only [hd] using (card_graph_submodules (F := F) (U := U) (V := V ⧸ Q)))

def hasProjection {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (S : Submodule F (U × V)) (P : Submodule F U) : Prop :=
  ∀ u, (∃ v : V, (u,v) ∈ S) ↔ u ∈ P

noncomputable def restrict_projection {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (P : Submodule F U) (Q : Submodule F V) :
    {S : Submodule F (U × V) //
      hasProjection S P ∧ ∀ v, (0,v) ∈ S ↔ v ∈ Q} ≃
    {S : Submodule F (P × V) //
      Function.Surjective ((LinearMap.fst F P V).comp S.subtype) ∧
        ∀ v, (0,v) ∈ S ↔ v ∈ Q} := by
  let L : (P × V) →ₗ[F] (U × V) :=
    P.subtype.prodMap (LinearMap.id : V →ₗ[F] V)
  have hL : Function.Injective L := by
    intro x y he
    have e1 : x.1.val = y.1.val := congrArg Prod.fst he
    have e2 := congrArg (Prod.snd : U × V → V) he
    exact Prod.ext (Subtype.ext e1) e2
  let f := fun S : {S : Submodule F (U × V) //
      hasProjection S P ∧ ∀ v, (0,v) ∈ S ↔ v ∈ Q} =>
    (⟨S.val.comap L, by
      constructor
      · intro u
        obtain ⟨v,hv⟩ := (S.property.1 u.val).2 u.property
        exact ⟨⟨(u,v),hv⟩,rfl⟩
      · exact S.property.2⟩ :
    {S : Submodule F (P × V) //
      Function.Surjective ((LinearMap.fst F P V).comp S.subtype) ∧
        ∀ v, (0,v) ∈ S ↔ v ∈ Q})
  have rangeContains (S : Submodule F (U × V)) (hs : hasProjection S P) :
      S ≤ LinearMap.range L := by
    intro x hx
    have hu : x.1 ∈ P := (hs x.1).1 ⟨x.2, by simpa using hx⟩
    exact ⟨(⟨x.1,hu⟩,x.2), Prod.eta _⟩
  apply Equiv.ofBijective f
  constructor
  · intro S T he
    have hh : S.val.comap L = T.val.comap L := congrArg Subtype.val he
    apply Subtype.ext
    exact (Submodule.map_comap_eq_self (rangeContains S.val S.property.1)).symm.trans
      ((congrArg (Submodule.map L) hh).trans
        (Submodule.map_comap_eq_self (rangeContains T.val T.property.1)))
  · intro T
    let S := T.val.map L
    have hp : hasProjection S P := by
      intro u
      constructor
      · intro h
        obtain ⟨v,hv⟩ := h
        obtain ⟨x,hx,he⟩ := Submodule.mem_map.1 hv
        have hh : x.1.val = u := congrArg Prod.fst he
        rw [← hh]
        exact x.1.property
      · intro hu
        obtain ⟨x,hx⟩ := T.property.1 ⟨u,hu⟩
        exact ⟨x.val.2, Submodule.mem_map.2 ⟨x.val,x.property,
          Prod.ext (congrArg Subtype.val hx) rfl⟩⟩
    have hq (v : V) : (0,v) ∈ S ↔ v ∈ Q := by
      constructor
      · intro hv
        obtain ⟨x,hx,he⟩ := Submodule.mem_map.1 hv
        have hx' : x = (0,v) := hL he
        exact (T.property.2 v).1 (hx' ▸ hx)
      · intro hv
        exact Submodule.mem_map.2 ⟨(0,v),(T.property.2 v).2 hv,rfl⟩
    exact ⟨⟨S,hp,hq⟩,Subtype.ext (Submodule.comap_map_eq_of_injective hL T.val)⟩

theorem card_fixed_proj_vertical {F U V : Type*} [Field F] [Finite F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (P : Submodule F U) (Q : Submodule F V) :
    Nat.card {S : Submodule F (U × V) //
      hasProjection S P ∧ ∀ v, (0,v) ∈ S ↔ v ∈ Q} =
    Nat.card F ^ (Module.finrank F P * (Module.finrank F V - Module.finrank F Q)) :=
  (Nat.card_congr (restrict_projection P Q)).trans (card_fixed_vertical Q)

theorem rank_map_mkQ_add {F U : Type*} [Field F] [AddCommGroup U]
    [Module F U] [Module.Finite F U] {R P : Submodule F U} (h : R ≤ P) :
    Module.finrank F (P.map R.mkQ) + Module.finrank F R = Module.finrank F P := by
  let f := R.mkQ.domRestrict P
  have hr : LinearMap.range f = P.map R.mkQ := LinearMap.range_domRestrict _ _
  have hk : LinearMap.ker f = R.comap P.subtype := by
    ext x
    exact Submodule.Quotient.mk_eq_zero R
  rw [← hr, ← (Submodule.comapSubtypeEquivOfLe h).finrank_eq, ← hk]
  exact f.finrank_range_add_finrank_ker

noncomputable def above_rank_equiv {F U : Type*} [Field F] [AddCommGroup U]
    [Module F U] [Module.Finite F U] (R : Submodule F U) (i : Nat) :
    {P : Submodule F U // R ≤ P ∧ Module.finrank F P = Module.finrank F R + i} ≃
    {P : Submodule F (U ⧸ R) // Module.finrank F P = i} where
  toFun P := ⟨P.val.map R.mkQ, by
    have H := rank_map_mkQ_add P.property.1
    exact Nat.add_right_cancel ((H.trans P.property.2).trans (Nat.add_comm _ _))⟩
  invFun P := ⟨P.val.comap R.mkQ, by
    have h := Submodule.le_comap_mkQ R P.val
    refine ⟨h, ?_⟩
    have H := rank_map_mkQ_add h
    rw [Submodule.map_comap_eq_self (by rw [R.range_mkQ]; exact le_top), P.property] at H
    exact H.symm.trans (Nat.add_comm _ _)⟩
  left_inv P := Subtype.ext (by
    change (P.val.map R.mkQ).comap R.mkQ = P.val
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr P.property.1])
  right_inv P := Subtype.ext
    (Submodule.map_comap_eq_self (by rw [R.range_mkQ]; exact le_top))

theorem card_subspaces {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Finite V]
    {k : Nat} (hk : k ≤ Module.finrank F V) :
    Nat.card {S : Submodule F V // Module.finrank F S = k} =
      (∏ i : Fin k, (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ i.val)) /
      (∏ i : Fin k, (Fintype.card F ^ k - Fintype.card F ^ i.val)) := by
  classical
  let Frames := {v : Fin k → V // LinearIndependent F v}
  let Spaces := {S : Submodule F V // Module.finrank F S = k}
  have : Finite (Submodule F V) := Finite.of_injective
    (fun S : Submodule F V => (S : Set V)) SetLike.coe_injective
  let _ : Fintype Spaces := Fintype.ofFinite Spaces
  let proj : Frames → Spaces := fun v =>
    ⟨Submodule.span F (Set.range v.val), by simpa using finrank_span_eq_card v.property⟩
  have fib (S : Spaces) : {v : Frames // proj v = S} ≃
      {w : Fin k → S.val // LinearIndependent F w} := by
    let forward : {v : Frames // proj v = S} →
        {w : Fin k → S.val // LinearIndependent F w} := fun v => by
      have hspan : Submodule.span F (Set.range v.val.val) = S.val :=
        congrArg Subtype.val v.property
      let w : Fin k → S.val := fun i =>
        ⟨v.val.val i, hspan ▸ Submodule.subset_span (Set.mem_range_self i)⟩
      exact ⟨w, LinearIndependent.of_comp S.val.subtype v.val.property⟩
    let backward : {w : Fin k → S.val // LinearIndependent F w} →
        {v : Frames // proj v = S} := fun w => by
      let v : Frames := ⟨fun i => (w.val i).val,
        w.property.map' S.val.subtype S.val.ker_subtype⟩
      have hle : Submodule.span F (Set.range v.val) ≤ S.val :=
        Submodule.span_le.2 (by rintro _ ⟨i,rfl⟩; exact (w.val i).property)
      refine ⟨v, Subtype.ext ?_⟩
      exact Submodule.eq_of_le_of_finrank_le hle (by
        change Module.finrank F S.val ≤ Module.finrank F (Submodule.span F (Set.range v.val))
        rw [S.property, finrank_span_eq_card v.property, Fintype.card_fin])
    exact ⟨forward,backward,fun _ => rfl,fun _ => rfl⟩
  let q := Fintype.card F
  let denom := ∏ i : Fin k, (q ^ k - q ^ i.val)
  have hc : Nat.card Frames = Nat.card Spaces * denom := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv proj).symm, Nat.card_sigma]
    have hf (S : Spaces) : Nat.card {v : Frames // proj v = S} = denom := by
      rw [Nat.card_congr (fib S)]
      have hkS : k ≤ Module.finrank F S.val := by rw [S.property]
      rw [card_linearIndependent hkS, S.property]
    calc
      _ = (Finset.univ : Finset Spaces).card * denom :=
        Finset.sum_const_nat (fun x _ => hf x)
      _ = _ := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hpos : 0 < denom := by
    have H : k ≤ Module.finrank F (Fin k → F) := by simp
    have H' := card_linearIndependent (K := F) (V := Fin k → F) H
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at H'
    let _ : Nonempty {s : Fin k → (Fin k → F) // LinearIndependent F s} :=
      ⟨⟨Pi.basisFun F (Fin k), (Pi.basisFun F (Fin k)).linearIndependent⟩⟩
    change 0 < ∏ i : Fin k, (Fintype.card F ^ k - Fintype.card F ^ i.val)
    rw [← H']
    exact Nat.card_pos
  exact Nat.eq_div_of_mul_eq_right hpos.ne'
    ((Nat.mul_comm _ _).trans (hc.symm.trans (card_linearIndependent hk)))

theorem card_subspaces_all {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Finite V] (k : Nat) :
    Nat.card {S : Submodule F V // Module.finrank F S = k} =
      if k ≤ Module.finrank F V then
        (∏ i : Fin k, (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ i.val)) /
        (∏ i : Fin k, (Fintype.card F ^ k - Fintype.card F ^ i.val))
      else 0 := by
  by_cases hk : k ≤ Module.finrank F V
  · rw [ite_eq_left hk]
    exact card_subspaces hk
  · rw [ite_eq_right hk]
    have : IsEmpty {S : Submodule F V // Module.finrank F S = k} :=
      ⟨fun S => hk (S.property ▸ S.val.finrank_le)⟩
    simp

theorem card_stratum {F U V : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Module.Finite F U] [Finite U]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Finite V]
    (R : Submodule F U) (i k : Nat) :
    Nat.card (Σ P : {P : Submodule F U // R ≤ P ∧ Module.finrank F P = Module.finrank F R + i},
      Σ Q : {Q : Submodule F V // Module.finrank F Q = k},
        {S : Submodule F (U × V) //
          hasProjection S P.val ∧ ∀ v, (0,v) ∈ S ↔ v ∈ Q.val}) =
    Nat.card {P : Submodule F (U ⧸ R) // Module.finrank F P = i} *
      (Nat.card {Q : Submodule F V // Module.finrank F Q = k} *
        Nat.card F ^ ((Module.finrank F R + i) * (Module.finrank F V - k))) := by
  classical
  have : Finite (Submodule F U) := Finite.of_injective
    (fun S : Submodule F U => (S : Set U)) SetLike.coe_injective
  have : Finite (Submodule F V) := Finite.of_injective
    (fun S : Submodule F V => (S : Set V)) SetLike.coe_injective
  have : Finite (Submodule F (U × V)) := Finite.of_injective
    (fun S : Submodule F (U × V) => (S : Set (U × V))) SetLike.coe_injective
  let A := {P : Submodule F U // R ≤ P ∧ Module.finrank F P = Module.finrank F R + i}
  let B := {Q : Submodule F V // Module.finrank F Q = k}
  let C := Nat.card F ^ ((Module.finrank F R + i) * (Module.finrank F V - k))
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hf (P : A) (Q : B) : Nat.card {S : Submodule F (U × V) //
      hasProjection S P.val ∧ ∀ v, (0,v) ∈ S ↔ v ∈ Q.val} = C := by
    rw [card_fixed_proj_vertical]
    have eP : Module.finrank F P.val = Module.finrank F R + i := P.property.2
    have eQ : Module.finrank F Q.val = k := Q.property
    rw [eP, eQ]
  have inner (P : A) : Nat.card (Σ Q : B, {S : Submodule F (U × V) //
      hasProjection S P.val ∧ ∀ v, (0,v) ∈ S ↔ v ∈ Q.val}) = Nat.card B * C := by
    rw [Nat.card_sigma]
    calc
      _ = (Finset.univ : Finset B).card * C := Finset.sum_const_nat (fun x _ => hf P x)
      _ = _ := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  change Nat.card (Σ P : A, Σ Q : B, {S : Submodule F (U × V) //
    hasProjection S P.val ∧ ∀ v, (0,v) ∈ S ↔ v ∈ Q.val}) = _
  rw [Nat.card_sigma]
  calc
    _ = (Finset.univ : Finset A).card * (Nat.card B * C) :=
      Finset.sum_const_nat (fun x _ => inner x)
    _ = _ := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_congr (above_rank_equiv R i)]

theorem projected_vertical_finrank {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (S : Submodule F (U × V)) :
    Module.finrank F (S.map (LinearMap.fst F U V)) +
      Module.finrank F (S.comap (LinearMap.inr F U V)) = Module.finrank F S := by
  let f := (LinearMap.fst F U V).domRestrict S
  let Q := S.comap (LinearMap.inr F U V)
  let g : LinearMap.ker f →ₗ[F] Q :=
    ((LinearMap.snd F U V).comp (S.subtype.comp (LinearMap.ker f).subtype)).codRestrict Q
      (fun x => by
        change (0, x.val.val.2) ∈ S
        have h₀ : x.val.val.1 = 0 := x.property
        have he : x.val.val = (0,x.val.val.2) := Prod.ext h₀ rfl
        exact he ▸ x.val.property)
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      have ha : a.val.val.1 = 0 := a.property
      have hb : b.val.val.1 = 0 := b.property
      exact Prod.ext (ha.trans hb.symm) (congrArg Subtype.val hab)
    · intro x
      exact ⟨⟨⟨(0,x.val),x.property⟩,rfl⟩,rfl⟩
  have E := LinearEquiv.ofBijective g hg
  rw [← E.finrank_eq, ← LinearMap.range_domRestrict S]
  exact f.finrank_range_add_finrank_ker

theorem hasProjection_iff {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (S : Submodule F (U × V)) (P : Submodule F U) :
    hasProjection S P ↔ S.map (LinearMap.fst F U V) = P := by
  constructor
  · intro h
    ext u
    constructor
    · intro hu
      obtain ⟨x,hx,he⟩ := Submodule.mem_map.1 hu
      have hh : x.1 = u := he
      apply (h u).1
      exact ⟨x.2, by rw [← hh]; simpa using hx⟩
    · intro hu
      obtain ⟨v,hv⟩ := (h u).2 hu
      exact Submodule.mem_map.2 ⟨(u,v),hv,rfl⟩
  · intro h u
    rw [← h]
    constructor
    · rintro ⟨v,hv⟩
      exact Submodule.mem_map.2 ⟨(u,v),hv,rfl⟩
    · intro hu
      obtain ⟨x,hx,he⟩ := Submodule.mem_map.1 hu
      have hh : x.1 = u := he
      exact ⟨x.2, by rw [← hh]; simpa using hx⟩

theorem hasVertical_iff {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (S : Submodule F (U × V)) (Q : Submodule F V) :
    (∀ v, (0,v) ∈ S ↔ v ∈ Q) ↔ S.comap (LinearMap.inr F U V) = Q := by
  constructor
  · intro h
    ext v
    exact h v
  · intro h v
    change v ∈ S.comap (LinearMap.inr F U V) ↔ v ∈ Q
    rw [h]

def state_stratum {F U V : Type*} [Field F] [AddCommGroup U]
    [Module F U] [AddCommGroup V] [Module F V] (R : Submodule F U) (i k : Nat) :=
  Σ P : {P : Submodule F U // R ≤ P ∧ Module.finrank F P = Module.finrank F R + i},
    Σ Q : {Q : Submodule F V // Module.finrank F Q = k},
      {S : Submodule F (U × V) //
          hasProjection S P.val ∧ ∀ v, (0,v) ∈ S ↔ v ∈ Q.val}

noncomputable def live_strata_equiv {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (R : Submodule F U) (j : Nat) :
    (Σ i : Fin (min (Module.finrank F U - Module.finrank F R) j + 1),
      state_stratum (V := V) R i.val (Module.finrank F U - Module.finrank F R + j - i.val)) ≃
    {S : Submodule F (U × V) //
      Module.finrank F S = Module.finrank F U + j ∧
      R ≤ S.map (LinearMap.fst F U V) ∧
      Module.finrank F (S.map (LinearMap.fst F U V)) ≤ Module.finrank F R + j} := by
  classical
  let d := Module.finrank F U - Module.finrank F R
  have hr : Module.finrank F R ≤ Module.finrank F U := R.finrank_le
  let forward := fun z : (Σ i : Fin (min d j + 1), state_stratum (V := V) R i.val (d+j-i.val)) => by
    rcases z with ⟨i,P,Q,S,hp,hq⟩
    have ep := (hasProjection_iff S P.val).1 hp
    have eq := (hasVertical_iff S Q.val).1 hq
    have H := projected_vertical_finrank S
    rw [ep,eq] at H
    have hP := P.property.2
    have hQ := Q.property
    have hij := i.isLt
    have hi : i.val ≤ j := le_trans (Nat.le_of_lt_succ hij) (Nat.min_le_right _ _)
    refine (⟨S, ?_, ep.symm ▸ P.property.1, ?_⟩ :
      {S : Submodule F (U × V) // Module.finrank F S = Module.finrank F U+j ∧
        R ≤ S.map (LinearMap.fst F U V) ∧
        Module.finrank F (S.map (LinearMap.fst F U V)) ≤ Module.finrank F R+j})
    · dsimp [d] at hQ
      omega
    · rw [ep, hP]
      exact Nat.add_le_add_left hi _
  apply Equiv.ofBijective forward
  constructor
  · intro a b hab
    rcases a with ⟨i,P,Q,S,hProj,hVert⟩
    rcases b with ⟨i',P',Q',S',hProj',hVert'⟩
    have hS : S = S' := congrArg Subtype.val hab
    subst S'
    have hP : P.val = P'.val :=
      ((hasProjection_iff S P.val).1 hProj).symm.trans ((hasProjection_iff S P'.val).1 hProj')
    have he : i.val = i'.val := Nat.add_left_cancel
      (P.property.2.symm.trans ((congrArg (fun p : Submodule F U => Module.finrank F p) hP).trans P'.property.2))
    have hi : i = i' := Fin.ext he
    subst i'
    have hP' : P = P' := Subtype.ext hP
    subst P'
    have hQ : Q = Q' := Subtype.ext
      (((hasVertical_iff S Q.val).1 hVert).symm.trans ((hasVertical_iff S Q'.val).1 hVert'))
    subst Q'
    rfl
  · intro S
    let P := S.val.map (LinearMap.fst F U V)
    let Q := S.val.comap (LinearMap.inr F U V)
    have hP : R ≤ P := S.property.2.1
    have hPr := Submodule.finrank_mono hP
    have hPu : Module.finrank F P ≤ Module.finrank F U := P.finrank_le
    have hj : Module.finrank F P ≤ Module.finrank F R+j := S.property.2.2
    let i := Module.finrank F P - Module.finrank F R
    have hid : i ≤ d := Nat.sub_le_sub_right hPu _
    have hij : i ≤ j := by dsimp [i]; omega
    let I : Fin (min d j + 1) := ⟨i,Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hid,hij⟩)⟩
    have hPd : Module.finrank F P = Module.finrank F R+i := by dsimp [i]; omega
    have H : Module.finrank F P + Module.finrank F Q = Module.finrank F U+j :=
      (projected_vertical_finrank S.val).trans S.property.1
    have hQd : Module.finrank F Q = d+j-i := by
      dsimp [d,i]
      omega
    refine ⟨⟨I,⟨P,hP,hPd⟩,⟨Q,hQd⟩,S.val,?_,?_⟩,Subtype.ext rfl⟩
    · exact (hasProjection_iff S.val P).2 rfl
    · exact (hasVertical_iff S.val Q).2 rfl

def gauss (q N k : Nat) : Nat :=
  if k ≤ N then (∏ i : Fin k, (q^N-q^i.val)) / (∏ i : Fin k, (q^k-q^i.val)) else 0

theorem card_live_classes {F U V : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Module.Finite F U] [Finite U]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Finite V]
    (R : Submodule F U) (j : Nat) :
    let r := Module.finrank F R
    let d := Module.finrank F U-r
    let t := Module.finrank F V
    let q := Fintype.card F
    Nat.card {S : Submodule F (U × V) //
      Module.finrank F S = Module.finrank F U + j ∧
      R ≤ S.map (LinearMap.fst F U V) ∧
      Module.finrank F (S.map (LinearMap.fst F U V)) ≤ r+j} =
      ∑ i ∈ Finset.range (min d j+1),
        gauss q d i * gauss q t (d+j-i) * q^((r+i)*(t-(d+j-i))) := by
  classical
  dsimp only
  let d := Module.finrank F U - Module.finrank F R
  let r := Module.finrank F R
  let t := Module.finrank F V
  let q := Fintype.card F
  have : Finite (Submodule F U) := Finite.of_injective
    (fun S : Submodule F U => (S : Set U)) SetLike.coe_injective
  have : Finite (Submodule F V) := Finite.of_injective
    (fun S : Submodule F V => (S : Set V)) SetLike.coe_injective
  have : Finite (Submodule F (U × V)) := Finite.of_injective
    (fun S : Submodule F (U × V) => (S : Set (U × V))) SetLike.coe_injective
  have : Finite (U ⧸ R) := Finite.of_surjective R.mkQ R.mkQ_surjective
  have hD : Module.finrank F (U ⧸ R) = d :=
    Nat.eq_sub_of_add_eq (Submodule.finrank_quotient_add_finrank R)
  have hc (i k : Nat) :
      Nat.card (state_stratum (V := V) R i k) =
        gauss q d i * gauss q t k * q^((r+i)*(t-k)) := by
    unfold state_stratum
    rw [card_stratum, card_subspaces_all, card_subspaces_all, hD, Nat.card_eq_fintype_card]
    simp only [gauss, q, t, r, Nat.mul_assoc]
  have hsum : Nat.card (Σ i : Fin (min d j+1), state_stratum (V := V) R i.val (d+j-i.val)) =
    ∑ i : Fin (min d j+1), gauss q d i.val * gauss q t (d+j-i.val) *
      q^((r+i.val)*(t-(d+j-i.val))) := by
    have : ∀ a : Fin (min d j+1), Finite (state_stratum (V := V) R a.val (d+j-a.val)) :=
      fun a => by unfold state_stratum; infer_instance
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl (fun i _ => hc i.val (d+j-i.val))
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Nat.card_congr (live_strata_equiv (V := V) R j).symm).trans hsum

abbrev fiberLive {F U V : Type*} [Field F] [AddCommGroup U]
    [Module F U] [AddCommGroup V] [Module F V] (R : Submodule F U) (j : Nat) :=
  {S : Submodule F (U × V) //
    Module.finrank F S = Module.finrank F U + j ∧
    R ≤ S.map (LinearMap.fst F U V) ∧
    Module.finrank F (S.map (LinearMap.fst F U V)) ≤ Module.finrank F R + j}

abbrev layerState {F U V : Type*} [Field F] [AddCommGroup U]
    [Module F U] [AddCommGroup V] [Module F V] (R : Submodule F U) (j : Nat) :=
  fiberLive (V := V) R j ⊕ PLift (0 < Module.finrank F U - Module.finrank F R ∨ 0 < j)

noncomputable def layerStep {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (R : Submodule F U) (j : Nat) (s : layerState (V := V) R j) (v : U × V) :
    layerState (V := V) R (j+1) := by
  classical
  rcases s with S | h
  · by_cases hm : v ∈ S.val
    · exact Sum.inr ⟨Or.inr (Nat.succ_pos j)⟩
    · apply Sum.inl
      let S' := S.val ⊔ Submodule.span F {v}
      refine ⟨S',?_,?_,?_⟩
      · change Module.finrank F ((S.val : Submodule F (U × V)) ⊔ Submodule.span F {v} : Submodule F (U × V)) = _
        rw [Submodule.finrank_sup_span_singleton hm, S.property.1]
        omega
      · exact S.property.2.1.trans (Submodule.map_mono le_sup_left)
      · change Module.finrank F ((S.val ⊔ Submodule.span F {v}).map _) ≤ _
        rw [Submodule.map_sup]
        let P := S.val.map (LinearMap.fst F U V)
        let Q := (Submodule.span F {v}).map (LinearMap.fst F U V)
        have hP : Module.finrank F P ≤ Module.finrank F R + j := S.property.2.2
        have hspan : Module.finrank F (Submodule.span F ({v} : Set (U × V))) ≤ 1 := by
          have H : Set.range (fun _ : Fin 1 => v) = {v} := by
            ext w
            constructor
            · rintro ⟨_, rfl⟩; rfl
            · intro hw; exact ⟨0, (Set.mem_singleton_iff.mp hw).symm⟩
          have h := finrank_range_le_card (R := F) (fun _ : Fin 1 => v)
          change Module.finrank F (Submodule.span F (Set.range (fun _ : Fin 1 => v))) ≤ Fintype.card (Fin 1) at h
          rw [H, Fintype.card_fin] at h
          exact h
        have hQ : Module.finrank F Q ≤ 1 := (Submodule.finrank_map_le _ _).trans hspan
        have hb := Submodule.finrank_sup_add_finrank_inf_eq P Q
        change Module.finrank F (P ⊔ Q : Submodule F U) ≤ Module.finrank F R + (j+1)
        omega
  · exact Sum.inr ⟨Or.inr (Nat.succ_pos j)⟩

noncomputable def layerInit {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {n : Nat} (hn : Module.finrank F U = n) (a : Fin n → U) (x : Fin n → V) :
    layerState (V := V) (Submodule.span F (Set.range a)) 0 := by
  classical
  let R := Submodule.span F (Set.range a)
  let v : Fin n → U × V := fun i => (a i,x i)
  let S := Submodule.span F (Set.range v)
  have he : S.map (LinearMap.fst F U V) = R := by
    change (Submodule.span F (Set.range v)).map (LinearMap.fst F U V) = R
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  by_cases hv : LinearIndependent F v
  · exact Sum.inl ⟨S, by simpa [S,hn] using finrank_span_eq_card hv,
      by change R ≤ S.map _; rw [he], by change Module.finrank F (S.map _) ≤ Module.finrank F R + 0; rw [he, Nat.add_zero]⟩
  · apply Sum.inr
    refine ⟨Or.inl ?_⟩
    have H : Module.finrank F R ≤ Module.finrank F U := R.finrank_le
    change 0 < Module.finrank F U - Module.finrank F R
    by_contra hb
    have heq : Module.finrank F R = n := by omega
    have H' : Module.finrank F S ≤ n := by
      simpa [S, Set.finrank] using (finrank_range_le_card (R := F) v)
    have hm : Module.finrank F R ≤ Module.finrank F S := by
      rw [← he]
      exact Submodule.finrank_map_le _ _
    have hs : Module.finrank F S = n := by omega
    exact hv (linearIndependent_iff_card_eq_finrank_span.2 (by simpa [S, Set.finrank] using hs.symm))

theorem card_layerState {F U V : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Module.Finite F U] [Finite U]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Finite V]
    (R : Submodule F U) (j : Nat) :
    let r := Module.finrank F R
    let d := Module.finrank F U-r
    let t := Module.finrank F V
    let q := Fintype.card F
    Nat.card (layerState (V := V) R j) =
      (if 0 < d ∨ 0 < j then 1 else 0) +
      ∑ i ∈ Finset.range (min d j+1),
        gauss q d i * gauss q t (d+j-i) * q^((r+i)*(t-(d+j-i))) := by
  classical
  dsimp only
  have : Finite (Submodule F (U × V)) := Finite.of_injective
    (fun S : Submodule F (U × V) => (S : Set (U × V))) SetLike.coe_injective
  let d := Module.finrank F U - Module.finrank F R
  let dead := PLift (0 < d ∨ 0 < j)
  have he : Nat.card dead = (if 0 < d ∨ 0 < j then 1 else 0) := by
    by_cases h : 0 < d ∨ 0 < j
    · have : Nonempty dead := ⟨⟨h⟩⟩
      rw [ite_eq_left h]
      exact Nat.card_unique
    · have : IsEmpty dead := ⟨fun p => h p.down⟩
      rw [ite_eq_right h]
      simp
  unfold layerState
  have : Finite (fiberLive (V := V) R j) := by unfold fiberLive; infer_instance
  rw [Nat.card_sum, Nat.add_comm]
  change Nat.card dead + _ = _
  rw [he]
  exact congrArg (fun z => (if 0 < d ∨ 0 < j then 1 else 0) + z)
    (card_live_classes (V := V) R j)

def prefixRows {W : Type*} {n : Nat} (v : Fin n → W) (read : Nat → W) :
    (j : Nat) → Fin (n+j) → W
  | 0 => v
  | j+1 => Fin.snoc (prefixRows v read j) (read j)

noncomputable def runLayers {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {n : Nat} (hn : Module.finrank F U = n) (a : Fin n → U) (x : Fin n → V)
    (read : Nat → (U × V)) :
    (j : Nat) → layerState (V := V) (Submodule.span F (Set.range a)) j
  | 0 => layerInit hn a x
  | j+1 => layerStep (Submodule.span F (Set.range a)) j (runLayers hn a x read j) (read j)

def describes {F U V : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] {n j : Nat} {R : Submodule F U}
    (s : layerState (V := V) R j) (v : Fin (n+j) → (U × V)) : Prop :=
  match s with
  | Sum.inl S => LinearIndependent F v ∧ S.val = Submodule.span F (Set.range v)
  | Sum.inr _ => ¬ LinearIndependent F v

theorem describes_init {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {n : Nat} (hn : Module.finrank F U = n) (a : Fin n → U) (x : Fin n → V) :
    describes (layerInit hn a x) (fun i => (a i,x i)) := by
  classical
  unfold layerInit
  dsimp only
  by_cases h : LinearIndependent F (fun i : Fin n => (a i,x i))
  · rw [dite_eq_left h]
    exact ⟨h,rfl⟩
  · rw [dite_eq_right h]
    exact h

theorem describes_step {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {n j : Nat} {R : Submodule F U} (s : layerState (V := V) R j)
    (v : Fin (n+j) → (U × V)) (x : U × V) (h : describes s v) :
    describes (layerStep R j s x) (Fin.snoc v x) := by
  classical
  cases s with
  | inl S =>
    change LinearIndependent F v ∧ S.val = Submodule.span F (Set.range v) at h
    obtain ⟨hi,he⟩ := h
    unfold layerStep
    dsimp only
    by_cases hm : x ∈ S.val
    · rw [dite_eq_left hm]
      change ¬ LinearIndependent F (Fin.snoc v x)
      intro hx
      exact (linearIndependent_finSnoc.1 hx).2 (he ▸ hm)
    · rw [dite_eq_right hm]
      change LinearIndependent F (Fin.snoc v x) ∧
        (S.val ⊔ Submodule.span F {x} : Submodule F (U × V)) =
          Submodule.span F (Set.range (Fin.snoc v x))
      refine ⟨hi.finSnoc (fun h => hm (he.symm ▸ h)), ?_⟩
      rw [Fin.range_snoc, Submodule.span_insert, he, sup_comm]
  | inr hd =>
    change ¬ LinearIndependent F v at h
    change ¬ LinearIndependent F (Fin.snoc v x)
    exact fun hx => h (linearIndependent_finSnoc.1 hx).1

theorem describes_run {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {n : Nat} (hn : Module.finrank F U = n) (a : Fin n → U) (x : Fin n → V)
    (read : Nat → (U × V)) (j : Nat) :
    describes (runLayers hn a x read j) (prefixRows (fun i => (a i,x i)) read j) := by
  induction j with
  | zero => exact describes_init hn a x
  | succ j ih => exact describes_step _ _ _ ih

theorem prefixRows_append {W : Type*} {n : Nat} (v : Fin n → W) (read : Nat → W)
    (j : Nat) :
    prefixRows v read j = Fin.append v (fun k : Fin j => read k.val) := by
  induction j with
  | zero =>
    funext k
    simp [prefixRows, Fin.append_right_nil _ _ rfl]
  | succ j ih =>
    rw [prefixRows, ih, ← Fin.append_snoc]
    congr 1
    funext k
    induction k using Fin.lastCases with
    | last => simp
    | cast k => simp

theorem prefixRows_comp_sum {W : Type*} {n t : Nat}
    (v : Fin n → W) (read : Nat → W) :
    prefixRows v read t ∘ (finSumFinEquiv : Fin n ⊕ Fin t ≃ Fin (n+t)) =
      Sum.elim v (fun k : Fin t => read k.val) := by
  rw [prefixRows_append]
  exact Fin.append_comp_sumElim

theorem encode_layered {t : Nat} {X Y Row Answer : Type*}
    (B : Fin (t + 1) → Type*) [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)]
    (b : Fin (t + 1) → Nat) (hb : ∀ k, Fintype.card (B k) ≤ b k)
    (read : Y → Fin t → Row) (target : X → Y → Answer)
    (init : X → B 0)
    (step : (k : Fin t) → B k.castSucc → Row → B k.succ)
    (out : B (Fin.last t) → Answer) (state : (k : Fin (t+1)) → X → Y → B k)
    (hi : ∀ x y, state 0 x y = init x)
    (hs : ∀ (k : Fin t) x y, state k.succ x y = step k (state k.castSucc x y) (read y k))
    (ho : ∀ x y, out (state (Fin.last t) x y) = target x y) :
    ∃ init' : X → Fin (b 0),
    ∃ step' : (k : Fin t) → Fin (b k.castSucc) → Row → Fin (b k.succ),
    ∃ out' : Fin (b (Fin.last t)) → Answer,
    ∃ state' : (k : Fin (t+1)) → X → Y → Fin (b k),
      (∀ x y, state' 0 x y = init' x) ∧
      (∀ (k : Fin t) x y, state' k.succ x y = step' k (state' k.castSucc x y) (read y k)) ∧
      (∀ x y, out' (state' (Fin.last t) x y) = target x y) := by
  classical
  let en (k : Fin (t+1)) (s : B k) : Fin (b k) := ((Fintype.equivFin (B k)) s).castLE (hb k)
  have he (k : Fin (t+1)) : Function.Injective (en k) :=
    (Fin.castLE_injective (hb k)).comp (Fintype.equivFin (B k)).injective
  let de (k : Fin (t+1)) := Function.invFun (en k)
  have hde (k : Fin (t+1)) (s : B k) : de k (en k s) = s :=
    Function.leftInverse_invFun (he k) s
  refine ⟨fun x => en 0 (init x),
    fun k s a => en k.succ (step k (de k.castSucc s) a),
    fun s => out (de (Fin.last t) s),
    fun k x y => en k (state k x y), ?_, ?_, ?_⟩
  · intro x y
    exact congrArg (en 0) (hi x y)
  · intro k x y
    simpa only [hde] using congrArg (en k.succ) (hs k x y)
  · intro x y
    simpa only [hde] using ho x y

theorem describes_live_iff {F U V : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] {n j : Nat} {R : Submodule F U}
    (s : layerState (V := V) R j) (v : Fin (n+j) → (U × V)) (h : describes s v) :
    (match s with | .inl _ => true | .inr _ => false) = true ↔ LinearIndependent F v := by
  cases s with
  | inl S =>
    exact iff_of_true rfl h.1
  | inr S =>
    exact iff_of_false Bool.false_ne_true h

theorem upper_det {n t : Nat}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (b : Fin (t+1) → Nat)
    (hb : ∀ j, Nat.card (layerState (V := Fin t → ZMod 2)
      (Submodule.span (ZMod 2) (Set.range A.row)) j.val) ≤ b j) :
    let F := ZMod 2
    let J := Fin n ⊕ Fin t
    let X := Matrix (Fin n) (Fin t) F
    let Y := Matrix (Fin t) J F
    let M : X → Y → Matrix J J F := fun x y =>
      Matrix.of (Sum.elim (fun i => Sum.elim (A i) (x i)) y)
    ∃ init : X → Fin (b 0),
    ∃ step : (j : Fin t) → Fin (b j.castSucc) → (J → F) → Fin (b j.succ),
    ∃ out : Fin (b (Fin.last t)) → F,
    ∃ state : (j : Fin (t+1)) → X → Y → Fin (b j),
      (∀ x y, state 0 x y = init x) ∧
      (∀ (j : Fin t) x y, state j.succ x y = step j (state j.castSucc x y) (y j)) ∧
      (∀ x y, out (state (Fin.last t) x y) = (M x y).det) := by
  classical
  intro F J X Y M
  let U := Fin n → F
  let V := Fin t → F
  let R : Submodule F U := Submodule.span F (Set.range A.row)
  let B (j : Fin (t+1)) := layerState (V := V) R j.val
  let e : (J → F) ≃ₗ[F] (U × V) := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin t) F F
  have hn : Module.finrank F U = n := by simp [U]
  let read (y : Y) (k : Nat) : U × V := if h : k < t then e (y ⟨k,h⟩) else 0
  let st (j : Fin (t+1)) (x : X) (y : Y) : B j :=
    runLayers hn A.row x (read y) j.val
  have hfin : Finite (Submodule F (U × V)) := Finite.of_injective
    (fun S : Submodule F (U × V) => (S : Set (U × V))) SetLike.coe_injective
  let (j : Fin (t+1)) : Fintype (B j) := by unfold B; exact Fintype.ofFinite _
  let (j : Fin (t+1)) : Nonempty (B j) := ⟨st j 0 0⟩
  have hcard (j : Fin (t+1)) : Fintype.card (B j) ≤ b j := by
    rw [← Nat.card_eq_fintype_card]
    exact hb j
  let emit : B (Fin.last t) → F := fun s => match s with | .inl _ => 1 | .inr _ => 0
  refine encode_layered B b hcard (fun y j => y j) (fun x y => (M x y).det)
    (layerInit hn A.row) (fun j s v => layerStep R j.val s (e v)) emit st
    (fun _ _ => rfl) ?_ ?_
  · intro j x y
    change layerStep R j.val (st j.castSucc x y) (read y j.val) = _
    rw [show read y j.val = e (y j) by simp [read, j.isLt]]
  · intro x y
    let p := prefixRows (fun i => (A.row i,x i)) (read y) t
    have H := describes_run hn A.row x (read y) t
    have heq : p ∘ (finSumFinEquiv : Fin n ⊕ Fin t ≃ Fin (n+t)) = e ∘ (M x y).row := by
      rw [show p = prefixRows (fun i => (A.row i,x i)) (read y) t from rfl, prefixRows_comp_sum]
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        change read y i.val = e (y i)
        simp [read, i.isLt]
    have hdet : LinearIndependent F p ↔ (M x y).det ≠ 0 := by
      rw [← linearIndependent_equiv (finSumFinEquiv : Fin n ⊕ Fin t ≃ Fin (n+t)), heq]
      have hE : LinearIndependent F (e ∘ (M x y).row) ↔ LinearIndependent F (M x y).row := e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)
      rw [hE, Matrix.linearIndependent_row_iff_isUnit,
        Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change emit (runLayers hn A.row x (read y) t) = _
    generalize hr : runLayers hn A.row x (read y) t = s at H ⊢
    cases s with
    | inl S =>
      have h := hdet.mp H.1
      change 1 = (M x y).det
      have hh : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
      exact (hh _ h).symm
    | inr S =>
      change 0 = (M x y).det
      exact (not_ne_iff.mp (fun h => H (hdet.mpr h))).symm

theorem card_layerState_matrix {n t : Nat}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (j : Nat) :
    let r := A.rank
    let d := n-r
    Nat.card (layerState (V := Fin t → ZMod 2)
      (Submodule.span (ZMod 2) (Set.range A.row)) j) =
      (if 0 < d ∨ 0 < j then 1 else 0) +
      ∑ i ∈ Finset.range (min d j+1),
        gauss 2 d i * gauss 2 t (d+j-i) * 2^((r+i)*(t-(d+j-i))) := by
  simpa [Matrix.rank_eq_finrank_span_row, ZMod.card] using
    (card_layerState (V := Fin t → ZMod 2) (Submodule.span (ZMod 2) (Set.range A.row)) j)
theorem injective_lift_with_kernel {F X Y Z : Type*} [Field F]
    [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] (A : X →ₗ[F] Y) (p : Z →ₗ[F] Y)
    (s : Y →ₗ[F] Z) (hs : p.comp s = LinearMap.id)
    (e : LinearMap.ker A →ₗ[F] LinearMap.ker p) (he : Function.Injective e) :
    ∃ B : X →ₗ[F] Z, p.comp B = A ∧ Function.Injective B := by
  let k := (LinearMap.ker A).subtype.leftInverse
  let B := s.comp A + ((LinearMap.ker p).subtype.comp e).comp k
  have hp (x : X) : p (B x) = A x := by
    change p (s (A x) + (e (k x)).val) = A x
    rw [map_add, show p (s (A x)) = A x from LinearMap.congr_fun hs (A x)]
    exact add_eq_left.mpr (e (k x)).property
  refine ⟨B, LinearMap.ext hp, LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 ?_)⟩
  intro x hx
  have hAx : A x = 0 := by rw [← hp x, hx, map_zero]
  let xK : LinearMap.ker A := ⟨x,hAx⟩
  have hk : k x = xK :=
    (LinearMap.ker A).subtype.leftInverse_apply_of_inj
      (LinearMap.ker A).ker_subtype xK
  have hB : B x = (e xK).val := by
    change s (A x) + (e (k x)).val = (e xK).val
    rw [hAx, map_zero, zero_add, hk]
  have hE : e xK = e 0 := by
    rw [map_zero]
    exact Subtype.ext (hB.symm.trans hx)
  exact congrArg Subtype.val (he hE)

noncomputable def extendCoordinates {F : Type*} [Field F] {m n : Nat} :
    (Fin m → F) →ₗ[F] (Fin n → F) where
  toFun x i := if h : i.val < m then x ⟨i.val,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i.val < m <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h : i.val < m <;> simp [h]

theorem extendCoordinates_injective {F : Type*} [Field F] {m n : Nat}
    (h : m ≤ n) : Function.Injective (extendCoordinates (F := F) (m := m) (n := n)) := by
  intro x y he
  funext i
  have hh := congrFun he (i.castLE h)
  simpa [extendCoordinates, i.isLt] using hh

theorem finite_dimensional_embedding {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (h : Module.finrank F U ≤ Module.finrank F V) :
    ∃ e : U →ₗ[F] V, Function.Injective e := by
  classical
  let bu := (Module.finBasis F U).equivFun
  let bv := (Module.finBasis F V).equivFun
  exact ⟨bv.symm.toLinearMap.comp (extendCoordinates.comp bu.toLinearMap),
    bv.symm.injective.comp ((extendCoordinates_injective h).comp bu.injective)⟩

theorem injective_lift_of_finrank {F X Y Z : Type*} [Field F]
    [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] [Module.Finite F Z]
    (A : X →ₗ[F] Y) (p : Z →ₗ[F] Y) (hp : Function.Surjective p)
    (h : Module.finrank F (LinearMap.ker A) ≤ Module.finrank F (LinearMap.ker p)) :
    ∃ B : X →ₗ[F] Z, p.comp B = A ∧ Function.Injective B := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  obtain ⟨e,he⟩ := finite_dimensional_embedding h
  exact injective_lift_with_kernel A p s hs e he

theorem exists_basis_with_prefix {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Finite V]
    {n j : Nat} {v : Fin n → V} (hv : LinearIndependent F v)
    (hd : Module.finrank F V = n + j) :
    ∃ b : Module.Basis (Fin n ⊕ Fin j) F V, ∀ i, b (Sum.inl i) = v i := by
  classical
  let e := Module.Basis.sumExtend hv
  let E := Module.Basis.sumExtendIndex hv
  let : Fintype E := Fintype.ofFinite E
  have hc : Fintype.card E = j := by
    have H := Module.finrank_eq_card_basis e
    change Module.finrank F V = Fintype.card (Fin n ⊕ E) at H
    rw [Fintype.card_sum, Fintype.card_fin, hd] at H
    exact (Nat.add_left_cancel H).symm
  let re := Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFinOfCardEq hc)
  refine ⟨e.reindex re, ?_⟩
  intro i
  simp [re, e, Module.Basis.sumExtend]
  rfl

theorem reachable_basis {F Y S : Type*} [Field F]
    [AddCommGroup Y] [Module F Y] [AddCommGroup S] [Module F S]
    [Module.Finite F S] [Finite S] {n j : Nat}
    (A : (Fin n → F) →ₗ[F] Y) (p : S →ₗ[F] Y)
    (hp : Function.Surjective p) (hd : Module.finrank F S = n+j)
    (h : Module.finrank F (LinearMap.ker A) ≤ Module.finrank F (LinearMap.ker p)) :
    ∃ b : Module.Basis (Fin n ⊕ Fin j) F S,
      ∀ i, p (b (Sum.inl i)) = A ((Pi.basisFun F (Fin n)) i) := by
  obtain ⟨B,hB,hi⟩ := injective_lift_of_finrank A p hp h
  have hind : LinearIndependent F (fun i => B (Pi.basisFun F (Fin n) i)) :=
    (Pi.basisFun F (Fin n)).linearIndependent.map' B (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨b,hb⟩ := exists_basis_with_prefix hind hd
  refine ⟨b, fun i => ?_⟩
  rw [hb]
  exact LinearMap.congr_fun hB _

theorem basis_of_fiberLive {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U] [Finite U]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Finite V]
    {n j : Nat} (hn : Module.finrank F U = n) (a : Fin n → U)
    (S : fiberLive (V := V) (Submodule.span F (Set.range a)) j) :
    ∃ b : Module.Basis (Fin n ⊕ Fin j) F S.val,
      ∀ i, (b (Sum.inl i) : U × V).1 = a i := by
  classical
  let R := Submodule.span F (Set.range a)
  let A0 : (Fin n → F) →ₗ[F] U := (Pi.basisFun F (Fin n)).constr F a
  have ha (i : Fin n) : A0 (Pi.basisFun F (Fin n) i) = a i := Module.Basis.constr_basis _ _ _ _
  have har : A0.range = R := by
    rw [← Submodule.map_top, ← (Pi.basisFun F (Fin n)).span_eq, Submodule.map_span, ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext ha)
  let p0 : S.val →ₗ[F] U := (LinearMap.fst F U V).comp S.val.subtype
  have hp0 : p0.range = S.val.map (LinearMap.fst F U V) := by
    dsimp [p0]
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let P := p0.range
  have hRP : R ≤ P := by
    change R ≤ p0.range
    rw [hp0]
    exact S.property.2.1
  let A : (Fin n → F) →ₗ[F] P := A0.codRestrict P (fun z => hRP (har ▸ LinearMap.mem_range_self A0 z))
  let p : S.val →ₗ[F] P := p0.rangeRestrict
  have ka : A.ker = A0.ker := by
    ext z
    simp only [LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have kp : p.ker = p0.ker := by
    ext z
    simp only [LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have Kaw := A0.finrank_range_add_finrank_ker
  have Kpw := p0.finrank_range_add_finrank_ker
  rw [har] at Kaw
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at Kaw
  have hdim : Module.finrank F S.val = n+j := S.property.1.trans (by rw [hn])
  rw [hdim, hp0] at Kpw
  have hbound : Module.finrank F (S.val.map (LinearMap.fst F U V)) ≤ Module.finrank F R + j := S.property.2.2
  obtain ⟨b,hb⟩ := reachable_basis A p (LinearMap.range_eq_top.mp p0.range_rangeRestrict) hdim (by rw [ka,kp]; omega)
  refine ⟨b, fun i => ?_⟩
  exact (congrArg Subtype.val (hb i)).trans (ha i)

theorem basis_span_by_prefix {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U] [Finite U]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Finite V]
    {n j : Nat} (hn : Module.finrank F U = n) (a : Fin n → U)
    (S : fiberLive (V := V) (Submodule.span F (Set.range a)) j) :
    ∃ (x : Fin n → V) (z : Fin j → U × V),
      LinearIndependent F (Sum.elim (fun i => (a i,x i)) z) ∧
      Submodule.span F (Set.range (Sum.elim (fun i => (a i,x i)) z)) = S.val := by
  obtain ⟨b,hb⟩ := basis_of_fiberLive hn a S
  let v : Fin n ⊕ Fin j → U × V := S.val.subtype ∘ b
  let x (i : Fin n) : V := (v (.inl i)).2
  let z (i : Fin j) := v (.inr i)
  have he : Sum.elim (fun i => (a i,x i)) z = v := by
    funext i
    cases i with
    | inl i => exact Prod.ext (hb i).symm rfl
    | inr i => rfl
  refine ⟨x,z,?_⟩
  rw [he]
  refine ⟨b.linearIndependent.map' S.val.subtype (LinearMap.ker_eq_bot.2 Subtype.val_injective),?_⟩
  change Submodule.span F (Set.range (S.val.subtype ∘ b)) = _
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem zero_prefix_dead {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V]
    {n j : Nat} (hn : Module.finrank F U = n) (a : Fin n → U)
    (h : 0 < Module.finrank F U - Module.finrank F (Submodule.span F (Set.range a)) ∨ 0 < j) :
    ¬ LinearIndependent F (Sum.elim (fun i => (a i, (0 : V))) (fun _ : Fin j => (0 : U × V))) := by
  intro hi
  rcases h with hr | hj
  · have H := hi.comp (Sum.inl : Fin n → Fin n ⊕ Fin j) Sum.inl_injective
    have H' : LinearIndependent F ((LinearMap.inl F U V) ∘ a) := H
    have ha := ((LinearMap.inl F U V).linearIndependent_iff
      (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)).mp H'
    have hdim := finrank_span_eq_card ha
    rw [Fintype.card_fin] at hdim
    omega
  · exact hi.ne_zero (Sum.inr ⟨0,hj⟩) rfl

end K61171

open Submodule

namespace Sep61171

theorem suffix_separator_complement {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (S T : Submodule F V)
    (h : ¬ T ≤ S) : ∃ W : Submodule F V, IsCompl S W ∧ ¬ Disjoint T W := by
  classical
  have E : ∃ v : V, v ∈ T ∧ v ∉ S := by
    by_contra hn
    apply h
    intro v hv
    by_contra hnS
    exact hn ⟨v, hv, hnS⟩
  obtain ⟨v, hvT, hvS⟩ := E
  obtain ⟨W, hW, hC⟩ := (Submodule.disjoint_span_singleton_of_notMem hvS).symm.exists_isCompl
  refine ⟨W, hC.symm, ?_⟩
  intro hd
  have hv : v = 0 := Submodule.disjoint_def.mp hd v hvT
    (hW (Submodule.subset_span (Set.mem_singleton v)))
  exact hvS (hv ▸ S.zero_mem)

theorem suffix_separator {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {L m : ℕ} (hV : Module.finrank F V = L + m)
    (h1 h2 : Fin L → V)
    (h1v : LinearIndependent F h1) (h2v : LinearIndependent F h2)
    (hne : Submodule.span F (Set.range h1) ≠ Submodule.span F (Set.range h2)) :
    ∃ z : Fin m → V,
      (LinearIndependent F (Sum.elim h1 z) ∧ ¬ LinearIndependent F (Sum.elim h2 z)) ∨
      (LinearIndependent F (Sum.elim h2 z) ∧ ¬ LinearIndependent F (Sum.elim h1 z)) := by
  classical
  set S := Submodule.span F (Set.range h1) with hS
  set T := Submodule.span F (Set.range h2) with hT
  have hSdim : Module.finrank F S = L := by
    rw [hS, finrank_span_eq_card h1v, Fintype.card_fin]
  have hTdim : Module.finrank F T = L := by
    rw [hT, finrank_span_eq_card h2v, Fintype.card_fin]
  have key : ∀ (hA hB : Fin L → V), LinearIndependent F hA → LinearIndependent F hB →
      ¬ Submodule.span F (Set.range hB) ≤ Submodule.span F (Set.range hA) →
      ∃ z : Fin m → V,
        LinearIndependent F (Sum.elim hA z) ∧ ¬ LinearIndependent F (Sum.elim hB z) := by
    intro hA hB hAv hBv hdis
    let A := Submodule.span F (Set.range hA)
    let B := Submodule.span F (Set.range hB)
    have hAdim : Module.finrank F A = L := by
      change Module.finrank F (Submodule.span F (Set.range hA)) = L
      rw [finrank_span_eq_card hAv, Fintype.card_fin]
    obtain ⟨W, hW, hnd⟩ := suffix_separator_complement A B hdis
    have hWdim : Module.finrank F W = m := by
      have h := Submodule.finrank_add_eq_of_isCompl hW
      rw [hAdim, hV] at h
      omega
    let b := Module.finBasisOfFinrankEq F W hWdim
    let z : Fin m → V := fun i => (b i : V)
    have hzli : LinearIndependent F z := by
      exact b.linearIndependent.map' W.subtype W.ker_subtype
    have hzspan : Submodule.span F (Set.range z) = W := by
      have h1 : Submodule.map W.subtype
          (Submodule.span F (Set.range (fun i => b i))) = Submodule.span F (Set.range z) := by
        rw [Submodule.map_span]
        congr 1
        ext v
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [← h1, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    refine ⟨z, ?_, ?_⟩
    · apply LinearIndependent.sum_type hAv hzli
      rw [show Submodule.span F (Set.range hA) = A from rfl, hzspan]
      exact hW.disjoint
    · intro hli
      have hd := (linearIndependent_sum.mp hli).2.2
      have hd' : Disjoint B W := by
        simpa [B, Function.comp_def, Sum.elim_inl, hzspan] using hd
      exact hnd hd'
  by_cases hTS : T ≤ S
  · have hST : ¬ S ≤ T := by
      intro hle
      exact hne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hSdim, hTdim]))
    obtain ⟨z, hz1, hz2⟩ := key h2 h1 h2v h1v (by simpa [hS, hT] using hST)
    exact ⟨z, Or.inr ⟨hz1, hz2⟩⟩
  · obtain ⟨z, hz1, hz2⟩ := key h1 h2 h1v h2v (by simpa [hS, hT] using hTS)
    exact ⟨z, Or.inl ⟨hz1, hz2⟩⟩

end Sep61171

namespace Sep61171

theorem det_ne_zero_of_linearIndependent_row {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F)
    (h : LinearIndependent F M.row) : M.det ≠ 0 := by
  have hu : IsUnit M := (Matrix.linearIndependent_row_iff_isUnit (A := M)).mp h
  have hud : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det (A := M)).mp hu
  exact hud.ne_zero

theorem det_eq_zero_of_not_linearIndependent_row {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F)
    (h : ¬ LinearIndependent F M.row) : M.det = 0 := by
  by_contra hd
  have hud : IsUnit M.det := isUnit_iff_ne_zero.mpr hd
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det (A := M)).mpr hud
  exact h ((Matrix.linearIndependent_row_iff_isUnit (A := M)).mpr hu)

end Sep61171

namespace Sep61171

theorem suffix_det_separator {F J : Type*} [Field F] [Fintype J] [DecidableEq J]
    {L m : ℕ} (e : J ≃ Fin L ⊕ Fin m) (hcard : Fintype.card J = L + m)
    (h1 h2 : Fin L → (J → F))
    (h1v : LinearIndependent F h1) (h2v : LinearIndependent F h2)
    (hne : Submodule.span F (Set.range h1) ≠ Submodule.span F (Set.range h2)) :
    ∃ z : Fin m → (J → F),
      ((Matrix.of (fun i j => Sum.elim h1 z (e i) j)).det ≠ 0 ∧
       (Matrix.of (fun i j => Sum.elim h2 z (e i) j)).det = 0) ∨
      ((Matrix.of (fun i j => Sum.elim h2 z (e i) j)).det ≠ 0 ∧
       (Matrix.of (fun i j => Sum.elim h1 z (e i) j)).det = 0) := by
  classical
  have hV : Module.finrank F (J → F) = L + m := by
    rw [Module.finrank_fintype_fun_eq_card, hcard]
  obtain ⟨z, hz | hz⟩ := suffix_separator (V := J → F) hV h1 h2 h1v h2v hne
  · refine ⟨z, Or.inl ⟨?_, ?_⟩⟩
    · apply det_ne_zero_of_linearIndependent_row
      exact hz.1.comp e e.injective
    · apply det_eq_zero_of_not_linearIndependent_row
      intro h
      have : LinearIndependent F (Sum.elim h2 z) := by
        simpa [Function.comp_def] using h.comp e.symm e.symm.injective
      exact hz.2 this
  · refine ⟨z, Or.inr ⟨?_, ?_⟩⟩
    · apply det_ne_zero_of_linearIndependent_row
      exact hz.1.comp e e.injective
    · apply det_eq_zero_of_not_linearIndependent_row
      intro h
      have : LinearIndependent F (Sum.elim h1 z) := by
        simpa [Function.comp_def] using h.comp e.symm e.symm.injective
      exact hz.2 this

end Sep61171

namespace K61171

theorem equal_later_states {t : Nat} {Row : Type}
    {B : Fin (t + 1) → Type}
    (step : (k : Fin t) → B k.castSucc → Row → B k.succ)
    (a b : (k : Fin (t + 1)) → B k) (x y : Fin t → Row)
    (ha : ∀ k : Fin t, a k.succ = step k (a k.castSucc) (x k))
    (hb : ∀ k : Fin t, b k.succ = step k (b k.castSucc) (y k))
    (j : Fin (t + 1)) (h : a j = b j)
    (hs : ∀ k : Fin t, j.val ≤ k.val → x k = y k) :
    a (Fin.last t) = b (Fin.last t) := by
  have H (m : Nat) (hm : j.val ≤ m) :
      ∀ ht : m < t + 1,
        a (⟨m, ht⟩ : Fin (t + 1)) = b (⟨m, ht⟩ : Fin (t + 1)) := by
    induction hm with
    | refl =>
      intro ht
      exact h
    | @step m hjm ih =>
      intro ht
      let k : Fin t := ⟨m, Nat.lt_of_succ_lt_succ ht⟩
      change a k.succ = b k.succ
      rw [ha k, hb k, hs k hjm]
      exact congrArg (fun s => step k s (y k)) (ih k.castSucc.isLt)
  exact H t (Nat.le_of_lt_succ j.isLt) (Nat.lt_succ_self t)

theorem equal_earlier_states {t : Nat} {Row : Type*}
    {B : Fin (t + 1) → Type*}
    (step : (k : Fin t) → B k.castSucc → Row → B k.succ)
    (a b : (k : Fin (t + 1)) → B k) (x y : Fin t → Row)
    (ha : ∀ k : Fin t, a k.succ = step k (a k.castSucc) (x k))
    (hb : ∀ k : Fin t, b k.succ = step k (b k.castSucc) (y k))
    (h0 : a 0 = b 0) (j : Fin (t + 1))
    (hp : ∀ k : Fin t, k.val < j.val → x k = y k) :
    a j = b j := by
  have H (m : Nat) (hm : m ≤ j.val) :
      ∀ ht : m < t + 1, a ⟨m,ht⟩ = b ⟨m,ht⟩ := by
    induction m with
    | zero => intro ht; exact h0
    | succ m ih =>
      intro ht
      let k : Fin t := ⟨m, by omega⟩
      change a k.succ = b k.succ
      rw [ha k, hb k, hp k (show k.val < j.val from hm)]
      exact congrArg (fun s => step k s (y k)) (ih (Nat.le_of_succ_le hm) k.castSucc.isLt)
  exact H j.val le_rfl j.isLt

theorem lower_by_distinguishable {t : Nat} {X Y Row Answer C : Type}
    {b : Fin (t+1) → Nat}
    (read : Y → Fin t → Row) (target : X → Y → Answer)
    (init : X → Fin (b 0))
    (step : (k : Fin t) → Fin (b k.castSucc) → Row → Fin (b k.succ))
    (out : Fin (b (Fin.last t)) → Answer)
    (state : (k : Fin (t+1)) → X → Y → Fin (b k))
    (hi : ∀ x y, state 0 x y = init x)
    (hs : ∀ (k : Fin t) x y, state k.succ x y = step k (state k.castSucc x y) (read y k))
    (ho : ∀ x y, out (state (Fin.last t) x y) = target x y)
    (j : Fin (t+1)) (x : C → X) (y : C → Y)
    (sep : ∀ ⦃a b : C⦄, a ≠ b → ∃ u v : Y,
      (∀ k : Fin t, k.val < j.val → read (y a) k = read u k) ∧
      (∀ k : Fin t, k.val < j.val → read (y b) k = read v k) ∧
      (∀ k : Fin t, j.val ≤ k.val → read u k = read v k) ∧
      target (x a) u ≠ target (x b) v) :
    Nat.card C ≤ b j := by
  let f (c : C) := state j (x c) (y c)
  have he : Function.Injective f := by
    intro a b hab
    by_contra hn
    obtain ⟨u,v,hu,hv,ht,hneq⟩ := sep hn
    have Ku : state j (x a) (y a) = state j (x a) u :=
      equal_earlier_states step (fun k => state k _ _) (fun k => state k _ _) _ _ (fun k => hs k _ _) (fun k => hs k _ _)
        ((hi _ _).trans (hi _ _).symm) j hu
    have Kv : state j (x b) (y b) = state j (x b) v :=
      equal_earlier_states step (fun k => state k _ _) (fun k => state k _ _) _ _ (fun k => hs k _ _) (fun k => hs k _ _)
        ((hi _ _).trans (hi _ _).symm) j hv
    have K := equal_later_states step (fun k => state k (x a) u) (fun k => state k (x b) v)
      (read u) (read v) (fun k => hs k _ _) (fun k => hs k _ _) j
      (Ku.symm.trans (hab.trans Kv)) ht
    exact hneq ((ho _ _).symm.trans ((congrArg out K).trans (ho _ _)))
  simpa using Nat.card_le_card_of_injective f he

end K61171

namespace K61171

def glueRows {W : Type*} {j t : Nat} (hjt : j ≤ t)
    (u : Fin j → W) (v : Fin (t-j) → W) : Fin t → W :=
  fun i => if h : i.val < j then u ⟨i.val,h⟩ else v ⟨i.val-j, by omega⟩

theorem glueRows_prefix {W : Type*} {j t : Nat} (hjt : j ≤ t)
    (u : Fin j → W) (v₁ v₂ : Fin (t-j) → W) (i : Fin t) (h : i.val < j) :
    glueRows hjt u v₁ i = glueRows hjt u v₂ i := by
  simp [glueRows, h]

theorem glueRows_suffix {W : Type*} {j t : Nat} (hjt : j ≤ t)
    (u₁ u₂ : Fin j → W) (v : Fin (t-j) → W) (i : Fin t) (h : j ≤ i.val) :
    glueRows hjt u₁ v i = glueRows hjt u₂ v i := by
  simp [glueRows, show ¬ i.val < j by omega]

theorem glueRows_independent_iff {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    {j t n : Nat} (hjt : j ≤ t) (a : Fin n → U × V)
    (z : Fin j → U × V) (w : Fin (t-j) → U × V) :
    LinearIndependent F (Sum.elim a (glueRows hjt z w)) ↔
      LinearIndependent F (Sum.elim (Sum.elim a z) w) := by
  let e1 : Fin j ⊕ Fin (t-j) ≃ Fin t :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hjt))
  let e : (Fin n ⊕ Fin j) ⊕ Fin (t-j) ≃ Fin n ⊕ Fin t :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) e1)
  have he : Sum.elim a (glueRows hjt z w) ∘ e = Sum.elim (Sum.elim a z) w := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · change glueRows hjt z w (e1 (.inl i)) = z i
      have hh : (e1 (.inl i)).val = i.val := by simp [e1, finSumFinEquiv_apply_left]
      simp [glueRows, hh, i.isLt]
    · change glueRows hjt z w (e1 (.inr i)) = w i
      have hh : (e1 (.inr i)).val = j+i.val := by simp [e1, finSumFinEquiv_apply_right]
      simp [glueRows, hh]
  exact (linearIndependent_equiv' e he).symm

theorem extend_alive {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [Module.Finite F W] {L : Type*} [Fintype L] {m : Nat}
    (hd : Module.finrank F W = Fintype.card L + m)
    (h : L → W) (hi : LinearIndependent F h) :
    ∃ z : Fin m → W, LinearIndependent F (Sum.elim h z) := by
  let S := Submodule.span F (Set.range h)
  obtain ⟨W', hW'⟩ := S.exists_isCompl
  have H := Submodule.finrank_add_eq_of_isCompl hW'
  have hS : Module.finrank F S = Fintype.card L := finrank_span_eq_card hi
  rw [hS, hd] at H
  let b := Module.finBasisOfFinrankEq F W' (show Module.finrank F W' = m by omega)
  let z : Fin m → W := W'.subtype ∘ b
  have hz : Submodule.span F (Set.range z) = W' := by
    change Submodule.span F (Set.range (W'.subtype ∘ b)) = W'
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨z, LinearIndependent.sum_type hi (b.linearIndependent.map' W'.subtype W'.ker_subtype)
    (by rw [hz]; exact hW'.disjoint)⟩

theorem lower_det {n t : Nat}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (b : Fin (t+1) → Nat) :
    let F := ZMod 2
    let J := Fin n ⊕ Fin t
    let X := Matrix (Fin n) (Fin t) F
    let Y := Matrix (Fin t) J F
    let M : X → Y → Matrix J J F := fun x y =>
      Matrix.of (Sum.elim (fun i => Sum.elim (A i) (x i)) y)
    (∃ init : X → Fin (b 0),
    ∃ step : (j : Fin t) → Fin (b j.castSucc) → (J → F) → Fin (b j.succ),
    ∃ out : Fin (b (Fin.last t)) → F,
    ∃ state : (j : Fin (t+1)) → X → Y → Fin (b j),
      (∀ x y, state 0 x y = init x) ∧
      (∀ (j : Fin t) x y, state j.succ x y = step j (state j.castSucc x y) (y j)) ∧
      (∀ x y, out (state (Fin.last t) x y) = (M x y).det)) →
    ∀ j, Nat.card (layerState (V := Fin t → F)
      (Submodule.span F (Set.range A.row)) j.val) ≤ b j := by
  classical
  intro F J X Y M hm j
  obtain ⟨init,step,out,state,hi,hs,ho⟩ := hm
  let U := Fin n → F
  let V := Fin t → F
  let R : Submodule F U := Submodule.span F (Set.range A.row)
  let C := layerState (V := V) R j.val
  let e : (J → F) ≃ₗ[F] (U × V) := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin t) F F
  let hpre (x : X) (z : Fin j.val → U × V) : Fin n ⊕ Fin j.val → U × V :=
    Sum.elim (fun i => (A.row i,x i)) z
  have hn : Module.finrank F U = n := by simp [U]
  have hjt : j.val ≤ t := Nat.le_of_lt_succ j.isLt
  have reps : ∀ c : C, ∃ (x : X) (z : Fin j.val → U × V),
      match c with
      | .inl S => LinearIndependent F (hpre x z) ∧ Submodule.span F (Set.range (hpre x z)) = S.val
      | .inr _ => ¬ LinearIndependent F (hpre x z) := by
    intro c
    cases c with
    | inl S => exact basis_span_by_prefix hn A.row S
    | inr h => exact ⟨0, 0, zero_prefix_dead hn A.row h.down⟩
  choose x z hz using reps
  let splice (p : Fin j.val → U × V) (w : Fin (t-j.val) → U × V) : Y :=
    Matrix.of (e.symm ∘ glueRows hjt p w)
  let y (c : C) := splice (z c) 0
  have rankW : Module.finrank F (U × V) = (n+j.val)+(t-j.val) := by
    simp [Module.finrank_prod, U, V]
    omega
  have hdet (c : C) (w : Fin (t-j.val) → U × V) :
      (M (x c) (splice (z c) w)).det ≠ 0 ↔
      LinearIndependent F (Sum.elim (hpre (x c) (z c)) w) := by
    let N := M (x c) (splice (z c) w)
    change N.det ≠ 0 ↔ _
    have hrow : e ∘ N.row = Sum.elim (fun i => (A.row i,x c i)) (glueRows hjt (z c) w) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        change e (e.symm (glueRows hjt (z c) w i)) = _
        exact e.apply_symm_apply _
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
    rw [← e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)]
    change LinearIndependent F (e ∘ N.row) ↔ _
    rw [hrow]
    exact glueRows_independent_iff hjt _ _ _
  have splitRep (c d : C) (hcd : c ≠ d) :
      ∃ w : Fin (t-j.val) → U × V,
        (LinearIndependent F (Sum.elim (hpre (x c) (z c)) w) ∧
          ¬ LinearIndependent F (Sum.elim (hpre (x d) (z d)) w)) ∨
        (LinearIndependent F (Sum.elim (hpre (x d) (z d)) w) ∧
          ¬ LinearIndependent F (Sum.elim (hpre (x c) (z c)) w)) := by
    cases c with
    | inl Sc =>
      have hc := hz (.inl Sc)
      cases d with
      | inl Sd =>
        have hd := hz (.inl Sd)
        let v₁ := hpre (x (.inl Sc)) (z (.inl Sc))
        let v₂ := hpre (x (.inl Sd)) (z (.inl Sd))
        let k : Fin (n+j.val) ≃ Fin n ⊕ Fin j.val := finSumFinEquiv.symm
        have hc' : LinearIndependent F (v₁ ∘ k) := hc.1.comp k k.injective
        have hd' : LinearIndependent F (v₂ ∘ k) := hd.1.comp k k.injective
        have spans (v : Fin n ⊕ Fin j.val → U × V) :
            Set.range (v ∘ k) = Set.range v := k.surjective.range_comp v
        have hnsp : Submodule.span F (Set.range (v₁ ∘ k)) ≠
            Submodule.span F (Set.range (v₂ ∘ k)) := by
          rw [spans, spans, show Submodule.span F (Set.range v₁) = Sc.val from hc.2,
            show Submodule.span F (Set.range v₂) = Sd.val from hd.2]
          exact fun H => hcd (congrArg Sum.inl (Subtype.ext H))
        obtain ⟨w, hw⟩ := Sep61171.suffix_separator rankW (v₁ ∘ k) (v₂ ∘ k) hc' hd' hnsp
        have reindex (v : Fin n ⊕ Fin j.val → U × V) :
            LinearIndependent F (Sum.elim (v ∘ k) w) ↔ LinearIndependent F (Sum.elim v w) := by
          apply linearIndependent_equiv' (Equiv.sumCongr k (Equiv.refl _))
          funext i
          cases i <;> rfl
        rw [reindex, reindex] at hw
        exact ⟨w,hw⟩
      | inr hd =>
        have hd' := hz (.inr hd)
        obtain ⟨w,hw⟩ := extend_alive (by simpa using rankW) _ hc.1
        exact ⟨w,Or.inl ⟨hw,fun h => hd' ((linearIndependent_sum.mp h).1)⟩⟩
    | inr hc =>
      have hc' := hz (.inr hc)
      cases d with
      | inl Sd =>
        have hd := hz (.inl Sd)
        obtain ⟨w,hw⟩ := extend_alive (by simpa using rankW) _ hd.1
        exact ⟨w,Or.inr ⟨hw,fun h => hc' ((linearIndependent_sum.mp h).1)⟩⟩
      | inr hd => exact (hcd (congrArg Sum.inr (Subsingleton.elim hc hd))).elim
  change Nat.card C ≤ b j
  refine lower_by_distinguishable (fun y k => y k) (fun x y => (M x y).det)
    init step out state hi hs ho j x y ?_
  intro c d hcd
  obtain ⟨w, hw⟩ := splitRep c d hcd
  refine ⟨splice (z c) w, splice (z d) w, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact congrArg e.symm (glueRows_prefix hjt (z c) 0 w k hk)
  · intro k hk
    exact congrArg e.symm (glueRows_prefix hjt (z d) 0 w k hk)
  · intro k hk
    exact congrArg e.symm (glueRows_suffix hjt (z c) (z d) w k hk)
  · rcases hw with hw | hw
    · have h1 := (hdet c w).mpr hw.1
      have h2 := not_ne_iff.mp (fun h => hw.2 ((hdet d w).mp h))
      exact fun he => h1 (he.trans h2)
    · have h1 := (hdet d w).mpr hw.1
      have h2 := not_ne_iff.mp (fun h => hw.2 ((hdet c w).mp h))
      exact fun he => h1 (he.symm.trans h2)

end K61171

open Matrix

namespace Scratch61171

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have h01 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h01 with h | h
  · left; exact ZMod.val_injective 2 (by simpa [h])
  · right
    have hv1 : (1 : ZMod 2).val = 1 := by decide
    exact ZMod.val_injective 2 (by simpa [h, hv1])

lemma sign_smul_zmod2 {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (x : ZMod 2) :
    Equiv.Perm.sign σ • x = x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]; simp
  · rw [h]; simp [show (-1 : ZMod 2) = 1 by decide]

lemma prod_eq_ite {ι : Type*} [Fintype ι] (M : Matrix ι ι (ZMod 2)) (σ : Equiv.Perm ι) :
    (∏ i, M (σ i) i) = (if ∀ i, M (σ i) i ≠ 0 then 1 else 0) := by
  have hfac : ∀ i, M (σ i) i = (if M (σ i) i ≠ 0 then 1 else 0) := by
    intro i
    by_cases h : M (σ i) i = 0
    · simp [h]
    · have h1 : M (σ i) i = 1 := by
        rcases zmod2_eq_zero_or_one (M (σ i) i) with h0 | h1
        · exact absurd h0 h
        · exact h1
      split_ifs with h'
      · exact h1
      · exact absurd h h'
  calc
    (∏ i, M (σ i) i) = ∏ i, (if M (σ i) i ≠ 0 then 1 else 0) := by
      exact Finset.prod_congr rfl (fun i _ => hfac i)
    _ = (if ∀ i, M (σ i) i ≠ 0 then 1 else 0) := by
      rw [Finset.prod_boole]
      simp

lemma card_filter_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) :
    (Finset.univ.filter (fun π : Equiv.Perm ι => ∀ i, M i (π i) ≠ 0)).card =
    (Finset.univ.filter (fun σ : Equiv.Perm ι => ∀ i, M (σ i) i ≠ 0)).card := by
  classical
  refine Finset.card_bij (fun π _ => π⁻¹) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro i
    simpa using hπ (π⁻¹ i)
  · intro π1 _ π2 _ h
    simpa using congrArg Inv.inv h
  · intro σ hσ
    refine ⟨σ⁻¹, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro i
    simpa using hσ (σ⁻¹ i)

lemma det_eq_card_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 2)) :
    M.det = ((Finset.univ.filter (fun π : Equiv.Perm ι => ∀ i, M i (π i) ≠ 0)).card : ZMod 2) := by
  classical
  rw [Matrix.det_apply]
  simp_rw [sign_smul_zmod2]
  simp_rw [prod_eq_ite]
  rw [Finset.sum_boole]
  exact congrArg (fun n : ℕ => (n : ZMod 2)) (card_filter_inv M).symm

end Scratch61171

namespace Bridge

open Matrix
open Scratch61171

def block {n t : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Matrix (Fin n) (Fin t) (ZMod 2))
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) (ZMod 2)) :
    Matrix (Fin n ⊕ Fin t) (Fin n ⊕ Fin t) (ZMod 2) :=
  Matrix.of (fun i j =>
    Sum.elim (fun u => Sum.elim (fun v => A u v) (fun v => x u v) j)
      (fun u => y u j) i)

lemma obs_eq_filter {n t : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Matrix (Fin n) (Fin t) (ZMod 2))
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) (ZMod 2))
    (π : Equiv.Perm (Fin n ⊕ Fin t)) :
    (∀ i : Fin n ⊕ Fin t,
      Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => A u v ≠ 0)
        (fun v : Fin t => x u v ≠ 0) (π i))
        (fun u : Fin t => y u (π i) ≠ 0) i)
    ↔ ∀ i : Fin n ⊕ Fin t, block A x y i (π i) ≠ 0 := by
  constructor
  · intro h i
    rcases i with u | u
    · rcases hπ : π (Sum.inl u) with v | v
      · have := h (Sum.inl u); rw [hπ] at this; simpa [block] using this
      · have := h (Sum.inl u); rw [hπ] at this; simpa [block] using this
    · have := h (Sum.inr u); simpa [block] using this
  · intro h i
    rcases i with u | u
    · rcases hπ : π (Sum.inl u) with v | v
      · have := h (Sum.inl u); rw [hπ] at this; simpa [block] using this
      · have := h (Sum.inl u); rw [hπ] at this; simpa [block] using this
    · have := h (Sum.inr u); simpa [block] using this

lemma obs_eq_det {n t : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Matrix (Fin n) (Fin t) (ZMod 2))
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) (ZMod 2)) :
    ((@Finset.filter _ (fun π : Equiv.Perm (Fin n ⊕ Fin t) =>
      ∀ i : Fin n ⊕ Fin t,
        Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => A u v ≠ 0)
          (fun v : Fin t => x u v ≠ 0) (π i))
          (fun u : Fin t => y u (π i) ≠ 0) i) (Classical.decPred _) Finset.univ).card : ZMod 2)
    = (block A x y).det := by
  classical
  rw [det_eq_card_perm]
  apply congrArg (fun n : ℕ => (n : ZMod 2))
  apply congrArg Finset.card
  apply Finset.ext
  intro π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact obs_eq_filter A x y π

end Bridge

namespace K61171

theorem verified_61171 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ n t : Nat,
      let I := Fin n
      let T := Fin t
      let J := I ⊕ T
      let F := ZMod 2
      let X := Matrix I T F
      let Y := Matrix T J F
      ∀ A : Matrix I I F,
        let obs : Matrix X Y F := Matrix.of (fun x y =>
          ((Finset.univ.filter (fun π : Equiv.Perm J => ∀ i : J,
            Sum.elim (fun u : I => Sum.elim (fun v : I => A u v ≠ 0)
              (fun v : T => x u v ≠ 0) (π i))
              (fun u : T => y u (π i) ≠ 0) i)).card : F))
        let r := A.rank
        let d := n-r
        let gauss := fun N k : Nat =>
          if k ≤ N then
            (∏ l : Fin k, (2^N - 2^l.val : Nat)) / (∏ l : Fin k, (2^k - 2^l.val : Nat))
          else 0
        let width := fun j : Nat =>
          (if 0 < d ∨ 0 < j then 1 else 0) +
          ∑ i ∈ Finset.range (min d j + 1),
            gauss d i * gauss t (d+j-i) * 2^((r+i)*(t-(d+j-i)))
        ∀ b : Fin (t+1) → Nat,
          ((∃ init : X → Fin (b 0),
            ∃ step : (j : Fin t) → Fin (b j.castSucc) → (J → F) → Fin (b j.succ),
            ∃ out : Fin (b (Fin.last t)) → F,
            ∃ state : (j : Fin (t+1)) → X → Y → Fin (b j),
              (∀ x y, state 0 x y = init x) ∧
              (∀ (j : Fin t) x y, state j.succ x y =
                step j (state j.castSucc x y) (y j)) ∧
              (∀ x y, out (state (Fin.last t) x y) = obs x y)) ↔
            ∀ j : Fin (t+1), width j.val ≤ b j) := by
  classical
  intro n t I T J F X Y A obs r d g width b
  let M : X → Y → Matrix J J F := fun x y =>
    Matrix.of (Sum.elim (fun i => Sum.elim (A i) (x i)) y)
  have hblock (x : X) (y : Y) : Bridge.block A x y = M x y := by
    ext i k
    cases i <;> cases k <;> rfl
  have he (x : X) (y : Y) : obs x y = (M x y).det := by
    conv_rhs => rw [← hblock x y, Scratch61171.det_eq_card_perm]
    dsimp only [obs, Matrix.of_apply]
    apply congrArg (fun m : Nat => (m : F))
    apply congrArg Finset.card
    apply Finset.ext
    intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Bridge.obs_eq_filter A x y π
  have hc (j : Fin (t+1)) :
      Nat.card (layerState (V := Fin t → F) (Submodule.span F (Set.range A.row)) j.val) =
        width j.val := by
    rw [card_layerState_matrix (t := t) A j.val]
    dsimp only [width, r, d, g]
    congr 1
    · split_ifs <;> rfl
    · apply Finset.sum_congr rfl
      intro i _
      unfold gauss
      split_ifs <;> rfl
  constructor
  · rintro ⟨ini,stp,ou,st,h0,hstep,hout⟩ j
    exact le_of_eq_of_le (hc j).symm
      (lower_det A b ⟨ini,stp,ou,st,h0,hstep,fun x y => (hout x y).trans (he x y)⟩ j)
  · intro hw
    obtain ⟨ini,stp,ou,st,h0,hstep,hout⟩ :=
      upper_det A b (fun j => le_of_eq_of_le (hc j) (hw j))
    exact ⟨ini,stp,ou,st,h0,hstep,fun x y => (hout x y).trans (he x y).symm⟩

end K61171

end PEqualNP.Outside.L_meta_61171

theorem PEqualNP.Outside.L_meta_61171 :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n t : Nat,
  let I := Fin n
  let T := Fin t
  let J := I ⊕ T
  let F := ZMod 2
  let X := Matrix I T F
  let Y := Matrix T J F
  ∀ A : Matrix I I F,
    let obs : Matrix X Y F := Matrix.of (fun x y =>
      ((Finset.univ.filter (fun π : Equiv.Perm J => ∀ i : J,
        Sum.elim (fun u : I => Sum.elim (fun v : I => A u v ≠ 0)
          (fun v : T => x u v ≠ 0) (π i))
          (fun u : T => y u (π i) ≠ 0) i)).card : F))
    let r := A.rank
    let d := n-r
    let gauss := fun N k : Nat =>
      if k ≤ N then
        (∏ l : Fin k, (2^N - 2^l.val : Nat)) / (∏ l : Fin k, (2^k - 2^l.val : Nat))
      else 0
    let width := fun j : Nat =>
      (if 0 < d ∨ 0 < j then 1 else 0) +
      ∑ i ∈ Finset.range (min d j + 1),
        gauss d i * gauss t (d+j-i) * 2^((r+i)*(t-(d+j-i)))
    ∀ b : Fin (t+1) → Nat,
      ((∃ init : X → Fin (b 0),
        ∃ step : (j : Fin t) → Fin (b j.castSucc) → (J → F) → Fin (b j.succ),
        ∃ out : Fin (b (Fin.last t)) → F,
        ∃ state : (j : Fin (t+1)) → X → Y → Fin (b j),
          (∀ x y, state 0 x y = init x) ∧
          (∀ (j : Fin t) x y, state j.succ x y =
            step j (state j.castSucc x y) (y j)) ∧
          (∀ x y, out (state (Fin.last t) x y) = obs x y)) ↔
        ∀ j : Fin (t+1), width j.val ≤ b j)) := by
  exact PEqualNP.Outside.L_meta_61171.K61171.verified_61171

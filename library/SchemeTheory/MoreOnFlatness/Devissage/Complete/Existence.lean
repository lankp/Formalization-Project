/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Germs.FiberLocalRingDimension
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Join
public import SchemeTheory.MoreOnFlatness.Devissage.EtaleNeighborhoodOneStep
public import SchemeTheory.MoreOnFlatness.Devissage.Glueing
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.FreeMap
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic

/-!
# Complete dévissages after elementary étale neighbourhoods

Let $f : X → S$ be locally of finite type, let $F$ be a quasi-coherent $\mathcal O_X$-module of
finite type and let $x$ be a point of $X$ over $s$. There are elementary étale neighbourhoods
$(X', x') → (X, x)$ and $(S', s') → (S, s)$ and a morphism $X' → S'$ over $f$ that maps $x'$ to $s'$
such that the inverse image of $F$ on $X'$ has a complete dévissage over $S'$ at $x'$.

## Main definitions

* `AlgebraicGeometry.HasEtaleNeighborhoodCompleteDevissageAt`: the existence of such neighbourhoods
* `AlgebraicGeometry.fiberSupportDim`: the dimension of the support of $F$ on the fibre of $f$
  through $x$

## Main results

* `AlgebraicGeometry.hasEtaleNeighborhoodCompleteDevissageAt`: the statement above
* `AlgebraicGeometry.fiberSupportDim_le_of_etaleSquare`: the dimension of the support on the fibre
  does not grow on an elementary étale neighbourhood with a one-step dévissage
* `AlgebraicGeometry.isQuasicoherent_isFiniteType_cokernel`: the cokernel of a map from a free
  module to the direct image in a one-step dévissage is quasi-coherent of finite type
* `IsGenericPoint.map_eq_of_isOpenMap`: a continuous open map to an irreducible space maps the
  generic point to the generic point

## References

* [Stacks Project, Tag 05HR](https://stacks.math.columbia.edu/tag/05HR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

/-! ### Generic points under an open map -/

/-- A continuous open map to an irreducible space maps the generic point of its source to the
generic point of its target. -/
lemma IsGenericPoint.map_eq_of_isOpenMap {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T0Space β] [PreirreducibleSpace β] {a : α} {b : β} {j : α → β}
    (hc : Continuous j) (hj : IsOpenMap j) (ha : IsGenericPoint a Set.univ)
    (hb : IsGenericPoint b Set.univ) : j a = b := by
  have hdense : Dense (Set.range j) :=
    (by simpa only [Set.image_univ] using hj Set.univ isOpen_univ :
      IsOpen (Set.range j)).dense ⟨j a, a, rfl⟩
  refine IsGenericPoint.eq ?_ hb
  simpa only [Set.image_univ, hdense.closure_eq] using ha.image hc

namespace AlgebraicGeometry

/-! ### Definitions -/

/-- There are elementary étale neighbourhoods `U` of `x` and `V` of `f x` and a morphism `U ⟶ V`
over `f` with the point of `V` as image of the point of `U` such that the inverse image of `F` on
`U` has a complete dévissage over `V` at the point of `U`. -/
def HasEtaleNeighborhoodCompleteDevissageAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x : X) :
    Prop :=
  ∃ (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme),
    U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = h ≫ V.toBase) ∧ (h U.point = V.point) ∧
      ∃ (hft : LocallyOfFiniteType h)
        (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
        (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
        letI : LocallyOfFiniteType h := hft
        letI : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq
        letI : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hf
        Nonempty (CompleteDevissageAt h ((Scheme.Modules.pullback U.toBase).obj F) U.point)

/-- The étale neighbourhoods of a complete dévissage, with the image of `x` given as `s`. -/
private lemma HasEtaleNeighborhoodCompleteDevissageAt.exists_of_apply_eq {X S : Scheme.{u}}
    {f : X ⟶ S} [LocallyOfFiniteType f] {F : X.Modules} [F.IsQuasicoherent] [F.IsFiniteType] {x : X}
    {s : S} (h : HasEtaleNeighborhoodCompleteDevissageAt f F x) (hs : f x = s) :
    ∃ (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S s) (h : U.scheme ⟶ V.scheme),
      U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = h ≫ V.toBase) ∧ (h U.point = V.point) ∧
        ∃ (_ : LocallyOfFiniteType h)
          (_ : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
          (_ : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
          Nonempty (CompleteDevissageAt h ((Scheme.Modules.pullback U.toBase).obj F) U.point) := by
  subst hs
  exact h

/-- The dimension of the support of `F` on the fibre of `f` through `x`. -/
def fiberSupportDim {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X) : WithBot ℕ∞ :=
  topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))

/-- The dimension of the support of `F` on the fibre of `f` through `x` is that on the fibre over
`t` if `f x = t`. -/
lemma fiberSupportDim_eq {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X) {t : S}
    (h : f x = t) :
    fiberSupportDim f F x =
      topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι t)).obj F)) := by
  cases h
  rfl

/-! ### Fibres and étale neighbourhoods -/

/-- In a commutative square with étale vertical morphisms, the fibre of the upper morphism over `v'`
is étale over the fibre of the lower morphism over the image of `v'`. -/
private lemma exists_etale_fiberMap {U' U V' V : Scheme.{u}} {f' : U' ⟶ V'} {g' : U' ⟶ U}
    {g : V' ⟶ V} {f : U ⟶ V} (hsq : g' ≫ f = f' ≫ g) [Etale g'] [Etale g] {v' : V'} {s : V}
    (hs : g v' = s) : ∃ φ : f'.fiber v' ⟶ f.fiber s,
      Etale φ ∧ φ ≫ f.fiberι s = f'.fiberι v' ≫ g' := by
  subst hs
  exact ⟨fiberMap f' g' g f hsq v', etale_fiberMap f' g' g f hsq v',
    fiberMap_fiberι f' g' g f hsq v'⟩

/-- Let `U` and `V` be étale neighbourhoods of `x` and `f x` with a morphism `k : U ⟶ V` over `f`.
If the point of `U` is in the support of the inverse image of `F`, then the support of `F` on the
fibre of `f` through `x` and the support of the inverse image on the fibre of `k` through the point
of `U` have the same dimension at these points. -/
lemma topologicalKrullDimAt_fiberSupport_eq_of_etaleSquare {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [F.IsFiniteType] (x : X) (U : EtaleNeighborhood X x)
    (V : EtaleNeighborhood S (f x)) (k : U.scheme ⟶ V.scheme)
    (hsq : U.toBase ≫ f = k ≫ V.toBase)
    (hmem : U.point ∈ SheafOfModules.supp ((Scheme.Modules.pullback U.toBase).obj F)) :
    ∃ (hx : f.asFiber x ∈
        SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
      (hu : k.asFiber U.point ∈ SheafOfModules.supp ((Scheme.Modules.pullback
        (k.fiberι (k U.point))).obj ((Scheme.Modules.pullback U.toBase).obj F))),
      topologicalKrullDimAt (SheafOfModules.supp ((Scheme.Modules.pullback
            (k.fiberι (k U.point))).obj ((Scheme.Modules.pullback U.toBase).obj F)))
          ⟨k.asFiber U.point, hu⟩ =
        topologicalKrullDimAt
          (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
          ⟨f.asFiber x, hx⟩ := by
  have : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType U.toBase.toLRSHom.toShHom F
  have : ((Scheme.Modules.pullback (f.fiberι (f x))).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (f.fiberι (f x)).toLRSHom.toShHom F
  obtain ⟨φ, hφ, hφι⟩ := exists_etale_fiberMap hsq (v' := k U.point) (s := f x)
    (by rw [← Scheme.apply_eq_of_comp_eq hsq, U.map_point])
  have hφx : φ (k.asFiber U.point) = f.asFiber x := (f.fiberι (f x)).isEmbedding.injective <| by
    rw [Scheme.apply_eq_of_comp_eq hφι, Scheme.Hom.fiberι_asFiber, U.map_point,
      Scheme.Hom.fiberι_asFiber]
  have hB : SheafOfModules.supp ((Scheme.Modules.pullback (k.fiberι (k U.point))).obj
        ((Scheme.Modules.pullback U.toBase).obj F)) =
      φ ⁻¹' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) := by
    ext z
    simp only [DCAG.Modules.supp_pullback, Set.mem_preimage, Scheme.apply_eq_of_comp_eq hφι]
  have hu := (mem_supp_fiber_iff_mem_supp k _ U.point).2 hmem
  have hφu : φ (k.asFiber U.point) ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) :=
    Set.mem_preimage.1 (hB ▸ hu)
  refine ⟨hφx ▸ hφu, hu, (topologicalKrullDimAt_congr hB hu hφu).trans
    ((topologicalKrullDimAt_preimage_eq_of_etale φ _ (SheafOfModules.isClosed_supp _)
      ⟨_, hφu⟩).trans ?_)⟩
  exact congrArg _ (Subtype.ext hφx)

/-- Let `U` and `V` be étale neighbourhoods of `x` and `f x` with a morphism `U ⟶ V` over `f`. If
the inverse image of `F` on `U` has a one-step dévissage over `V` at the point of `U`, then the
dimension of its support on the fibre through this point is at most that of the support of `F` on
the fibre through `x`. -/
lemma fiberSupportDim_le_of_etaleSquare {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x : X) (U : EtaleNeighborhood X x)
    (V : EtaleNeighborhood S (f x)) (k : U.scheme ⟶ V.scheme)
    (hsq : U.toBase ≫ f = k ≫ V.toBase) (hk : LocallyOfFiniteType k)
    (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
    (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType)
    (D : letI := hk; letI := hq; letI := hf
      OneStepDevissageAt k ((Scheme.Modules.pullback U.toBase).obj F) U.point) :
    fiberSupportDim k ((Scheme.Modules.pullback U.toBase).obj F) U.point ≤
      fiberSupportDim f F x := by
  let : LocallyOfFiniteType k := hk
  let : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq
  let : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hf
  have hmem : U.point ∈ SheafOfModules.supp ((Scheme.Modules.pullback U.toBase).obj F) :=
    (mem_supp_fiber_iff_mem_supp k ((Scheme.Modules.pullback U.toBase).obj F) U.point).1
      D.mem_fiber_support
  obtain ⟨hx, hu, heq⟩ :=
    topologicalKrullDimAt_fiberSupport_eq_of_etaleSquare f F x U V k hsq hmem
  exact le_trans (le_of_eq (D.dimension.symm.trans heq))
    (topologicalKrullDimAt_le_topologicalKrullDim _)

/-! ### The cokernel -/

/-- The cokernel of a map from a finite free module to the direct image `π_* G` in a one-step
dévissage is quasi-coherent of finite type. -/
lemma isQuasicoherent_isFiniteType_cokernel {X S : Scheme.{u}} {f : X ⟶ S}
    [LocallyOfFiniteType f] {F : X.Modules} [F.IsQuasicoherent] [F.IsFiniteType] {s : S}
    (E : OneStepDevissage f F s) {r : ℕ}
    (α : SheafOfModules.free (R := E.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward E.π).obj E.G) :
    (cokernel α).IsQuasicoherent ∧ (cokernel α).IsFiniteType := by
  have := E.isFiniteType_pushforward
  have : (SheafOfModules.free (R := E.Y.ringCatSheaf) (ULift.{u} (Fin r))).IsQuasicoherent :=
    inferInstance
  have : Epi (C := SheafOfModules E.Y.ringCatSheaf) (X := (Scheme.Modules.pushforward E.π).obj E.G)
      (Y := cokernel α) (cokernel.π α) := coequalizer.π_epi
  exact ⟨DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel α,
    DCAG.SheafOfModules.isFiniteType_of_epi' (M := (Scheme.Modules.pushforward E.π).obj E.G)
      (N := cokernel α) (cokernel.π α)⟩

/-! ### Base change -/

/-- Let `P` be the base change of `h : Y ⟶ T` along `w : T' ⟶ T` with `T'` affine, and let `w`
induce an isomorphism of residue fields at the image of a point `p` of `P`. If `M` has a complete
dévissage at the image of `p` in `Y`, then the inverse image of `M` has one at `p`. -/
lemma nonempty_completeDevissageAt_of_isPullback {P Y T T' : Scheme.{u}} {h : Y ⟶ T}
    {w : T' ⟶ T} {pY : P ⟶ Y} {h' : P ⟶ T'} [IsAffine T'] [LocallyOfFiniteType h]
    [LocallyOfFiniteType h'] (H : IsPullback pY h' h w) {M : Y.Modules} [M.IsQuasicoherent]
    [M.IsFiniteType] {M' : P.Modules} [M'.IsQuasicoherent] [M'.IsFiniteType]
    (e : (Scheme.Modules.pullback pY).obj M ≅ M') {p : P} {y : Y} (hp : pY p = y)
    (hw : IsIso (w.residueFieldMap (h' p))) (hC : Nonempty (CompleteDevissageAt h M y)) :
    Nonempty (CompleteDevissageAt h' M' p) := by
  obtain ⟨C⟩ := hC
  cases C with
  | empty hM => exact ⟨.empty (((Scheme.Modules.pullback pY).map_isZero hM).of_iso e.symm)⟩
  | nonempty C =>
    have hs : w (h' p) = h y := by rw [← Scheme.apply_eq_of_comp_eq H.w, hp]
    obtain ⟨C', hC'⟩ := exists_completeDevissage_baseChange hs C.toNonemptyCompleteDevissage pY H e
    obtain ⟨C'', -, -⟩ := exists_completeDevissageAt_baseChange hs hw C pY H e hp C' hC'
    exact ⟨.nonempty C''⟩

variable {X S A W : Scheme.{u}} {f : X ⟶ S} [LocallyOfFiniteType f] {F : X.Modules}
  [F.IsQuasicoherent] [F.IsFiniteType] {b : A ⟶ W} [LocallyOfFiniteType b] {F' : A.Modules}
  [F'.IsQuasicoherent] [F'.IsFiniteType]

/-- Let `v : Y' ⟶ Y` and `r : S' ⟶ S` be étale with `Y' ⟶ S'` over `Y ⟶ S`, where `Y` and `Y'` are
the smooth schemes of one-step dévissages over `s` and over a point over `s`. Then `v` maps the
generic point of the distinguished fibre to the generic point of the distinguished fibre. -/
private lemma OneStepDevissage.apply_fiberGenericPoint {s : S} (D : OneStepDevissage f F s) {t : W}
    (D' : OneStepDevissage b F' t) {v : D'.Y ⟶ D.Y} [Etale v] {r : W ⟶ S} [Etale r]
    (h : v ≫ D.g = D'.g ≫ r) (hr : r t = s) :
    v (D'.g.fiberι t D'.fiberGenericPoint) = D.g.fiberι s D.fiberGenericPoint := by
  obtain ⟨φ, hφ, hφι⟩ := exists_etale_fiberMap h hr
  rw [← Scheme.apply_eq_of_comp_eq hφι, IsGenericPoint.map_eq_of_isOpenMap φ.continuous φ.isOpenMap
    D'.isGenericPoint_fiberGenericPoint D.isGenericPoint_fiberGenericPoint]

/-- Let `D` be a one-step dévissage at `x` with a map `α` from a free module that is an isomorphism
at the generic point of the distinguished fibre. Let `D'` be a one-step dévissage at `a` over an
étale scheme `W` over `S` such that its smooth scheme is an open subscheme of `V ×[U] W` for étale
schemes `V` over `Y` and `U` over `S`, its closed subscheme is the base change of `Z` and its module
is the inverse image of `G`. If the inverse image of the cokernel of `α` on `V` has a complete
dévissage over `U` at the image of the distinguished point, then the module of `D'` has one at `a`
after elementary étale neighbourhoods. -/
private theorem OneStepDevissageAt.hasEtaleNeighborhoodCompleteDevissageAt_of_isPullback {x : X}
    (D : OneStepDevissageAt f F x) {r : ℕ}
    {α : SheafOfModules.free (R := D.toOneStepDevissage.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward D.toOneStepDevissage.π).obj D.toOneStepDevissage.G}
    (hα : IsIso ((Scheme.Modules.pullback (D.toOneStepDevissage.Y.fromSpecResidueField
      (D.toOneStepDevissage.g.fiberι (f x) D.toOneStepDevissage.fiberGenericPoint))).map α))
    {a : A} (D' : OneStepDevissageAt b F' a) {V U : Scheme.{u}} {v : V ⟶ D.toOneStepDevissage.Y}
    [Etale v] {u : U ⟶ S} [Etale u] {h : V ⟶ U} [LocallyOfFiniteType h]
    (hsq : v ≫ D.toOneStepDevissage.g = h ≫ u) {w : W ⟶ U} [Etale w]
    {j : D'.toOneStepDevissage.Y ⟶ pullback h w} [IsOpenImmersion j]
    (hj : D'.toOneStepDevissage.g = j ≫ pullback.snd h w)
    {p : D'.toOneStepDevissage.Z ⟶ D.toOneStepDevissage.Z}
    (hp : IsPullback p D'.toOneStepDevissage.π D.toOneStepDevissage.π (j ≫ pullback.fst h w ≫ v))
    (eG : D'.toOneStepDevissage.G ≅ (Scheme.Modules.pullback p).obj D.toOneStepDevissage.G)
    (hq : ((Scheme.Modules.pullback v).obj (cokernel α)).IsQuasicoherent)
    (hf : ((Scheme.Modules.pullback v).obj (cokernel α)).IsFiniteType)
    (hw : IsIso (w.residueFieldMap (b a))) (ha : u (w (b a)) = f x)
    (hC : Nonempty (CompleteDevissageAt h ((Scheme.Modules.pullback v).obj (cokernel α))
      ((j ≫ pullback.fst h w) D'.y))) : HasEtaleNeighborhoodCompleteDevissageAt b F' a := by
  let E := D'.ofClosedModuleIso _ (DCAG.Modules.isQuasicoherent_pullback p _ inferInstance)
    (SheafOfModules.pullback_isFiniteType p.toLRSHom.toShHom _) eG.symm
  let T := DevissageStage.ofOneStepDevissageAt D r α hα
  let j' : E.toOneStepDevissage.Y ⟶ pullback h w := j
  have : IsOpenImmersion j' := ‹IsOpenImmersion j›
  let v' : E.toOneStepDevissage.Y ⟶ D.toOneStepDevissage.Y := j' ≫ pullback.fst h w ≫ v
  have hj' : E.toOneStepDevissage.g = j' ≫ pullback.snd h w := hj
  have hv' : v' ≫ D.toOneStepDevissage.g = E.toOneStepDevissage.g ≫ w ≫ u := by
    simp only [v', hj', Category.assoc, hsq, pullback.condition_assoc]
  have hE : IsPullback p E.toOneStepDevissage.π T.oneStep.π v' := hp
  have hα' := isIso_baseChangedAlpha_of_map_eq T E.toOneStepDevissage hE rfl
    (D.toOneStepDevissage.apply_fiberGenericPoint E.toOneStepDevissage hv' ha)
  let e := cokernelIsoOfAlphaComparison (D := T) (D' := .ofOneStepDevissageAt E r _ hα') hE rfl rfl
    (baseChangedAlpha_comp T E.toOneStepDevissage hE rfl)
  have hy : pullback.snd h w (j D'.y) = b a := (congr($hj D'.y)).symm.trans D'.g_y
  have : IsAffine W := D'.toOneStepDevissage.affine_S
  have hq' := DCAG.Modules.isQuasicoherent_pullback (pullback.fst h w)
    ((Scheme.Modules.pullback v).obj (cokernel α)) inferInstance
  have := SheafOfModules.pullback_isFiniteType (pullback.fst h w).toLRSHom.toShHom
    ((Scheme.Modules.pullback v).obj (cokernel α))
  exact exists_etaleNeighborhood_completeDevissageAt_of_cokernelDevissage b F' a E r _ hα'
    (pullback.snd h w) _ inferInstance hq' this j' inferInstance hj'.symm
    ⟨(Scheme.Modules.pullback j').mapIso ((Scheme.Modules.pullbackComp (pullback.fst h w) v).app _)
      ≪≫
      (Scheme.Modules.pullbackComp j' (pullback.fst h w ≫ v)).app _ ≪≫ e⟩
    (nonempty_completeDevissageAt_of_isPullback (.of_hasPullback h w) (.refl _) rfl
      ((w.isIso_residueFieldMap_congr hy).2 hw) hC)

/-- Let `α` be a map from a free module to `π_* G` in a one-step dévissage at `x` that is an
isomorphism at the generic point of the distinguished fibre. If the cokernel `N` of `α` has a
complete dévissage at the distinguished point of `Y` after elementary étale neighbourhoods, then so
has `F` at `x`. -/
private theorem OneStepDevissageAt.hasEtaleNeighborhoodCompleteDevissageAt_of_cokernel {x : X}
    (D : OneStepDevissageAt f F x) {r : ℕ}
    {α : SheafOfModules.free (R := D.toOneStepDevissage.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward D.toOneStepDevissage.π).obj D.toOneStepDevissage.G}
    (hα : IsIso ((Scheme.Modules.pullback (D.toOneStepDevissage.Y.fromSpecResidueField
      (D.toOneStepDevissage.g.fiberι (f x) D.toOneStepDevissage.fiberGenericPoint))).map α))
    {N : D.toOneStepDevissage.Y.Modules} [N.IsQuasicoherent] [N.IsFiniteType]
    (hN : N = cokernel α)
    (h : HasEtaleNeighborhoodCompleteDevissageAt D.toOneStepDevissage.g N D.y) :
    HasEtaleNeighborhoodCompleteDevissageAt f F x := by
  subst hN
  obtain ⟨V, U, h, hV, hU, hsq, hpt, hl, hq, hf, hC⟩ := h.exists_of_apply_eq D.g_y
  obtain ⟨W, hW, A, hA, b, hb, hbsq, hlb, hqA, htA, D', j, p, hj, hjg, hjy, -, -, -, hp, ⟨eG⟩⟩ :=
    exists_oneStepDevissageAt_of_etaleNeighborhood f F x D U hU V hV h hsq hpt
  have key := D.hasEtaleNeighborhoodCompleteDevissageAt_of_isPullback hα D' hsq hjg hp eG hq hf
    ((W.toBase.isIso_residueFieldMap_congr hb).2 (W.isElementary_iff.1 hW))
    (by rw [hb, W.map_point, U.map_point]) (by rwa [hjy])
  exact exists_etaleNeighborhood_completeDevissageAt_of_etaleNeighborhood f F x A (U.comp W) b hA
    (hU.comp hW) hbsq hb hlb hqA htA key

/-! ### The induction -/

/-- If every module with a support of dimension less than `d` on the fibre through a point has a
complete dévissage at the point after elementary étale neighbourhoods, then so has every module with
a support of dimension `d`. -/
private theorem step_hasEtaleNeighborhoodCompleteDevissageAt (d : WithBot ℕ∞)
    (ih : ∀ {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
      (hl : LocallyOfFiniteType f) (hq : F.IsQuasicoherent) (hf : F.IsFiniteType),
      fiberSupportDim f F x < d →
        @HasEtaleNeighborhoodCompleteDevissageAt X S f hl F hq hf x)
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (x : X) (hd : fiberSupportDim f F x = d) :
    HasEtaleNeighborhoodCompleteDevissageAt f F x := by
  by_cases hx : x ∈ SheafOfModules.supp F
  swap
  · exact exists_etaleNeighborhood_completeDevissageAt_of_notMem_supp f F x hx
  obtain ⟨U, V, k, hU, hV, hsq, hpt, hft, hq, hf, ⟨D⟩⟩ :=
    exists_etaleNeighborhood_oneStepDevissageAt f F x ((mem_supp_fiber_iff_mem_supp f F x).2 hx)
  refine exists_etaleNeighborhood_completeDevissageAt_of_etaleNeighborhood f F x U V k hU hV
    hsq hpt hft hq hf ?_
  obtain ⟨r, -, α, hα⟩ := exists_freeMap_isIso_genericFiber k _ _ D.toOneStepDevissage
    D.toOneStepDevissage.fiberGenericPoint
  let N : D.toOneStepDevissage.Y.Modules := cokernel α
  obtain ⟨(hq' : N.IsQuasicoherent), (hf' : N.IsFiniteType)⟩ :=
    isQuasicoherent_isFiniteType_cokernel D.toOneStepDevissage α
  refine D.hasEtaleNeighborhoodCompleteDevissageAt_of_cokernel hα (N := N) rfl
    (ih _ N D.y inferInstance hq' hf' ?_)
  rw [fiberSupportDim_eq _ _ D.y D.g_y]
  exact (dim_support_cokernel_fiber_lt k _ _ D.toOneStepDevissage _ α hα).trans_le
    ((fiberSupportDim_le_of_etaleSquare f F x U V k hsq hft hq hf D).trans hd.le)

/-- Let `f : X ⟶ S` be locally of finite type and let `F` be a quasi-coherent `𝒪_X`-module of finite
type. For each point `x` of `X` there are elementary étale neighbourhoods `U` of `x` and `V` of
`f x` with a morphism `U ⟶ V` over `f` such that the inverse image of `F` on `U` has a complete
dévissage over `V` at the point of `U`. -/
@[stacks 05HR]
theorem hasEtaleNeighborhoodCompleteDevissageAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x : X) :
    HasEtaleNeighborhoodCompleteDevissageAt f F x := by
  suffices h : ∀ (d : WithBot ℕ∞) {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
      (hl : LocallyOfFiniteType f) (hq : F.IsQuasicoherent) (hf : F.IsFiniteType),
      fiberSupportDim f F x = d → @HasEtaleNeighborhoodCompleteDevissageAt X S f hl F hq hf x from
    h _ f F x inferInstance inferInstance inferInstance rfl
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    exact fun f F x hl hq hf hd ↦ step_hasEtaleNeighborhoodCompleteDevissageAt d
      (fun f F x hl hq hf h ↦ ih _ h f F x hl hq hf rfl) f F x hd

end AlgebraicGeometry

end

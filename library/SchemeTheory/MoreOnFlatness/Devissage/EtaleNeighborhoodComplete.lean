/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/EtaleNeighborhoodComplete.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.BaseChange
public import SchemeTheory.MoreOnFlatness.Devissage.EtaleNeighborhoodOneStep
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties

/-!
# Complete dévissages after elementary étale neighbourhoods: first cases

Let $F$ be a quasi-coherent module of finite type on a scheme $X$ locally of finite type over $S$
and let $x$ be a point of $X$.

## Main definitions

* `AlgebraicGeometry.NonemptyCompleteDevissageAt.ofOneStepDevissageAt`: a one-step dévissage with an
  isomorphism from a free module at the generic point and zero cokernel, as a complete dévissage

## Main results

* `AlgebraicGeometry.exists_etaleNeighborhood_completeDevissageAt_of_notMem_supp`: a complete
  dévissage outside the support
* `AlgebraicGeometry.exists_etaleNeighborhood_completeDevissageAt_of_etaleNeighborhood`: the
  existence of a complete dévissage after elementary étale neighbourhoods is local for these

## References

* [Stacks Project, Tag 05HR](https://stacks.math.columbia.edu/tag/05HR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X} [LocallyOfFiniteType f]
  [F.IsQuasicoherent] [F.IsFiniteType]

/-- The stage of a one-step dévissage at `x` with a map from a free module that is an isomorphism at
the generic point of the distinguished fibre. -/
def DevissageStage.ofOneStepDevissageAt (D : OneStepDevissageAt f F x) (r : ℕ)
    (α : SheafOfModules.free (R := D.toOneStepDevissage.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward D.toOneStepDevissage.π).obj D.toOneStepDevissage.G)
    (hα : IsIso ((Scheme.Modules.pullback (D.toOneStepDevissage.Y.fromSpecResidueField
      (D.toOneStepDevissage.g.fiberι (f x)
        D.toOneStepDevissage.fiberGenericPoint))).map α)) : DevissageStage f F (f x) where
  oneStep := D.toOneStepDevissage
  rank := r
  alpha := α
  genericPoint := D.toOneStepDevissage.fiberGenericPoint
  genericPoint_spec := D.toOneStepDevissage.isGenericPoint_fiberGenericPoint
  genericFiber_isIso := hα

/-- The distinguished points of the stage of a one-step dévissage at `x`. -/
def PointedDevissageStage.ofOneStepDevissageAt (D : OneStepDevissageAt f F x) (r : ℕ)
    (α : SheafOfModules.free (R := D.toOneStepDevissage.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward D.toOneStepDevissage.π).obj D.toOneStepDevissage.G)
    (hα : IsIso ((Scheme.Modules.pullback (D.toOneStepDevissage.Y.fromSpecResidueField
      (D.toOneStepDevissage.g.fiberι (f x)
        D.toOneStepDevissage.fiberGenericPoint))).map α)) :
    PointedDevissageStage f F (f x) x (DevissageStage.ofOneStepDevissageAt D r α hα) where
  atPoint := D
  sameOneStep := HEq.rfl
  y := D.y
  sameY := HEq.rfl

namespace NonemptyCompleteDevissageAt

/-- A one-step dévissage at `x` with a map from a free module that is an isomorphism at the generic
point of the distinguished fibre and has zero cokernel, as a complete dévissage of one stage. -/
def ofOneStepDevissageAt (D : OneStepDevissageAt f F x) (r : ℕ)
    (α : SheafOfModules.free (R := D.toOneStepDevissage.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward D.toOneStepDevissage.π).obj D.toOneStepDevissage.G)
    (hα : IsIso ((Scheme.Modules.pullback (D.toOneStepDevissage.Y.fromSpecResidueField
      (D.toOneStepDevissage.g.fiberι (f x)
        D.toOneStepDevissage.fiberGenericPoint))).map α))
    (hzero : IsZero (cokernel α)) : NonemptyCompleteDevissageAt f F x where
  toNonemptyCompleteDevissage :=
    ⟨.last (DevissageStage.ofOneStepDevissageAt D r α hα) hzero⟩
  pointed := .last x (DevissageStage.ofOneStepDevissageAt D r α hα) hzero
    (PointedDevissageStage.ofOneStepDevissageAt D r α hα)

end NonemptyCompleteDevissageAt

/-- The complement of the support of a module of finite type, as an open subscheme. -/
def suppCompl (F : X.Modules) [F.IsFiniteType] : X.Opens :=
  ⟨(SheafOfModules.supp F)ᶜ,
    (DCAG.AlgebraicGeometry.DevissageNoetherian.isClosed_supp X.sheaf F).isOpen_compl⟩

/-- A module of finite type is zero on the complement of its support. -/
lemma isZero_pullback_suppCompl (F : X.Modules) [F.IsFiniteType] :
    IsZero ((Scheme.Modules.pullback (suppCompl F).ι).obj F) :=
  DCAG.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty _ <| by
    rw [DCAG.Modules.supp_pullback]
    exact Set.eq_empty_of_forall_notMem fun p hp => p.property hp

/-- Let `x` be a point outside the support of `F`. Then the inverse image of `F` on an elementary
étale neighbourhood of `x` has a complete dévissage over an elementary étale neighbourhood of `f x`.
-/
theorem exists_etaleNeighborhood_completeDevissageAt_of_notMem_supp (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (x : X)
    (hx : x ∉ SheafOfModules.supp F) :
    ∃ (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme),
      U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = h ≫ V.toBase) ∧ (h U.point = V.point) ∧
        ∃ (hft : LocallyOfFiniteType h)
          (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
          (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
          letI : LocallyOfFiniteType h := hft
          letI : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq
          letI : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hf
          Nonempty (CompleteDevissageAt h
            ((Scheme.Modules.pullback U.toBase).obj F) U.point) := by
  have hft : LocallyOfFiniteType ((suppCompl F).ι ≫ f) :=
    MorphismProperty.IsStableUnderComposition.comp_mem _ _ inferInstance inferInstance
  have hqc : ((Scheme.Modules.pullback (suppCompl F).ι).obj F).IsQuasicoherent := inferInstance
  have hfin : ((Scheme.Modules.pullback (suppCompl F).ι).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (suppCompl F).ι.toLRSHom.toShHom F
  exact ⟨EtaleNeighborhood.ofEtale (suppCompl F).ι ⟨x, hx⟩, EtaleNeighborhood.self S (f x),
    (suppCompl F).ι ≫ f, EtaleNeighborhood.isElementary_ofEtale_of_isOpenImmersion _ _,
    EtaleNeighborhood.isElementary_self S (f x), (Category.comp_id _).symm, rfl,
    hft, hqc, hfin,
    ⟨@CompleteDevissageAt.empty _ _ _ _ _ hft hqc hfin (isZero_pullback_suppCompl F)⟩⟩

/-- Let `U` and `V` be elementary étale neighbourhoods of `x` and `f x` with a morphism `U ⟶ V` over
`f`. If the inverse image of `F` on `U` has a complete dévissage after elementary étale
neighbourhoods, then so has `F`. -/
theorem exists_etaleNeighborhood_completeDevissageAt_of_etaleNeighborhood (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (x : X)
    (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (k : U.scheme ⟶ V.scheme)
    (hU : U.IsElementary) (hV : V.IsElementary) (hsq : U.toBase ≫ f = k ≫ V.toBase)
    (hpt : k U.point = V.point) (hk : LocallyOfFiniteType k)
    (hq₁ : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
    (hf₁ : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType)
    (hrec :
      letI : LocallyOfFiniteType k := hk
      letI : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq₁
      letI : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hf₁
      ∃ (U' : EtaleNeighborhood U.scheme U.point)
        (V' : EtaleNeighborhood V.scheme (k U.point)) (k' : U'.scheme ⟶ V'.scheme),
        U'.IsElementary ∧ V'.IsElementary ∧ (U'.toBase ≫ k = k' ≫ V'.toBase) ∧
          (k' U'.point = V'.point) ∧
          ∃ (hft : LocallyOfFiniteType k')
            (hq : ((Scheme.Modules.pullback U'.toBase).obj
              ((Scheme.Modules.pullback U.toBase).obj F)).IsQuasicoherent)
            (hf : ((Scheme.Modules.pullback U'.toBase).obj
              ((Scheme.Modules.pullback U.toBase).obj F)).IsFiniteType),
            letI : LocallyOfFiniteType k' := hft
            letI := hq
            letI := hf
            Nonempty (CompleteDevissageAt k' ((Scheme.Modules.pullback U'.toBase).obj
              ((Scheme.Modules.pullback U.toBase).obj F)) U'.point)) :
    ∃ (W : EtaleNeighborhood X x) (T : EtaleNeighborhood S (f x)) (m : W.scheme ⟶ T.scheme),
      W.IsElementary ∧ T.IsElementary ∧ (W.toBase ≫ f = m ≫ T.toBase) ∧ (m W.point = T.point) ∧
        ∃ (hft : LocallyOfFiniteType m)
          (hq : ((Scheme.Modules.pullback W.toBase).obj F).IsQuasicoherent)
          (hf : ((Scheme.Modules.pullback W.toBase).obj F).IsFiniteType),
          letI : LocallyOfFiniteType m := hft
          letI : ((Scheme.Modules.pullback W.toBase).obj F).IsQuasicoherent := hq
          letI : ((Scheme.Modules.pullback W.toBase).obj F).IsFiniteType := hf
          Nonempty (CompleteDevissageAt m
            ((Scheme.Modules.pullback W.toBase).obj F) W.point) := by
  obtain ⟨U', V', k', hU', hV', hsq', hpt', hk', hq₂, hf₂, hD⟩ := hrec
  let T' : EtaleNeighborhood V.scheme V.point :=
    { scheme := V'.scheme
      point := V'.point
      toBase := V'.toBase
      map_point := V'.map_point.trans hpt }
  have hT' : T'.IsElementary :=
    (EtaleNeighborhood.isElementary_iff T').mpr ((EtaleNeighborhood.isElementary_iff V').mp hV')
  have e : ((Scheme.Modules.pullback U'.toBase).obj ((Scheme.Modules.pullback U.toBase).obj F)) ≅
      (Scheme.Modules.pullback (U'.toBase ≫ U.toBase)).obj F :=
    (Scheme.Modules.pullbackComp U'.toBase U.toBase).app F
  have hq₃ : ((Scheme.Modules.pullback (U'.toBase ≫ U.toBase)).obj F).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_of_iso e hq₂
  have hf₃ : ((Scheme.Modules.pullback (U'.toBase ≫ U.toBase)).obj F).IsFiniteType :=
    SheafOfModules.isFiniteType_of_iso e hf₂
  refine ⟨U.comp U', V.comp T', k', hU.comp hU', hV.comp hT', ?_, hpt', hk', hq₃, hf₃,
    ⟨@CompleteDevissageAt.ofModuleIso _ _ _ _ _ hk' hq₂ hf₂ hq₃ hf₃ _ hD.some e.symm⟩⟩
  change (U'.toBase ≫ U.toBase) ≫ f = k' ≫ V'.toBase ≫ V.toBase
  rw [Category.assoc, hsq, ← Category.assoc, hsq', Category.assoc]

end AlgebraicGeometry

end

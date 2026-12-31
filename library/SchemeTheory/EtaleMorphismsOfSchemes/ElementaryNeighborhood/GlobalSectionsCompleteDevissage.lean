/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhood/GlobalSectionsCompleteDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.RestrictOpen
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraTranslationAt
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraicFlatness
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Existence
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.ShrinkingOverBase
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSections05ID
public import SchemeTheory.MoreOnFlatness.Flat.EtaleNeighborhoodProjectiveSections
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjects

/-!
# Complete dévissage of global sections on étale neighbourhoods

## Main results

* `AlgebraicGeometry.isIso_residueFieldMap_opens_comp`: an open subscheme of an elementary étale
  neighbourhood has the same residue field at the distinguished point as the base.
* `AlgebraicGeometry.exists_affine_elementaryEtaleNeighborhood_completeDevissageAt_globalSections`:
  let `f : X ⟶ S` be locally of finite type and `F` a quasi-coherent module of finite type; for
  every point `x` there are affine elementary étale neighbourhoods `U` of `(X, x)` and `V` of
  `(S, f x)` and a morphism `U ⟶ V` over `f` such that the global sections of the pullback of `F` to
  `U` have a complete dévissage over `Γ(V, ⊤)` at the prime ideal of the distinguished point.

## References

* [Stacks Project, Tag 05HR](https://stacks.math.columbia.edu/tag/05HR)
* [Stacks Project, Tag 05HZ](https://stacks.math.columbia.edu/tag/05HZ)
* [Stacks Project, Tag 05I0](https://stacks.math.columbia.edu/tag/05I0)
* [Stacks Project, Tag 05IB](https://stacks.math.columbia.edu/tag/05IB)
* [Stacks Project, Tag 05ID](https://stacks.math.columbia.edu/tag/05ID)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry

/-- Let `f : X ⟶ S` be locally of finite type and `F` a quasi-coherent module of finite type. For
every point `x` there are affine elementary étale neighbourhoods `U` of `(X, x)` and `V` of
`(S, f x)` and a morphism `U ⟶ V` over `f` such that the global sections of the pullback of `F` to
`U` have a complete dévissage over `Γ(V, ⊤)` at the prime ideal of the distinguished point. -/
theorem exists_affine_elementaryEtaleNeighborhood_completeDevissageAt_globalSections
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (x : X) :
    ∃ (V : EtaleNeighborhood S (f x)) (U : EtaleNeighborhood X x) (h : U.scheme ⟶ V.scheme)
      (_ : V.IsElementary) (_ : U.IsElementary)
      (_ : h ≫ V.toBase = U.toBase ≫ f) (_ : h U.point = V.point)
      (hUaff : IsAffine U.scheme) (_ : IsAffine V.scheme)
      (hft : LocallyOfFiniteType h)
      (_ : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
      (_ : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
      letI := hUaff
      letI : Algebra Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) := h.appTop.hom.toAlgebra
      letI : Algebra.FiniteType Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) :=
        HasRingHomProperty.appTop (P := @LocallyOfFiniteType) h hft
      letI : Module.Finite Γ(U.scheme, ⊤)
          Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤) :=
        DCAG.AlgebraicGeometry.CoherentFinite.finite_sections _ (isAffineOpen_top U.scheme)
      letI := (U.scheme.isoSpec.hom U.point).isPrime
      Nonempty (Module.CompleteDevissageAt Γ(V.scheme, ⊤) Γ(U.scheme, ⊤)
        Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤)
        (U.scheme.isoSpec.hom U.point).asIdeal) := by
  obtain ⟨U, V, h, hU, hV, hsq, hpt, hft, hq, hfin, ⟨D⟩⟩ :=
    hasEtaleNeighborhoodCompleteDevissageAt f F x
  have : LocallyOfFiniteType h := hft
  have : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq
  have : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hfin
  cases D with
  | empty hz =>
    obtain ⟨W', hW'aff, hW', -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := V.scheme) (x := V.point) (U := ⊤) (by simp)
    obtain ⟨W, hWaff, hW, hWW'⟩ := exists_isAffineOpen_mem_and_subset (X := U.scheme)
      (x := U.point) (U := h ⁻¹ᵁ W') (show h U.point ∈ W' from hpt ▸ hW')
    replace hWW' : W ≤ h ⁻¹ᵁ W' := hWW'
    have : IsAffine W.toScheme := hWaff
    have : IsAffine W'.toScheme := hW'aff
    have : IsAffine (V.restrictOpen W' hW').scheme := hW'aff
    have hft₁ : LocallyOfFiniteType (h.resLE W' W hWW') := inferInstance
    have hq₁ : ((Scheme.Modules.pullback (W.ι ≫ U.toBase)).obj F).IsQuasicoherent := inferInstance
    have hf₁ : ((Scheme.Modules.pullback (W.ι ≫ U.toBase)).obj F).IsFiniteType :=
      SheafOfModules.pullback_isFiniteType (W.ι ≫ U.toBase).toLRSHom.toShHom F
    have hz₁ : IsZero ((Scheme.Modules.pullback (W.ι ≫ U.toBase)).obj F) :=
      IsZero.of_iso ((Scheme.Modules.pullback W.ι).map_isZero hz)
        ((Scheme.Modules.pullbackComp W.ι U.toBase).app F).symm
    refine ⟨V.restrictOpen W' hW', U.restrictOpen W hW, h.resLE W' W hWW', hV.restrictOpen W' hW',
      hU.restrictOpen W hW, ?_, Subtype.ext ((Scheme.Hom.coe_resLE_apply _ _ _).trans hpt), hWaff,
      hW'aff, hft₁, hq₁, hf₁, ?_⟩
    · change h.resLE W' W hWW' ≫ W'.ι ≫ V.toBase = (W.ι ≫ U.toBase) ≫ f
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι h hWW', Category.assoc, Category.assoc, ← hsq]
    · exact Module.nonempty_completeDevissageAt_of_completeDevissageAt (f := h.resLE W' W hWW')
        (hl := hft₁) (hq := hq₁) (ht := hf₁) _
        (W.toScheme.isoSpec.hom ⟨U.point, hW⟩).isPrime rfl (.empty hz₁)
  | nonempty data =>
    have hUaff : IsAffine U.scheme :=
      isAffine_source_of_devissageChain data.toNonemptyCompleteDevissage.chain
    have hVaff : IsAffine V.scheme :=
      isAffine_of_devissageChain data.toNonemptyCompleteDevissage.chain
    refine ⟨V, U, h, hV, hU, hsq.symm, hpt, hUaff, hVaff, hft, hq, hfin, ?_⟩
    exact Module.nonempty_completeDevissageAt_of_completeDevissageAt _
      (U.scheme.isoSpec.hom U.point).isPrime rfl (.nonempty data)

end AlgebraicGeometry

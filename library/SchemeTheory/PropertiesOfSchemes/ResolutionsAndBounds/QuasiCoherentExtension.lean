/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/QuasiCoherentExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import Mathlib.Topology.Sheaves.Abelian
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.PropertiesOfSchemes.Extend.GraphKernel

/-!
# Extending quasi-coherent modules across a quasi-compact open immersion

Let `j : U ⟶ X` be a quasi-compact open immersion of schemes and `F` a quasi-coherent module on `X`.

## Main results

* `AlgebraicGeometry.exists_quasicoherent_extension`: a morphism from a quasi-coherent module to
  `F|_U` extends to a morphism from a quasi-coherent module to `F` ([Stacks, Tag 01PE]).
* `AlgebraicGeometry.exists_quasicoherentSubobject_restrict`: a quasi-coherent submodule of `F|_U`
  extends to a quasi-coherent submodule of `F` ([Stacks, Tag 01PE]).
* `AlgebraicGeometry.isQuasicoherent_of_restrict_isAffineOpen`: a module is quasi-coherent if its
  restriction to every affine open is.

## References

* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

universe u

/-- A module on a scheme is quasi-coherent if its restriction to every affine open is. -/
theorem isQuasicoherent_of_restrict_isAffineOpen {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ U : X.Opens, IsAffineOpen U → (M.restrict U.ι).IsQuasicoherent) :
    M.IsQuasicoherent := by
  refine DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_of_presentations M
    (fun V : X.affineOpens ↦ (V : X.Opens)) (IsOpenCover.mk (iSup_affineOpens_eq_top X))
    fun V ↦ ?_
  obtain ⟨V, hV⟩ := V
  have : (M.restrict (V : X.Opens).ι).IsQuasicoherent := h V hV
  exact (DCAG.AlgebraicGeometry.AffinePushforward.nonempty_presentation_of_isoSpec
    hV.isoSpec _).some

/-- Let `j : U ⟶ X` be a quasi-compact open immersion. Every morphism from a quasi-coherent module
on `U` to the restriction of a quasi-coherent module `F` on `X` is the restriction of a morphism `H
⟶ F` from a quasi-coherent module `H` on `X` ([Stacks, Tag 01PE]). -/
@[stacks 01PE "extend_quasicoherent_morphism"]
lemma exists_quasicoherent_extension
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : X.Modules) [F.IsQuasicoherent]
    (G : U.Modules) [G.IsQuasicoherent] (φ : G ⟶ F.restrict j) :
    ∃ (H : X.Modules) (_ : H.IsQuasicoherent)
      (ψ : H ⟶ F) (e : H.restrict j ≅ G),
      e.hom ≫ φ = (Scheme.Modules.restrictFunctor j).map ψ := by
  let φ' : G ⟶ (Scheme.Modules.pullback j).obj F :=
    φ ≫ (Scheme.Modules.restrictFunctorIsoPullback j).hom.app F
  let H : X.Modules := graphKernel j F G φ'
  let ψ : H ⟶ F := graphKernelProjection j F G φ'
  let e : H.restrict j ≅ G :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app H ≪≫ graphKernelPullbackIso j F G φ'
  refine ⟨H, inferInstance, ψ, e, ?_⟩
  apply (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app F)).1
  calc
    (e.hom ≫ φ) ≫ (Scheme.Modules.restrictFunctorIsoPullback j).hom.app F =
        (Scheme.Modules.restrictFunctorIsoPullback j).hom.app H ≫
          (graphKernelPullbackIso j F G φ').hom ≫ φ' := by
            simp [e, φ', Category.assoc]
    _ = (Scheme.Modules.restrictFunctorIsoPullback j).hom.app H ≫
          (Scheme.Modules.pullback j).map ψ := by
            rw [graphKernelPullbackIso_hom_comp]
    _ = (Scheme.Modules.restrictFunctor j).map ψ ≫
          (Scheme.Modules.restrictFunctorIsoPullback j).hom.app F :=
            ((Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality ψ).symm

/-- Let `j : U ⟶ X` be a quasi-compact open immersion. Every quasi-coherent submodule of the
restriction to `U` of a quasi-coherent module on `X` is the restriction of a quasi-coherent
submodule ([Stacks, Tag 01PE]). -/
@[stacks 01PE "extend_quasicoherent_subsheaf"]
theorem exists_quasicoherentSubobject_restrict {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : X.Modules) [F.IsQuasicoherent]
    (G : Subobject (F.restrict j)) (hG : (G : U.Modules).IsQuasicoherent) :
    ∃ H : Subobject F, (H : X.Modules).IsQuasicoherent ∧
      ∃ e : (H : X.Modules).restrict j ≅ (G : U.Modules),
        e.hom ≫ G.arrow = (restrictFunctor j).map H.arrow := by
  let t := (Scheme.Modules.restrictFunctorIsoPullback j).app F
  let φ := G.arrow ≫ t.hom
  let K := graphKernel j F (G : U.Modules) φ
  let p := graphKernelProjection j F (G : U.Modules) φ
  have : Mono φ := by
    dsimp [φ]
    infer_instance
  have : Mono p := graphKernelProjection_mono j F (G : U.Modules) φ
  let q := Subobject.underlyingIso p
  let e₀ := graphKernelPullbackIso j F (G : U.Modules) φ
  let s := (restrictFunctor j).mapIso q
  let e := s ≪≫ (Scheme.Modules.restrictFunctorIsoPullback j).app K ≪≫ e₀
  have : (G : U.Modules).IsQuasicoherent := hG
  refine ⟨Subobject.mk p, ?_, ?_⟩
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso q.symm
      (inferInstance : K.IsQuasicoherent)
  · refine ⟨e, ?_⟩
    apply (cancel_mono t.hom).1
    calc
      e.hom ≫ G.arrow ≫ t.hom =
          s.hom ≫ (Scheme.Modules.restrictFunctorIsoPullback j).hom.app K ≫
            (e₀.hom ≫ φ) := by simp [e, φ, Category.assoc]
      _ = s.hom ≫ ((restrictFunctor j).map p ≫ t.hom) := by
          rw [graphKernelPullbackIso_hom_comp]
          exact congrArg _ ((Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality p).symm
      _ = ((restrictFunctor j).map q.hom ≫ (restrictFunctor j).map p) ≫ t.hom := by
          simp [s, Category.assoc]
      _ = (restrictFunctor j).map (Subobject.mk p).arrow ≫ t.hom := by
          rw [← Functor.map_comp, Subobject.underlyingIso_hom_comp_eq_mk]

end AlgebraicGeometry

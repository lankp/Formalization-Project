/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalizedExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelCriterion
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.Invertibility
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedLocalization
public import Preliminaries.MoreOnAlgebra.Dualizing.DualizingDerivedHom

/-!
# Localization of the Ext modules out of a finite module

Let `A` be a Noetherian ring, `T` a multiplicative subset, `M` a finite `A`-module and `K` a
bounded-below object of the derived category of `A`-modules.  Forming `Ext^i(M, K)` commutes with
localization at `T`: the localization of the `A`-module `Ext_A^i(M, K)` is the `T⁻¹A`-module
`Ext^i` formed from the localizations of `M` and of `K`.  The statement is recorded in the form
in which it is used, as the equivalence of the nonvanishing of the two modules.

The identification is also recorded one level down, on the derived Hom complex itself and
**naturally in the module**: the derived extension of scalars of `RHom_A(M, K)` to `T⁻¹A` is
`RHom_{T⁻¹A}(M_T, K_T)`, compatibly with every map of finite `A`-modules.  That naturality is
what the uniformity argument of [Stacks, Tag 0EFX] needs, where the vanishing of a map of the
finite modules `Ext^j_A(IⁿM, ω)` has to be read off the vanishing of the corresponding map over
`A_𝔮`, for a varying `n`.

## Main definitions

* `Dualizing.localizedSingleIso` — total derived extension of scalars carries a module placed in
  degree zero to its localization placed in degree zero.
* `Dualizing.localizedDerivedHomIso` — total derived extension of scalars carries
  `RHom_A(M, K)` to `RHom_{T⁻¹A}(M_T, K_T)`, for `M` finite and `K` bounded below.
* `Dualizing.localizedDerivedHomHomologyIso` — the localization at `T` of the `A`-module
  `H^i(RHom_A(M, K))` is `H^i(RHom_{T⁻¹A}(M_T, K_T))`.
* `Dualizing.localizedExtLinearEquivOfDerivedHom` — the localization at `T` of `Ext^i_A(M, K)` is
  `Ext^i_{T⁻¹A}(M_T, K_T)`, linearly over `T⁻¹A`.

## Main results

* `Dualizing.isIso_derivedHomBaseChange_localization` — the base-change map for derived Hom is
  invertible along `A → T⁻¹A` when the source is a finite module in degree zero.

## Implementation notes

The identification comes from the base-change map for derived Hom, which is invertible along the
flat map `A → T⁻¹A` because `M` placed in degree zero is pseudo-coherent and `K` is bounded below.
Both `Ext` modules are compared with the cohomology of the derived Hom complex, over `A` and over
`T⁻¹A` respectively, and the cohomology of the derived extension of scalars of a complex of
`A`-modules along `A → T⁻¹A` is the localization of its cohomology.

`Dualizing.localizedDerivedHomHomologyIso` is the comparison at the level of the modules the
uniformity paragraph of [Stacks, Tag 0EFX] spreads out: for `K` a dualizing complex and `M`
finite, `H^i(RHom_A(M, K))` is a finite `A`-module by
`Dualizing.dualizingDerivedHom_finiteCohomology`, and `Dualizing.extIntoOmegaAtLinearEquiv`
identifies it with `Ext^i_A(M, K)` compatibly with precomposition
(`Dualizing.extIntoOmegaAtLinearEquiv_naturality`).  Composing that identification, over `A` and
over `T⁻¹A`, with the isomorphism here is what turns a statement about the localized `Ext` modules
into one about the localized cohomology modules, so the naturality is recorded at the cohomology
level, where the comparison is assembled and where the finiteness lives, and the `Ext` form is
read off it.

The naturality statements are proved in term mode, with every associativity step written as an
explicit application of `CategoryTheory.Category.assoc`.  In this import closure the instances
carried by a morphism of the derived category of modules over a localization are expensive enough
that `rw` fails to match even the bare associativity pattern, while the same step as a term, whose
arguments pin the instances, elaborates at once.  For the same reason
`Dualizing.localizedExtLinearEquivOfDerivedHom_naturality` goes through
`Dualizing.localizedExtLinearEquivOfDerivedHom_apply_mk` rather than unfolding the equivalence
inside the naturality proof: unifying the unfolded three-factor composite against the folded one
exhausts the recursion budget, while naming the computation on a fraction keeps every unification
small.

## References

* [Stacks Project, Tag 0E1V](https://stacks.math.columbia.edu/tag/0E1V), the base-change map for
  derived Hom.
* [Stacks Project, Tag 0EFX](https://stacks.math.columbia.edu/tag/0EFX), whose uniformity
  paragraph consumes the naturality.
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- Base change of derived Hom out of a finite module and into a bounded-below complex is an
isomorphism along the flat map `A → T⁻¹A`. -/
private theorem localization_derivedHomBaseChange_isIso
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {T : Submonoid A} {M : Type (max v u)}
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hKge : ∃ b : ℤ, K.IsGE b)
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u,
      max v u, u}
      (algebraMap A (Localization T)))
    (comparison : DerivedCategory.Q ⋙ D.functor ⟶
      (ModuleCat.extendScalars.{u, u, max v u}
        (algebraMap A (Localization T))).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [hD : D.functor.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} A)
        (ComplexShape.up ℤ))] :
    IsIso (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, u, v}
      (algebraMap A (Localization T))
      D.functor comparison
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A M)) K) := by
  let X := (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
    (ModuleCat.of A M)
  have hXpc : DCAG.PseudoCoherence.IsPseudoCoherent X := by
    change DCAG.PseudoCoherence.IsModulePseudoCoherent (R := A) M
    exact (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
      X 0 M).2.2.mpr inferInstance
  exact DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange.{u, u, v}
    (algebraMap A (Localization T))
    D.functor comparison X K
    (Or.inr (Or.inr (Or.inl
      ⟨RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Localization T) T),
        hXpc, hKge⟩)))

/-- **Base change of derived Hom at a localization.** Base change of derived Hom out of a finite
module and into a bounded-below complex is an isomorphism along the flat map `A → T⁻¹A`. -/
public alias isIso_derivedHomBaseChange_localization := localization_derivedHomBaseChange_isIso

/-! ### The localized `Ext` module, and its naturality in the source -/

section Naturality

/-- The type of the comparison natural transformation of a model of total derived extension of
scalars along `A → T⁻¹A`: a transformation from the localization of the model to extension of
scalars on cochain complexes followed by localization. -/
public abbrev DerivedExtensionScalarsComparison {A : Type u} [CommRing A] (T : Submonoid A)
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, u, u}
      (algebraMap A (Localization T))) : Type _ :=
  DerivedCategory.Q ⋙ D.functor ⟶
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization T))).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- **The localization of a module placed in degree zero.** Applying a model of total derived
extension of scalars along `A → T⁻¹A` to `M` placed in degree zero gives the localization `M_T`
placed in degree zero. -/
public noncomputable def localizedSingleIso {A : Type u} [CommRing A] (T : Submonoid A)
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, u, u}
      (algebraMap A (Localization T)))
    (M : ModuleCat.{u} A) :
    D.functor.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (Localization T)) 0).obj
        ((ModuleCat.localizedModuleFunctor.{u} T).obj M) :=
  localizationDerivedIso.{u, u} T D ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) ≪≫
    ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategorySingleFunctor 0).app M

/-- **Base change of derived Hom out of a finite module at a localization.** For a finite
`A`-module `M` and a bounded-below `K`, the derived extension of scalars of `RHom_A(M, K)` to
`T⁻¹A` is `RHom_{T⁻¹A}(M_T, K_T)`. -/
public noncomputable def localizedDerivedHomIso {A : Type u} [CommRing A] [IsNoetherianRing A]
    (T : Submonoid A) (K : DerivedCategory (ModuleCat.{u} A))
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, u, u}
      (algebraMap A (Localization T)))
    (comparison : DerivedExtensionScalarsComparison.{u} T D)
    [hD : D.functor.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))]
    (M : ModuleCat.{u} A) [Module.Finite A M] (hKge : ∃ b : ℤ, K.IsGE b) :
    D.functor.obj ((Dualizing.dualizingDerivedHomFunctor.{u, u} A K).obj
        (.op ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M))) ≅
      (Dualizing.dualizingDerivedHomFunctor.{u, u} (Localization T)
          ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategory.obj K)).obj
        (.op ((DerivedCategory.singleFunctor (ModuleCat.{u} (Localization T)) 0).obj
          ((ModuleCat.localizedModuleFunctor.{u} T).obj M))) :=
  @asIso _ _ _ _
      (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, u, u}
        (algebraMap A (Localization T)) D.functor comparison
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) K)
      (isIso_derivedHomBaseChange_localization.{u, u} (T := T) (M := M) K hKge D comparison) ≪≫
    (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, u} (Localization T)).mapIso
      ((localizedSingleIso.{u} T D M).symm.op.prod (localizationDerivedIso.{u, u} T D K))

/-! ### The localized cohomology of derived Hom -/

/-- The chosen model of total derived extension of scalars along `A → T⁻¹A`, together with its
comparison transformation, is the model the localization-of-cohomology isomorphism
`CochainComplex.DerivedTensor.derivedExtensionScalarsLocalizationHomologyIso` is stated for. -/
public noncomputable abbrev localizationTotalDerived {A : Type u} [CommRing A]
    (T : Submonoid A) :
    CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, u, u}
      (algebraMap A (Localization T)) :=
  CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    (algebraMap A (Localization T))

/-- **The localization of the cohomology of derived Hom out of a finite module.** For a finite
`A`-module `M` and a bounded-below object `K` of `D(A)`, the localization at `T` of the finite
`A`-module `H^i(RHom_A(M, K))` is `H^i(RHom_{T⁻¹A}(M_T, K_T))`, read as an `A`-module through
restriction of scalars along `A → T⁻¹A`. -/
public noncomputable def localizedDerivedHomHomologyIso {A : Type u} [CommRing A]
    [IsNoetherianRing A] (T : Submonoid A) (K : DerivedCategory (ModuleCat.{u} A))
    (hKge : ∃ b : ℤ, K.IsGE b) (i : ℤ) (M : ModuleCat.{u} A) [Module.Finite A M] :
    (CochainComplex.DerivedTensor.localizedModuleFunctor.{u, u} T).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
          ((Dualizing.dualizingDerivedHomFunctor.{u, u} A K).obj
            (.op ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M)))) ≅
      (ModuleCat.restrictScalars (algebraMap A (Localization T))).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization T)) i).obj
          ((Dualizing.dualizingDerivedHomFunctor.{u, u} (Localization T)
              ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategory.obj K)).obj
            (.op ((DerivedCategory.singleFunctor (ModuleCat.{u} (Localization T)) 0).obj
              ((ModuleCat.localizedModuleFunctor.{u} T).obj M))))) :=
  ((CochainComplex.DerivedTensor.derivedExtensionScalarsLocalizationHomologyIso.{u, u, u}
      (R := A) (A := Localization T) (S := T) i).app
    ((Dualizing.dualizingDerivedHomFunctor.{u, u} A K).obj
      (.op ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M)))).symm ≪≫
    (ModuleCat.restrictScalars (algebraMap A (Localization T))).mapIso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization T)) i).mapIso
        (localizedDerivedHomIso.{u} T K (localizationTotalDerived.{u} T)
          (localizationTotalDerived.{u} T).comparison
          (hD := (localizationTotalDerived.{u} T).isLeftDerived) M hKge))

/-! ### Localizing `Ext` out of a finite module, naturally in the module -/

/-- **Localizing `Ext` out of a finite module, as a linear equivalence.** For a Noetherian ring
`A`, a submonoid `T`, a finite `A`-module `M` and a bounded-below `K` of `D(A)`, the localization
of `Ext^i_A(M, K)` at `T` is `Ext^i_{T⁻¹A}(T⁻¹M, T⁻¹K)`, linearly over `T⁻¹A`.

The identification is `Dualizing.localizedDerivedHomHomologyIso` conjugated by the Ext--cohomology
comparison `Dualizing.extIntoOmegaAtLinearEquiv` over `A` and over `T⁻¹A`, and that is what makes
it natural in `M`, which is `Dualizing.localizedExtLinearEquivOfDerivedHom_naturality`. -/
public noncomputable def localizedExtLinearEquivOfDerivedHom
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (T : Submonoid A) (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (K : DerivedCategory (ModuleCat.{u} A))
    (hKge : ∃ b : ℤ, K.IsGE b) (i : ℤ) :
    LocalizedModule T (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M)) K i) ≃ₗ[
        Localization T]
    DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (Localization T)) 0).obj
        ((ModuleCat.localizedModuleFunctor.{u} T).obj (ModuleCat.of A M)))
      ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategory.obj K) i := by
  letI : Module A ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization T)) i).obj
      ((Dualizing.dualizingDerivedHomFunctor.{u, u} (Localization T)
          ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategory.obj K)).obj
        (.op ((DerivedCategory.singleFunctor (ModuleCat.{u} (Localization T)) 0).obj
          ((ModuleCat.localizedModuleFunctor.{u} T).obj (ModuleCat.of A M)))))) :=
    Module.compHom _ (algebraMap A (Localization T))
  haveI : IsScalarTower A (Localization T)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization T)) i).obj
        ((Dualizing.dualizingDerivedHomFunctor.{u, u} (Localization T)
            ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategory.obj K)).obj
          (.op ((DerivedCategory.singleFunctor (ModuleCat.{u} (Localization T)) 0).obj
            ((ModuleCat.localizedModuleFunctor.{u} T).obj (ModuleCat.of A M)))))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module A (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (Localization T)) 0).obj
        ((ModuleCat.localizedModuleFunctor.{u} T).obj (ModuleCat.of A M)))
      ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategory.obj K) i) :=
    Module.compHom _ (algebraMap A (Localization T))
  haveI : IsScalarTower A (Localization T) (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (Localization T)) 0).obj
        ((ModuleCat.localizedModuleFunctor.{u} T).obj (ModuleCat.of A M)))
      ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategory.obj K) i) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (((IsLocalizedModule.mapEquiv T
        (LocalizedModule.mkLinearMap T (DerivedCategory.Ext
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M)) K i))
        (LocalizedModule.mkLinearMap T
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
            ((Dualizing.dualizingDerivedHomFunctor.{u, u} A K).obj
              (.op ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
                (ModuleCat.of A M)))))) (Localization T)
        (Dualizing.extIntoOmegaAtLinearEquiv.{u, u} A K i
          (ModuleCat.of A M))).restrictScalars A).trans
      ((localizedDerivedHomHomologyIso.{u} T K hKge i (ModuleCat.of A M)).toLinearEquiv.trans
        ((Dualizing.extIntoOmegaAtLinearEquiv.{u, u} (Localization T)
          ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategory.obj K) i
          ((ModuleCat.localizedModuleFunctor.{u} T).obj
            (ModuleCat.of A M))).symm.restrictScalars A))).extendScalarsOfIsLocalization T
    (Localization T)

end Naturality

end Dualizing

end

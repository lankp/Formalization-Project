/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalizedExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedLocalization
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology

/-!
# Localization of the modules `Ext`

Let `A` be a Noetherian ring, `T` a multiplicative subset, `M` a finite module and `K` a bounded
below object of `D(A)`. The localization of `RHom_A(M, K)` at `T` is the derived Hom of the
localizations over `T⁻¹A`. So the localization of `Ext^i_A(M, K)` is the module `Ext^i` of the
localizations.

## Main definitions

* `Dualizing.localizedDerivedHomIso`: the isomorphism of the derived Hom objects.
* `Dualizing.localizedDerivedHomHomologyIso`: the isomorphism of their cohomology.
* `Dualizing.localizedExtLinearEquivOfDerivedHom`: the linear isomorphism of the modules `Ext^i`.

## Main results

* `Dualizing.isIso_derivedHomBaseChange_localization`: the base change map of derived Hom along
  `A → T⁻¹A` is an isomorphism.

## References

* [Stacks Project, Tag 0E1V](https://stacks.math.columbia.edu/tag/0E1V)
* [Stacks Project, Tag 0EFX](https://stacks.math.columbia.edu/tag/0EFX)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- Let `M` be a finite module over a Noetherian ring `A` and `K` bounded below. The base change map
of `RHom_A(M, K)` along `A → T⁻¹A` is an isomorphism. -/
theorem isIso_derivedHomBaseChange_localization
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

/-- The transformations from a derived extension of scalars along `A → T⁻¹A` to the extension of
scalars of complexes. It is an abbreviation, since it is a type of morphisms. -/
abbrev DerivedExtensionScalarsComparison {A : Type u} [CommRing A] (T : Submonoid A)
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, u, u}
      (algebraMap A (Localization T))) : Type _ :=
  DerivedCategory.Q ⋙ D.functor ⟶
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization T))).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The derived extension of scalars of a module `M` in degree zero is its localization in degree
zero. -/
noncomputable def localizedSingleIso {A : Type u} [CommRing A] (T : Submonoid A)
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, u, u}
      (algebraMap A (Localization T)))
    (M : ModuleCat.{u} A) :
    D.functor.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (Localization T)) 0).obj
        ((ModuleCat.localizedModuleFunctor.{u} T).obj M) :=
  localizationDerivedIso.{u, u} T D ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) ≪≫
    ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategorySingleFunctor 0).app M

/-- Let `M` be finite and `K` bounded below. The derived extension of scalars of `RHom_A(M, K)` is
the derived Hom of the localizations over `T⁻¹A`. -/
noncomputable def localizedDerivedHomIso {A : Type u} [CommRing A] [IsNoetherianRing A]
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

/-- The chosen derived extension of scalars along `A → T⁻¹A`. It is an abbreviation, since it is a
value of `totalDerivedExtensionScalars`. -/
noncomputable abbrev localizationTotalDerived {A : Type u} [CommRing A]
    (T : Submonoid A) :
    CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, u, u}
      (algebraMap A (Localization T)) :=
  CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    (algebraMap A (Localization T))

/-- Let `M` be finite and `K` bounded below. The localization of `Hⁱ(RHom_A(M, K))` is `Hⁱ` of the
derived Hom of the localizations over `T⁻¹A`. -/
noncomputable def localizedDerivedHomHomologyIso {A : Type u} [CommRing A]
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

/-- An `A`-linear isomorphism of a localization with a module over `T⁻¹A` is linear over `T⁻¹A`. -/
noncomputable def localizedModuleEquivOfRestrictScalars {A : Type u} [CommRing A]
    (T : Submonoid A) {M : Type u} [AddCommGroup M] [Module A M]
    {N : ModuleCat.{u} (Localization T)}
    (e : LocalizedModule T M ≃ₗ[A]
      (ModuleCat.restrictScalars (algebraMap A (Localization T))).obj N) :
    LocalizedModule T M ≃ₗ[Localization T] N :=
  let : Module A N := Module.compHom _ (algebraMap A (Localization T))
  have : IsScalarTower A (Localization T) N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e' : LocalizedModule T M ≃ₗ[A] N := e
  e'.extendScalarsOfIsLocalization T (Localization T)

/-- Let `M` be finite and `K` bounded below. The localization of `Ext^i_A(M, K)` is the module
`Ext^i` of the localizations over `T⁻¹A`. -/
noncomputable def localizedExtLinearEquivOfDerivedHom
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
  exact (IsLocalizedModule.mapEquiv T
      (LocalizedModule.mkLinearMap T (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M)) K i))
      (LocalizedModule.mkLinearMap T
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
          ((Dualizing.dualizingDerivedHomFunctor.{u, u} A K).obj
            (.op ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M))))))
      (Localization T) (Dualizing.extIntoOmegaAtLinearEquiv.{u, u} A K i (ModuleCat.of A M))).trans
    ((localizedModuleEquivOfRestrictScalars T
        (localizedDerivedHomHomologyIso.{u} T K hKge i (ModuleCat.of A M)).toLinearEquiv).trans
      (Dualizing.extIntoOmegaAtLinearEquiv.{u, u} (Localization T)
        ((ModuleCat.localizedModuleFunctor.{u} T).mapDerivedCategory.obj K) i
        ((ModuleCat.localizedModuleFunctor.{u} T).obj (ModuleCat.of A M))).symm)

end Dualizing

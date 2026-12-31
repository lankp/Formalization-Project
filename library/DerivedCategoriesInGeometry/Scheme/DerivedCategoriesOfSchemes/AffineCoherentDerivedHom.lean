/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineCoherentDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePseudoCoherentDerivedHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedBoundedBelow
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.CommutativeAlgebra.Ext.DerivedFiniteness
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
import Preliminaries.Tags.StacksAttribute

/-!
# Coherence of the derived internal Hom of two associated complexes on an affine scheme

Let `R` be a Noetherian ring and `X = Spec R`. If `K` is an object of `D⁻_Coh(R)` and `L` an object
of `D⁺_Coh(R)`, then `R𝓗om_{𝒪_X}(K̃, L̃)` lies in `D⁺_Coh(𝒪_X)`. This is the affine case of
[Stacks, Tag 0D0C]. By [Stacks, Tag 0A6H] the complex is associated to `RHom_R(K, L)`, which has
finite cohomology modules.

## Main results

* `AlgebraicGeometry.isCoherent_homology_affineDerivedSheafHom` — every cohomology sheaf of
  `R𝓗om_{𝒪_X}(K̃, L̃)` is coherent.
* `AlgebraicGeometry.derivedCategoryBPlus_coherent_affineDerivedSheafHom` — the packaged form,
  membership in `D⁺_Coh(𝒪_X)`, stated with the two hypotheses as membership in `D⁻_Coh(R)` and
  `D⁺_Coh(R)`.

## References

* [Stacks, Tag 0D0C](https://stacks.math.columbia.edu/tag/0D0C)
* [Stacks, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
* [Stacks, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

universe u

namespace AlgebraicGeometry

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

/-! ### Seating the tensor instances -/

section TensorInstances

variable {Y : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} Y)

/-- The total complexes of the tensor double complexes of complexes of `𝒪_Y`-modules exist. -/
private instance hasMapBifunctorSheafTensor :
    ∀ K₁ K₂ : HomologicalComplex
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Rc))
        (ComplexShape.up ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂
        (DCAG.SheafOfModules.Tensor.sheafTensor Rc) (ComplexShape.up ℤ) :=
  fun _ _ ↦ inferInstance

end TensorInstances

variable (R : CommRingCat.{u})

/-- The degree-`n` cohomology sheaf of a derived sheafification is the sheaf associated with the
degree-`n` cohomology module: sheafification is exact, so it commutes with taking cohomology. -/
private def homologyTildeDerivedIso (M : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    (DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        ((tilde.functor R).mapDerivedCategory.obj M) ≅
      tilde ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) :=
  (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (tilde.functor R) n).app M

/-- The cohomology sheaves of a derived sheafification are coherent as soon as the cohomology
modules are finite. Over a Noetherian ring the sheaf associated with a finite module is
coherent ([Stacks, Tag 01XZ]), and the degree-`n` cohomology sheaf of a sheafification is the
sheaf associated with the degree-`n` cohomology module. -/
theorem isCoherent_homology_tildeDerived [IsNoetherianRing R]
    (M : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (h : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M)) :
    SheafOfModules.IsCoherent
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        ((tilde.functor R).mapDerivedCategory.obj M)) :=
  have := h
  (DCAG.SheafOfModules.coherentModules (Spec R).ringCatSheaf).prop_of_iso
    (homologyTildeDerivedIso R M n).symm
    (DCAG.AlgebraicGeometry.CoherentTFAE.isCoherent_tilde _)

/-- The cohomology sheaf of a derived sheafification vanishes where the cohomology module does. -/
private theorem isZero_homology_tildeDerived (M : DerivedCategory (ModuleCat.{u} R)) (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :
    IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj
      ((tilde.functor R).mapDerivedCategory.obj M)) :=
  ((homologyTildeDerivedIso R M i).isZero_iff).2 ((tilde.functor R).map_isZero h)

/-- The complex of sheaves associated to an object of `D(R)` whose cohomology vanishes above some
degree is bounded above. -/
theorem isBoundedAbove_tildeDerived (M : DerivedCategory (ModuleCat.{u} R)) (d : ℤ)
    (hM : ∀ i : ℤ, d < i → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :
    DerivedCategoryB.IsBoundedAbove ((tilde.functor R).mapDerivedCategory.obj M) :=
  ⟨d, fun i hi ↦
    isZero_homology_tildeDerived R M i (hM i hi)⟩

/-- The complex of sheaves associated to an object of `D(R)` whose cohomology vanishes below some
degree is bounded below. -/
theorem isBoundedBelow_tildeDerived (M : DerivedCategory (ModuleCat.{u} R)) (b : ℤ)
    (hM : ∀ i : ℤ, i < b → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :
    DerivedCategoryB.IsBoundedBelow ((tilde.functor R).mapDerivedCategory.obj M) :=
  ⟨b, fun i hi ↦
    isZero_homology_tildeDerived R M i (hM i hi)⟩

variable [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `R` be a Noetherian ring, `K` an object of `D(R)` that vanishes in the degrees above `d` and
`L` one that vanishes in the degrees below `b`, both with finite cohomology modules. Then every
cohomology sheaf of `R𝓗om_{𝒪_{Spec R}}(K̃, L̃)` is coherent. -/
theorem isCoherent_homology_affineDerivedSheafHom [IsNoetherianRing R]
    (K L : DerivedCategory (ModuleCat.{u} R)) (d b : ℤ)
    (hKle : K.IsLE d) (hLge : L.IsGE b)
    (hK : ∀ k : ℤ, Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) k).obj K))
    (hL : ∀ k : ℤ, Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) k).obj L)) (n : ℤ) :
    SheafOfModules.IsCoherent
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
            (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
              ((tilde.functor R).mapDerivedCategory.obj L))) := by
  have hKpc : DCAG.PseudoCoherence.IsPseudoCoherent K := by
    have := hKle
    refine ((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
      K 0 (R : Type u)).2.1).2 ⟨⟨d, fun i hi ↦ ?_⟩, hK⟩
    exact DerivedCategory.isZero_of_isLE K d i hi
  have hLplus : (DerivedCategory.TStructure.t).plus L := ⟨b, hLge⟩
  have hfin := DCAG.DerivedHom.finite_homology_derivedHom
    (DCAG.DerivedHom.derivedHomAdjunction (R := (R : Type u))) K L d b hKle hLge hK hL n
  exact (DCAG.SheafOfModules.coherentModules (Spec R).ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso
      (affinePseudoCoherentDerivedSheafHomIso R K L hKpc hLplus)).symm
    (isCoherent_homology_tildeDerived R _ n hfin)

/-- Let `R` be a Noetherian ring, `K` an object of `D⁻_Coh(R)` and `L` an object of `D⁺_Coh(R)`.
Then `R𝓗om_{𝒪_{Spec R}}(K̃, L̃)` lies in `D⁺_Coh(𝒪_{Spec R})`. This is [Stacks, Tag 0D0C] for the
complexes associated to `K` and `L` on an affine scheme. -/
@[stacks 0D0C "the coherence clause on Spec R, for sheafified D⁻_Coh and D⁺_Coh arguments"]
theorem derivedCategoryBPlus_coherent_affineDerivedSheafHom [IsNoetherianRing R]
    (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DerivedCategoryB.derivedCategoryBMinus
      (fun M : ModuleCat.{u} R ↦ Module.Finite R M) K)
    (hL : DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{u} R ↦ Module.Finite R M) L) :
    DerivedCategoryB.derivedCategoryBPlus (A := (Spec R).Modules)
      (DCAG.SheafOfModules.coherentModules (Spec R).ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
            ((tilde.functor R).mapDerivedCategory.obj L)) := by
  obtain ⟨d, hd⟩ := hK.1
  obtain ⟨b, hb⟩ := hL.1
  have hKle : K.IsLE (d + 1) :=
    (DerivedCategory.isLE_iff K (d + 1)).mpr fun i hi ↦ hd i (by lia)
  have hLge : L.IsGE b := (DerivedCategory.isGE_iff L b).mpr hb
  refine ⟨DCAG.SheafOfModules.isBoundedBelow_derivedSheafHom (Spec R).sheaf _ _
    (isBoundedAbove_tildeDerived R K d hd) (isBoundedBelow_tildeDerived R L b hb), fun n ↦ ?_⟩
  exact isCoherent_homology_affineDerivedSheafHom R K L (d + 1) b hKle hLge hK.2 hL.2 n

/-- The statement of `derivedCategoryBPlus_coherent_affineDerivedSheafHom` for the coherence
`SheafOfModules.IsCoherent` of a sheaf of modules: of finite type, and the kernel of every map from
a finite free module over an open is of finite type ([Stacks, Tag 01BW]). -/
theorem derivedCategoryBPlus_isCoherent_affineDerivedSheafHom [IsNoetherianRing R]
    (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DerivedCategoryB.derivedCategoryBMinus
      (fun M : ModuleCat.{u} R ↦ Module.Finite R M) K)
    (hL : DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{u} R ↦ Module.Finite R M) L) :
    DerivedCategoryB.derivedCategoryBPlus (A := (Spec R).Modules)
      (fun M : (Spec R).Modules ↦ M.IsCoherent)
      (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
            ((tilde.functor R).mapDerivedCategory.obj L)) := by
  obtain ⟨hbd, hcoh⟩ := derivedCategoryBPlus_coherent_affineDerivedSheafHom R K L hK hL
  exact ⟨hbd, fun n ↦ hcoh n⟩

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FiniteTypeII/ModuleFlatLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.FiniteTypeII.WeaklyAssociatedPointsFinite
public import SchemeTheory.MoreOnFlatness.Flat.FlatLocusFiniteModuleOpenness
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Openness of the flat locus of a module of finite type

Let $f : X → S$ be locally of finite presentation and let $F$ be a quasi-coherent
$\mathcal O_X$-module of finite type. If the weakly associated points of $S$ are locally finite,
then the set of the points at which $F$ is flat over $S$ is open.

## Main results

* `AlgebraicGeometry.isOpen_flatLocus`

## References

* [Stacks Project, Tag 05IK](https://stacks.math.columbia.edu/tag/05IK)
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

noncomputable section

/-- Let `B` be an `A`-algebra and let `M` be a `B`-module. The stalk of `M~` at a prime is flat over
`A` if and only if the localization of `M` is. -/
private theorem flat_tilde_stalk_iff {A B : CommRingCat.{u}} (φ : A ⟶ B) (M : ModuleCat.{u} B)
    (q : PrimeSpectrum B) :
    letI : Algebra A B := φ.hom.toAlgebra
    letI : Module A M := Module.compHom M φ.hom
    letI : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
    letI : Module A ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
    Module.Flat A ((tilde M).presheaf.stalk q) ↔
      Module.Flat A (LocalizedModule.AtPrime q.asIdeal M) := by
  let : Algebra A B := φ.hom.toAlgebra
  let : Module A M := Module.compHom M φ.hom
  have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module A ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
  have : IsScalarTower A B ((tilde M).presheaf.stalk q) := .of_algebraMap_smul fun _ _ ↦ rfl
  let e : LocalizedModule.AtPrime q.asIdeal M ≃ₗ[B] ((tilde M).presheaf.stalk q) :=
    IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap _ M) (tilde.toStalk M q).hom
  exact (Module.Flat.equiv_iff (e.restrictScalars A)).symm

/-- Let `V` be an affine open subscheme of `S` and let `φ : Γ(S, V) ⟶ B`. The sheaf `M~` on `Spec B`
is flat over `S` at a point if and only if its stalk is flat over `Γ(S, V)`. -/
private theorem isFlatOverAt_tilde_iff_flat_stalk
    {S : Scheme.{u}} {V : S.Opens} (hV : IsAffineOpen V)
    {B : CommRingCat.{u}} (φ : Γ(S, V) ⟶ B) (M : ModuleCat.{u} B) (q : PrimeSpectrum B) :
    IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom (tilde M) q ↔
      (letI : Module Γ(S, V) ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
       Module.Flat Γ(S, V) ((tilde M).presheaf.stalk q)) := by
  have hx : (Spec.map φ ≫ hV.fromSpec) q ∈ V := hV.range_fromSpec.le ⟨Spec.map φ q, rfl⟩
  let : Module ((Spec B).presheaf.stalk q) ((tilde M).presheaf.stalk q) :=
    Scheme.Modules.moduleStalkPresheaf (tilde M) q
  refine (flatOverAt_iff_flat_sectionsStalk (Spec.map φ ≫ hV.fromSpec) (tilde M) hV q hx).trans ?_
  exact iff_of_eq (congrArg (@Module.Flat Γ(S, V) ((tilde M).presheaf.stalk q) _ _)
    (Module.ext' _ _ fun a m ↦ congrArg (fun t : Γ(S, V) ⟶ (Spec B).presheaf.stalk q ↦ t.hom a • m)
      (germ_spec_comp_stalkMap hV φ q hx)))

/-- Let `V` be an affine open subscheme of `S`, let `φ : Γ(S, V) ⟶ B` and let `F` be a
quasi-coherent module on `Spec B`. Then `F` is flat over `S` at a prime `q` if and only if the
localization of `Γ(Spec B, F)` at `q` is flat over `Γ(S, V)`. -/
theorem isFlatOverAt_spec_iff_flat_localizedModule {S : Scheme.{u}} {V : S.Opens}
    (hV : IsAffineOpen V) {B : CommRingCat.{u}} (φ : Γ(S, V) ⟶ B) (F : (Spec B).Modules)
    [F.IsQuasicoherent] (q : PrimeSpectrum B) :
    letI : Algebra Γ(S, V) B := φ.hom.toAlgebra
    letI : Module Γ(S, V) (moduleSpecΓFunctor.obj F) := Module.compHom _ φ.hom
    letI : IsScalarTower Γ(S, V) B (moduleSpecΓFunctor.obj F) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F q ↔
      Module.Flat Γ(S, V) (LocalizedModule.AtPrime q.asIdeal (moduleSpecΓFunctor.obj F)) :=
  (flatOverAt_iff_of_iso _ (asIso F.fromTildeΓ).symm q).trans
    ((isFlatOverAt_tilde_iff_flat_stalk hV φ _ q).trans (flat_tilde_stalk_iff φ _ q))

/-- Let `V` be an affine open subscheme of `S` such that `Γ(S, V)` has finitely many weakly
associated primes and let `B` be a `Γ(S, V)`-algebra of finite presentation. The set of the points
of `Spec B` at which a quasi-coherent module of finite type is flat over `S` is open. -/
private theorem isOpen_flatOverAt_spec_of_finite_weakAss
    {S : Scheme.{u}} {V : S.Opens} (hV : IsAffineOpen V)
    {B : CommRingCat.{u}} (φ : Γ(S, V) ⟶ B) (hφ : RingHom.FinitePresentation φ.hom)
    (F : (Spec B).Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hA : (weaklyAssociatedPrimes Γ(S, V) Γ(S, V)).Finite) :
    IsOpen {q : Spec B | IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F q} := by
  let M := moduleSpecΓFunctor.obj F
  have : Module.Finite B M := moduleFinite_of_isFiniteType_qc B F
  let : Algebra Γ(S, V) B := φ.hom.toAlgebra
  let : Module Γ(S, V) M := Module.compHom M φ.hom
  have : IsScalarTower Γ(S, V) B M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Algebra.FinitePresentation Γ(S, V) B := RingHom.finitePresentation_algebraMap.mp hφ
  exact (congrArg IsOpen (Set.ext (isFlatOverAt_spec_iff_flat_localizedModule hV φ F))).mpr
    (DCAG.Flatness.isOpen_setOf_flat_localizedModule_atPrime_of_finite_weaklyAssociatedPrimes
      (S := B) (M := M) hA)

/-- Let `g : Y ⟶ S` be a morphism to a scheme with locally finite weakly associated points. Every
point of `Y` has an affine open neighbourhood over an affine open subscheme of `S` whose ring of
functions has finitely many weakly associated primes. -/
private theorem exists_affine_chart_of_locally_finite_weakAss
    {Y S : Scheme.{u}} (g : Y ⟶ S)
    (hS : ∀ s : S, ∃ W : S.Opens, s ∈ W ∧
      (schemeWeaklyAssociatedPoints S ∩ (W : Set S)).Finite) (y : Y) :
    ∃ (W : S.Opens) (V : Y.Opens), IsAffineOpen W ∧
      (weaklyAssociatedPrimes (Γ(S, W) : Type u) (Γ(S, W) : Type u)).Finite ∧
      IsAffineOpen V ∧ V ≤ g ⁻¹ᵁ W ∧ y ∈ V := by
  obtain ⟨W₀, hgyW₀, hW₀fin⟩ := hS (g y)
  obtain ⟨_, ⟨W, hW, rfl⟩, hgyW, hWW₀⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hgyW₀ W₀.2
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hgyW (g ⁻¹ᵁ W).2
  exact ⟨W, V, hW, weaklyAssociatedPrimes_sections_finite (SheafOfModules.unit S.ringCatSheaf) hW
    hWW₀ hW₀fin, hV, hVW, hyV⟩

/-- Let `f : X ⟶ S` be locally of finite presentation and let `F` be a quasi-coherent module of
finite type. If the weakly associated points of `S` are locally finite, then the set of the points
at which `F` is flat over `S` is open. -/
@[stacks 05IK "openness of the relative flat locus"]
theorem isOpen_flatLocus
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hS : ∀ s : S, ∃ W : S.Opens, s ∈ W ∧
      (schemeWeaklyAssociatedPoints S ∩ (W : Set S)).Finite) :
    IsOpen (flatLocus f F) := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨W, V, hW, hWA, hV, hVW, hxV⟩ := exists_affine_chart_of_locally_finite_weakAss f hS x
  let φ : Γ(S, W) ⟶ Γ(X, V) := f.appLE W V hVW
  let j : Spec Γ(X, V) ⟶ X := hV.fromSpec
  let _ : IsOpenImmersion j := hV.isOpenImmersion_fromSpec
  let G : (Spec Γ(X, V)).Modules := F.restrict j
  have : G.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j F
  have : G.IsFiniteType := DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict j F
  have hjf : Spec.map φ ≫ hW.fromSpec = j ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hW hV hVW
  have hO : IsOpen {q : Spec Γ(X, V) | IsFlatOverAt (j ≫ f).toLRSHom.toShHom G q} := by
    rw [← hjf]
    exact isOpen_flatOverAt_spec_of_finite_weakAss hW φ
      (f.finitePresentation_appLE hW hV hVW) G hWA
  have heq : {q : Spec Γ(X, V) | IsFlatOverAt (j ≫ f).toLRSHom.toShHom G q} =
      j ⁻¹' flatLocus f F := Set.ext fun q => isFlatOverAt_restrict_iff j f F q
  refine ⟨j '' (j ⁻¹' flatLocus f F), Set.image_preimage_subset j _,
    j.isOpenEmbedding.isOpenMap _ (heq ▸ hO), ?_⟩
  obtain ⟨q, hq⟩ : x ∈ Set.range j := by
    rw [show Set.range j = _ from hV.range_fromSpec]
    exact hxV
  exact ⟨q, by simpa only [Set.mem_preimage, hq] using hx, hq⟩

end

end AlgebraicGeometry

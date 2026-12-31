/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/SectionsUniversalInjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import SchemeTheory.MoreOnFlatness.Flattening.MonoAfterBaseChange
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformFlatnessShortExact
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.EtaleSquare

/-!
# Homomorphisms that are universally injective on sections

Let `f : X ⟶ S` be a morphism and `α` a homomorphism of quasi-coherent modules on `X` whose
map of sections over an affine open is universally injective [Stacks, Tag 058K] over the ring of an
affine open of `S`.

## Main definitions

* `AlgebraicGeometry.schemeAppLinearMap`: the map of sections of a homomorphism of modules, as a
  linear map.
* `AlgebraicGeometry.pullbackFromSpecSectionsIso`: the sections of `M` over an affine open `U` are
  the global sections of its pullback to `Spec Γ(X, U)`.

## Main results

* `AlgebraicGeometry.mono_of_universallyInjective_sections_of_isAffine`: for `X` and `S` affine, `α`
  is a monomorphism.
* `AlgebraicGeometry.isFlatOverAt_cokernel_of_universallyInjective_sections`: if the target of `α`
  is flat over `S` at a point, then so is the cokernel.
* `AlgebraicGeometry.isFlatOver_restrict_cokernel_of_universallyInjective_sections_of_isAffine`: the
  same over an open of `S`.
* `AlgebraicGeometry.universallyInjective_moduleSpecΓ_of_sections`: the map of global sections of
  the pullback of `α` to `Spec Γ(X, U)` is universally injective.

## References

* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
* [Stacks Project, Tag 058K](https://stacks.math.columbia.edu/tag/058K)
* [Stacks Project, Tag 058P](https://stacks.math.columbia.edu/tag/058P)
* [Stacks Project, Tag 05CL](https://stacks.math.columbia.edu/tag/05CL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.AssociatedPointsMono
open DCAG.AlgebraicGeometry.AssociatedPointPrime

universe u

namespace AlgebraicGeometry

/-- A universally injective map is injective. -/
private theorem injective_of_universallyInjective {R M N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {g : M →ₗ[R] N}
    (hg : _root_.UniversallyInjective g) : Function.Injective g := by
  intro a b hab
  have h : (g.rTensor R) (a ⊗ₜ[R] (1 : R)) = (g.rTensor R) (b ⊗ₜ[R] (1 : R)) := by
    simp only [LinearMap.rTensor_tmul, hab]
  simpa using congrArg (TensorProduct.rid R M) (hg R h)

/-- Let `M₁ → M₂ → M₃ → 0` be exact with `M₁ → M₂` universally injective and `M₂` flat.  Then `M₃`
is flat [Stacks, Tag 058P]. -/
private theorem flat_quotient_of_universallyInjective
    {R M₁ M₂ M₃ : Type u} [CommRing R]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (u : M₁ →ₗ[R] M₂) (v : M₂ →ₗ[R] M₃)
    (hu : _root_.UniversallyInjective u) (hex : Function.Exact u v)
    (hv : Function.Surjective v) (hM₂ : Module.Flat R M₂) :
    Module.Flat R M₃ := by
  exact (UniversallyExact.flat_of_middle_flat u v
    ⟨injective_of_universallyInjective hu, hv, hex, hu⟩ hM₂).2

/-- The sequence of stalks `F_x → G_x → (coker α)_x` is exact. -/
private theorem exact_schemeStalkMap_cokernel {X : Scheme.{u}} {F G : X.Modules}
    (α : F ⟶ G) (x : X) :
    Function.Exact (schemeStalkMap α x) (schemeStalkMap (cokernel.π α) x) := by
  let A : X.Modules ⥤ AddCommGrpCat.{u} :=
    Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hA : ∀ D : ShortComplex X.Modules, D.Exact → (D.map A).Exact := fun D hD ↦
    (SheafOfModules.exact_iff_stalkShortComplex_exact _ D).mp hD x
  have h := hA (ShortComplex.cokernelSequence α) (ShortComplex.cokernelSequence_exact α)
  exact (ShortComplex.ab_exact_iff_function_exact _).mp h

/-- The map of stalks `G_x → (coker α)_x` is surjective. -/
private theorem surjective_schemeStalkMap_cokernelπ {X : Scheme.{u}} {F G : X.Modules}
    (α : F ⟶ G) (x : X) :
    Function.Surjective (schemeStalkMap (cokernel.π α) x) := by
  let A : X.Modules ⥤ AddCommGrpCat.{u} :=
    Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have : PreservesFiniteColimits A :=
    (Scheme.Modules.presheafStalk_preservesFiniteLimitsAndColimits x).2
  have hepi : Epi (A.map (cokernel.π α)) := preserves_epi_of_preservesColimit A (cokernel.π α)
  exact (AddCommGrpCat.epi_iff_surjective (A.map (cokernel.π α))).mp hepi

/-- A map that is isomorphic to a universally injective map is universally injective. -/
theorem universallyInjective_of_linearEquiv
    {R : Type u} [CommRing R] {M N M' N' : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {g : M →ₗ[R] N} {g' : M' →ₗ[R] N'}
    (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N')
    (hcomm : ∀ m, eN (g m) = g' (eM m))
    (hg : _root_.UniversallyInjective g) : _root_.UniversallyInjective g' := by
  intro Q _ _
  have hsq : ∀ t : TensorProduct R M Q,
      (g'.rTensor Q) ((eM.rTensor Q) t) = (eN.rTensor Q) ((g.rTensor Q) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul m q =>
      simp only [LinearEquiv.rTensor, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        LinearMap.rTensor_tmul, hcomm]
  intro uu vv huv
  obtain ⟨a, rfl⟩ := (eM.rTensor Q).surjective uu
  obtain ⟨b, rfl⟩ := (eM.rTensor Q).surjective vv
  rw [hsq, hsq] at huv
  exact congrArg (fun t => (eM.rTensor Q) t) (hg Q ((eN.rTensor Q).injective huv))

/-- The map of sections over `U` of a homomorphism of modules, as a linear map. -/
noncomputable def schemeAppLinearMap {X : Scheme.{u}} {G F : X.Modules}
    (α : G ⟶ F) (U : X.Opens) : Γ(G, U) →ₗ[Γ(X, U)] Γ(F, U) where
  toFun := α.app U
  map_add' := map_add _
  map_smul' := fun r s => α.app_smul r s

/-- The map of stalks at `x` of a homomorphism of modules, as a linear map over the sections over an
open `U` that contains `x`. -/
private noncomputable def schemeStalkSectionsLinearMap {X : Scheme.{u}} {G F : X.Modules}
    (α : G ⟶ F) {U : X.Opens} {x : X} (hx : x ∈ U) :
    letI := sectionsStalkModule G hx
    letI := sectionsStalkModule F hx
    G.presheaf.stalk x →ₗ[Γ(X, U)] F.presheaf.stalk x :=
  letI := sectionsStalkModule G hx
  letI := sectionsStalkModule F hx
  { toFun := schemeStalkMap α x
    map_add' := (schemeStalkMap α x).hom.map_add
    map_smul' := fun r m => by
      rw [smul_stalk_eq G hx r m, RingHom.id_apply, smul_stalk_eq F hx r]
      exact (stalkLinearMap G F α x).map_smul _ m }

/-- The germ maps are compatible with the maps of sections and of stalks. -/
private theorem germₗ_comp_schemeAppLinearMap {X : Scheme.{u}} {G F : X.Modules}
    (α : G ⟶ F) {U : X.Opens} {x : X} (hx : x ∈ U) :
    letI := sectionsStalkModule G hx
    letI := sectionsStalkModule F hx
    (germₗ F hx) ∘ₗ (schemeAppLinearMap α U) =
      (schemeStalkSectionsLinearMap α hx) ∘ₗ (germₗ G hx) := by
  let := sectionsStalkModule G hx
  let := sectionsStalkModule F hx
  apply LinearMap.ext
  intro s
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx α.mapPresheaf s).symm

/-- Let `x` be a point of an affine open `U`.  If the map of sections of `α` over `U` is universally
injective over `R`, then so is the map of stalks at `x`. -/
private theorem universallyInjective_schemeStalk_of_sections
    {X : Scheme.{u}} {G F : X.Modules} [G.IsQuasicoherent] [F.IsQuasicoherent]
    (α : G ⟶ F) {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    {R : Type u} [CommRing R] [Algebra R Γ(X, U)]
    [Module R Γ(G, U)] [IsScalarTower R Γ(X, U) Γ(G, U)]
    [Module R Γ(F, U)] [IsScalarTower R Γ(X, U) Γ(F, U)]
    (hα : _root_.UniversallyInjective ((schemeAppLinearMap α U).restrictScalars R)) :
    letI := sectionsStalkModule G hx
    letI := sectionsStalkModule F hx
    letI : Module R (G.presheaf.stalk x) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module R (F.presheaf.stalk x) := Module.compHom _ (algebraMap R Γ(X, U))
    haveI : IsScalarTower R Γ(X, U) (G.presheaf.stalk x) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    haveI : IsScalarTower R Γ(X, U) (F.presheaf.stalk x) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    _root_.UniversallyInjective
      ((schemeStalkSectionsLinearMap α hx).restrictScalars R) := by
  let := sectionsStalkModule G hx
  let := sectionsStalkModule F hx
  let : Module R (G.presheaf.stalk x) := Module.compHom _ (algebraMap R Γ(X, U))
  let : Module R (F.presheaf.stalk x) := Module.compHom _ (algebraMap R Γ(X, U))
  have : IsScalarTower R Γ(X, U) (G.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R Γ(X, U) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have := (hU.primeIdealOf ⟨x, hx⟩).isPrime
  have := isLocalizedModule_germₗ G hU hx
  have := isLocalizedModule_germₗ F hU hx
  exact fun Q _ _ ↦ IsLocalizedModule.rTensor_injective_of_rTensor_injective
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (germₗ G hx) (germₗ F hx) (schemeAppLinearMap α U)
    (schemeStalkSectionsLinearMap α hx) (germₗ_comp_schemeAppLinearMap α hx).symm Q (hα Q)

/-- If the map of sections of `α` over an affine open `U` is universally injective over some ring,
then the maps of stalks at the points of `U` are injective. -/
private theorem injective_schemeStalkMap_of_sections
    {X : Scheme.{u}} {G F : X.Modules} [G.IsQuasicoherent] [F.IsQuasicoherent]
    (α : G ⟶ F) {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    {R : Type u} [CommRing R] [Algebra R Γ(X, U)]
    [Module R Γ(G, U)] [IsScalarTower R Γ(X, U) Γ(G, U)]
    [Module R Γ(F, U)] [IsScalarTower R Γ(X, U) Γ(F, U)]
    (hα : _root_.UniversallyInjective ((schemeAppLinearMap α U).restrictScalars R)) :
    Function.Injective (schemeStalkMap α x) := by
  let := sectionsStalkModule G hx
  let := sectionsStalkModule F hx
  let : Module R (G.presheaf.stalk x) := Module.compHom _ (algebraMap R Γ(X, U))
  let : Module R (F.presheaf.stalk x) := Module.compHom _ (algebraMap R Γ(X, U))
  have : IsScalarTower R Γ(X, U) (G.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R Γ(X, U) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact injective_of_universallyInjective (universallyInjective_schemeStalk_of_sections α hU hx hα)

/-- If the map of stalks of `α` at a point `x` of an affine open `U` is bijective, then so is the
localization of the map of sections over `U` at the prime ideal of `x`. -/
theorem bijective_localizedMap_schemeAppLinearMap {X : Scheme.{u}} {G F : X.Modules}
    [G.IsQuasicoherent] [F.IsQuasicoherent] (α : G ⟶ F) {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) (h : Function.Bijective (schemeStalkMap α x)) :
    Function.Bijective (LocalizedModule.map (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (schemeAppLinearMap α U)) := by
  let := sectionsStalkModule G hx
  let := sectionsStalkModule F hx
  let S := (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have := isLocalizedModule_germₗ G hU hx
  have := isLocalizedModule_germₗ F hU hx
  have hmap : IsLocalizedModule.map S (germₗ G hx) (germₗ F hx) (schemeAppLinearMap α U) =
      schemeStalkSectionsLinearMap α hx := by
    apply IsLocalizedModule.linearMap_ext S (germₗ G hx) (germₗ F hx)
    rw [IsLocalizedModule.map_comp, germₗ_comp_schemeAppLinearMap]
  refine (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    (germₗ G hx) (germₗ F hx)).mp ?_
  rw [hmap]
  exact h

/-- Let `V` be an affine open of `S` that contains `f x`.  Then `F` is flat over `S` at `x` if and
only if its stalk at `x` is flat over `Γ(S, V)`. -/
theorem isFlatOverAt_iff_flat_sectionsStalk
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    {V : S.Opens} (hV : IsAffineOpen V) (x : X) (hx : f x ∈ V) :
    AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F x ↔
      letI : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      letI : Module Γ(S, V) (F.presheaf.stalk x) :=
        Module.compHom _ (S.presheaf.germ V (f x) hx).hom
      Module.Flat Γ(S, V) (F.presheaf.stalk x) := by
  let : Algebra Γ(S, V) (S.presheaf.stalk (f x)) :=
    S.presheaf.algebra_section_stalk ⟨f x, hx⟩
  have : IsLocalization (hV.primeIdealOf ⟨f x, hx⟩).asIdeal.primeCompl
      (S.presheaf.stalk (f x)) := hV.isLocalization_stalk ⟨f x, hx⟩
  let : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  let : Module Γ(S, V) (F.presheaf.stalk x) :=
    Module.compHom _ (S.presheaf.germ V (f x) hx).hom
  have : IsScalarTower Γ(S, V) (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.flat_iff_of_isLocalization (S.presheaf.stalk (f x))
    (hV.primeIdealOf ⟨f x, hx⟩).asIdeal.primeCompl (F.presheaf.stalk x)

/-- Let `U` be an open of `X` over `V` that contains `x`.  The action of `Γ(S, V)` on the stalk at
`x` through `Γ(X, U)` is that through the local ring of `S` at `f x`. -/
theorem sectionsStalkModule_compHom_eq
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    {V : S.Opens} {U : X.Opens} (hUV : U ≤ f ⁻¹ᵁ V) {x : X} (hx : x ∈ U) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    letI := sectionsStalkModule F hx
    letI : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    (Module.compHom (F.presheaf.stalk x) (algebraMap Γ(S, V) Γ(X, U)) :
        Module Γ(S, V) (F.presheaf.stalk x)) =
      Module.compHom (F.presheaf.stalk x) (S.presheaf.germ V (f x) (hUV hx)).hom := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let := sectionsStalkModule F hx
  let : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  apply Module.ext'
  intro a m
  have hfx : f x ∈ V := hUV hx
  change (X.presheaf.germ U x hx) ((f.appLE V U hUV) a) • m =
    (f.stalkMap x) ((S.presheaf.germ V (f x) hfx) a) • m
  congr 1
  rw [Scheme.Hom.germ_stalkMap_apply]
  change (X.presheaf.germ U x hx) ((X.presheaf.map (homOfLE hUV).op) ((f.app V) a)) = _
  exact X.presheaf.germ_res_apply (homOfLE hUV) x hx ((f.app V) a)

/-- Let `R` act on `Γ(X, U)`, where `U` is an affine open that contains `x`, and let the map of
sections of `α` over `U` be universally injective over `R`.  If the stalk of `F` at `x` is flat over
`R`, then so is that of the cokernel of `α`. -/
private theorem flat_stalk_cokernel_of_universallyInjective_sections
    {X : Scheme.{u}} {G F : X.Modules} [G.IsQuasicoherent] [F.IsQuasicoherent]
    (α : G ⟶ F) {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    {R : Type u} [CommRing R] [Algebra R Γ(X, U)]
    [Module R Γ(G, U)] [IsScalarTower R Γ(X, U) Γ(G, U)]
    [Module R Γ(F, U)] [IsScalarTower R Γ(X, U) Γ(F, U)]
    (hα : _root_.UniversallyInjective ((schemeAppLinearMap α U).restrictScalars R))
    (hF : letI := sectionsStalkModule F hx
      letI : Module R (F.presheaf.stalk x) := Module.compHom _ (algebraMap R Γ(X, U))
      Module.Flat R (F.presheaf.stalk x)) :
    letI := sectionsStalkModule (cokernel α) hx
    letI : Module R ((cokernel α).presheaf.stalk x) := Module.compHom _ (algebraMap R Γ(X, U))
    Module.Flat R ((cokernel α).presheaf.stalk x) := by
  let _ (M : X.Modules) := sectionsStalkModule M hx
  let _ (M : X.Modules) : Module R (M.presheaf.stalk x) := Module.compHom _ (algebraMap R Γ(X, U))
  have _ (M : X.Modules) : IsScalarTower R Γ(X, U) (M.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact flat_quotient_of_universallyInjective
    ((schemeStalkSectionsLinearMap α hx).restrictScalars R)
    ((schemeStalkSectionsLinearMap (cokernel.π α) hx).restrictScalars R)
    (universallyInjective_schemeStalk_of_sections α hU hx hα) (exact_schemeStalkMap_cokernel α x)
    (surjective_schemeStalkMap_cokernelπ α x) hF

/-- Let `U` and `V` be affine opens of `X` and `S` such that `U` lies over `V`, and let the map of
sections of `α` over `U` be universally injective over `Γ(S, V)`.  If the target of `α` is flat over
`S` at a point `x` of `U`, then so is the cokernel of `α`. -/
theorem isFlatOverAt_cokernel_of_universallyInjective_sections
    {X S : Scheme.{u}} (f : X ⟶ S) {G F : X.Modules}
    [G.IsQuasicoherent] [F.IsQuasicoherent] (α : G ⟶ F)
    {V : S.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) {x : X} (hx : x ∈ U)
    (hα : letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
      letI : Module Γ(S, V) Γ(G, U) := Module.compHom _ (f.appLE V U hUV).hom
      letI : Module Γ(S, V) Γ(F, U) := Module.compHom _ (f.appLE V U hUV).hom
      haveI : IsScalarTower Γ(S, V) Γ(X, U) Γ(G, U) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      haveI : IsScalarTower Γ(S, V) Γ(X, U) Γ(F, U) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      _root_.UniversallyInjective
        ((schemeAppLinearMap α U).restrictScalars Γ(S, V)))
    (hF : AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F x) :
    AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom (cokernel α) x := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let : Module Γ(S, V) Γ(G, U) := Module.compHom _ (f.appLE V U hUV).hom
  let : Module Γ(S, V) Γ(F, U) := Module.compHom _ (f.appLE V U hUV).hom
  have : IsScalarTower Γ(S, V) Γ(X, U) Γ(G, U) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S, V) Γ(X, U) Γ(F, U) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [isFlatOverAt_iff_flat_sectionsStalk f F hV x (hUV hx),
    ← sectionsStalkModule_compHom_eq f F hUV hx] at hF
  refine (isFlatOverAt_iff_flat_sectionsStalk f (cokernel α) hV x (hUV hx)).mpr ?_
  rw [← sectionsStalkModule_compHom_eq f (cokernel α) hUV hx]
  exact flat_stalk_cokernel_of_universallyInjective_sections α hU hx hα hF

/-- The composite of `Γ(X, U) ≅ Γ(Spec Γ(X, U), ⊤)` with the comparison of sections along
`Spec Γ(X, U) ⟶ X` is the restriction along the equality of `U` with the image of `⊤`. -/
lemma fromSpecScalarComp {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) :
    (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (hU.fromSpec.appIso ⊤).inv =
      X.presheaf.map (eqToHom (by simp [hU.opensRange_fromSpec] :
        hU.fromSpec ''ᵁ ⊤ = U)).op := by
  have he : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  have happ : hU.fromSpec.appLE U ⊤ he = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    simp
  rw [← happ]
  exact Scheme.Hom.appLE_appIso_inv ..

/-- The restriction along the equality of `U` with the image of `⊤` is inverse to
`fromSpecScalarComp`. -/
lemma map_fromSpecScalar {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)
    (h : hU.fromSpec ''ᵁ ⊤ = U) (a : Γ(X, U)) :
    X.presheaf.map (eqToHom h.symm).op
      ((hU.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv a)) = a := by
  have ha := congrArg (fun k : Γ(X, U) ⟶ Γ(X, hU.fromSpec ''ᵁ ⊤) ↦ k a) (fromSpecScalarComp U hU)
  refine (congrArg (X.presheaf.map (eqToHom h.symm).op) ha).trans ?_
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  simp

/-- The sections of a module over an affine open `U` are the global sections of its restriction to
`Spec Γ(X, U)`. -/
def moduleSpecΓFromSpecIso {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U) :
    moduleSpecΓFunctor.obj (M.restrict hU.fromSpec) ≅ ModuleCat.of Γ(X, U) Γ(M, U) := by
  let hi : hU.fromSpec ''ᵁ ⊤ = U := by simp [hU.opensRange_fromSpec]
  let e := M.presheaf.mapIso (eqToIso hi.symm).op
  apply ModuleCat.isoMk e
  intro a
  ext x
  symm
  let x' : M.val.obj (Opposite.op (hU.fromSpec ''ᵁ ⊤)) := x
  let c : X.ringCatSheaf.obj.obj (Opposite.op (hU.fromSpec ''ᵁ ⊤)) :=
    (hU.fromSpec.appIso ⊤).inv
      ((Spec Γ(X, U)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso Γ(X, U)).inv a))
  have hc : X.presheaf.map (eqToHom hi.symm).op c = a := by
    dsimp only [c]
    simp only [homOfLE_refl, op_id]
    rw [(Spec Γ(X, U)).presheaf.map_id, CommRingCat.id_apply]
    exact map_fromSpecScalar U hU hi a
  change M.val.map (eqToHom hi.symm).op (c • x') =
    (show X.ringCatSheaf.obj.obj (Opposite.op U) from a) • M.val.map (eqToHom hi.symm).op x'
  exact (M.val.map_smul _ _ _).trans
    (congrArg (fun b : X.ringCatSheaf.obj.obj (Opposite.op U) ↦
      b • M.val.map (eqToHom hi.symm).op x') hc)

/-- The isomorphism `moduleSpecΓFromSpecIso` is natural in the module. -/
lemma moduleSpecΓFromSpecIso_naturality {X : Scheme.{u}} {M N : X.Modules}
    (g : M ⟶ N) (U : X.Opens) (hU : IsAffineOpen U) :
    moduleSpecΓFunctor.map ((Scheme.Modules.restrictFunctor hU.fromSpec).map g) ≫
        (moduleSpecΓFromSpecIso N U hU).hom =
      (moduleSpecΓFromSpecIso M U hU).hom ≫ g.val.app (Opposite.op U) := by
  ext x
  exact (PresheafOfModules.naturality_apply g.val
    (eqToHom (by simp [hU.opensRange_fromSpec] : U = hU.fromSpec ''ᵁ ⊤)).op x).symm

/-- The sections of a module over an affine open `U` are the global sections of its pullback to
`Spec Γ(X, U)`. -/
noncomputable def pullbackFromSpecSectionsIso {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pullback hU.fromSpec).obj M) ≅
      ModuleCat.of Γ(X, U) Γ(M, U) :=
  moduleSpecΓFunctor.mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app M).symm) ≪≫
    moduleSpecΓFromSpecIso M U hU

/-- The isomorphism `pullbackFromSpecSectionsIso` is natural in the module. -/
lemma pullbackFromSpecSectionsIso_naturality {X : Scheme.{u}} {M N : X.Modules}
    (g : M ⟶ N) (U : X.Opens) (hU : IsAffineOpen U) :
    moduleSpecΓFunctor.map ((Scheme.Modules.pullback hU.fromSpec).map g) ≫
        (pullbackFromSpecSectionsIso N U hU).hom =
      (pullbackFromSpecSectionsIso M U hU).hom ≫
        ModuleCat.ofHom (schemeAppLinearMap g U) := by
  have hnat := (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.naturality g
  dsimp only [pullbackFromSpecSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  simp only [Iso.app_inv]
  rw [← Category.assoc, ← Functor.map_comp, hnat, Functor.map_comp, Category.assoc,
    moduleSpecΓFromSpecIso_naturality]
  rfl

/-- Universal injectivity over `R` of a homomorphism of `A`-modules is invariant under
isomorphisms. -/
private theorem universallyInjective_restrictScalars_of_iso {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) {M N M' N' : ModuleCat.{u} A} {g : M ⟶ N} {g' : M' ⟶ N'} (eM : M ≅ M')
    (eN : N ≅ N') (h : g ≫ eN.hom = eM.hom ≫ g')
    (hg : _root_.UniversallyInjective ((ModuleCat.restrictScalars φ).map g).hom) :
    _root_.UniversallyInjective ((ModuleCat.restrictScalars φ).map g').hom :=
  universallyInjective_of_linearEquiv ((ModuleCat.restrictScalars φ).mapIso eM).toLinearEquiv
    ((ModuleCat.restrictScalars φ).mapIso eN).toLinearEquiv
    (fun m ↦ congrArg (fun k : M ⟶ N' ↦ k m) h) hg

/-- Let `U` be an affine open of `X` over an open `V` of `S`.  If the map of sections of `α` over
`U` is universally injective over `Γ(S, V)`, then so is the map of global sections of the pullback
of `α` to `Spec Γ(X, U)`. -/
theorem universallyInjective_moduleSpecΓ_of_sections
    {X S : Scheme.{u}} (f : X ⟶ S) {G F : X.Modules} (α : G ⟶ F)
    {V : S.Opens} {U : X.Opens} (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V)
    (hα : letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
      letI : Module Γ(S, V) Γ(G, U) := Module.compHom _ (f.appLE V U hUV).hom
      letI : Module Γ(S, V) Γ(F, U) := Module.compHom _ (f.appLE V U hUV).hom
      haveI : IsScalarTower Γ(S, V) Γ(X, U) Γ(G, U) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      haveI : IsScalarTower Γ(S, V) Γ(X, U) Γ(F, U) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      _root_.UniversallyInjective ((schemeAppLinearMap α U).restrictScalars Γ(S, V))) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    _root_.UniversallyInjective
      ((ModuleCat.restrictScalars (algebraMap Γ(S, V) Γ(X, U))).map
        (moduleSpecΓFunctor.map ((Scheme.Modules.pullback hU.fromSpec).map α))).hom := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  exact universallyInjective_restrictScalars_of_iso (algebraMap Γ(S, V) Γ(X, U))
    (g := ModuleCat.ofHom (schemeAppLinearMap α U)) (pullbackFromSpecSectionsIso G U hU).symm
    (pullbackFromSpecSectionsIso F U hU).symm (by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
        pullbackFromSpecSectionsIso_naturality, Iso.inv_hom_id_assoc]) hα

/-- Let `X` and `S` be affine.  A homomorphism of quasi-coherent modules on `X` whose map of global
sections is universally injective over `Γ(S, ⊤)` is a monomorphism. -/
theorem mono_of_universallyInjective_sections_of_isAffine
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) {G F : X.Modules}
    [G.IsQuasicoherent] [F.IsQuasicoherent] (α : G ⟶ F)
    (hUV : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens))
    (hα : letI : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appLE ⊤ ⊤ hUV).hom.toAlgebra
      letI : Module Γ(S, ⊤) Γ(G, ⊤) := Module.compHom _ (f.appLE ⊤ ⊤ hUV).hom
      letI : Module Γ(S, ⊤) Γ(F, ⊤) := Module.compHom _ (f.appLE ⊤ ⊤ hUV).hom
      haveI : IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ(G, ⊤) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      haveI : IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ(F, ⊤) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      _root_.UniversallyInjective ((schemeAppLinearMap α ⊤).restrictScalars Γ(S, ⊤))) :
    Mono α := by
  let : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appLE ⊤ ⊤ hUV).hom.toAlgebra
  let : Module Γ(S, ⊤) Γ(G, ⊤) := Module.compHom _ (f.appLE ⊤ ⊤ hUV).hom
  let : Module Γ(S, ⊤) Γ(F, ⊤) := Module.compHom _ (f.appLE ⊤ ⊤ hUV).hom
  have : IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ(G, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ(F, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  apply Scheme.Modules.mono_of_presheafStalk_mono
  intro x
  have hx : x ∈ (⊤ : X.Opens) := trivial
  exact (AddCommGrpCat.mono_iff_injective _).mpr
    (injective_schemeStalkMap_of_sections α (isAffineOpen_top X) hx hα)

/-- Let `X` and `S` be affine and `α` a homomorphism of quasi-coherent modules on `X` whose map of
global sections is universally injective over `Γ(S, ⊤)`.  If the target of `α` is flat over an open
`U₀` of `S`, then so is the cokernel. -/
theorem isFlatOver_restrict_cokernel_of_universallyInjective_sections_of_isAffine
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) {G F : X.Modules}
    [G.IsQuasicoherent] [F.IsQuasicoherent] (α : G ⟶ F)
    [(cokernel α).IsQuasicoherent] (U₀ : S.Opens)
    (hUV : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens))
    (hα : letI : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appLE ⊤ ⊤ hUV).hom.toAlgebra
      letI : Module Γ(S, ⊤) Γ(G, ⊤) := Module.compHom _ (f.appLE ⊤ ⊤ hUV).hom
      letI : Module Γ(S, ⊤) Γ(F, ⊤) := Module.compHom _ (f.appLE ⊤ ⊤ hUV).hom
      haveI : IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ(G, ⊤) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      haveI : IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ(F, ⊤) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      _root_.UniversallyInjective ((schemeAppLinearMap α ⊤).restrictScalars Γ(S, ⊤)))
    (hF : AlgebraicGeometry.IsFlatOver (f ∣_ U₀).toLRSHom.toShHom
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U₀).ι).obj F)) :
    AlgebraicGeometry.IsFlatOver (f ∣_ U₀).toLRSHom.toShHom
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U₀).ι).obj (cokernel α)) := by
  apply isFlatOver_restrict_of_flatOnPreimage f (cokernel α) U₀
  intro x hx
  exact isFlatOverAt_cokernel_of_universallyInjective_sections f α (isAffineOpen_top S)
    (isAffineOpen_top X) hUV (show x ∈ (⊤ : X.Opens) from trivial) hα
    (isFlatOverAt_of_open_restriction f F U₀ x hx hF)

end AlgebraicGeometry

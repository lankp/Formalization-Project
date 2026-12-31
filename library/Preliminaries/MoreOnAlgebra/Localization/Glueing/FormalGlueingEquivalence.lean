/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/LeftQuasiInverse.lean
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/UnitIdeal.lean
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/BaseChange.lean
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/MainTheorem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingConstruction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.Tags.StacksAttribute

/-!
# Formal glueing of modules

Let `R → S` be a flat map of commutative rings and let `f = (f₁, …, fₜ)` be a finite family in `R`
such that `R / I ≅ S / IS` for `I = (f₁, …, fₜ)`.  Then an `R`-module is the same as an
`S`-module, a module over each `R[1 / fᵢ]`, and compatible isomorphisms on the overlaps: the
functor `Can` from `R`-modules to glueing data and the functor `H⁰` of compatible sections are
quasi-inverse equivalences.

The compatible sections of a glueing datum are the pullback of the `S`-module `M'` and the module
`Z` of compatible families in `∏ i, Mᵢ` over `S ⊗[R] Z`.  Both `Z` and this pullback localize to
`Mᵢ` at `fᵢ`, so the results on pullbacks of
`Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism` apply.

## Main results

* `FormalGlueing.canonicalSectionsUnit_isIso`: the unit `𝟙 ⟶ Can ⋙ H⁰` is an isomorphism.
* `FormalGlueing.canonicalFunctor_sections_areQuasiInverse`: `Can` and `H⁰` are quasi-inverse.

## References

* [Stacks Project, Tag 05EM](https://stacks.math.columbia.edu/tag/05EM)
* [Stacks Project, Tag 05ER](https://stacks.math.columbia.edu/tag/05ER)
-/

public section

namespace FormalGlueing

universe u v w

open CategoryTheory Cech TensorProduct Function

private theorem restrictScalars_isScalarTower {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (M : ModuleCat.{w} A) :
    IsScalarTower R A ((ModuleCat.restrictScalars (algebraMap R A)).obj M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

attribute [local instance] restrictScalars_isScalarTower

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable {r : ℕ} (f : Fin r → R)

/-! ### Compatible families of local sections -/

private theorem singletonLocalization_isLocalized (M : Type*) [AddCommGroup M] [Module R M]
    (i : Fin r) : IsLocalizedModule (Submonoid.powers (f i))
      (LocalizedModule.mkLinearMap (cechSub f {i}) M) := by
  simpa only [cechSub, Finset.prod_singleton] using
    (inferInstance : IsLocalizedModule (cechSub f {i})
      (LocalizedModule.mkLinearMap (cechSub f {i}) M))

private theorem iterated_localized_mk (M : Type*) [AddCommGroup M] [Module R M]
    (s t : Finset (Fin r)) (x : cechMod f M s) :
    (localizationComparisons f).iterated M t s
        (localizedMap f s (LocalizedModule.mkLinearMap (cechSub f t) M) x) =
      cechModCongr f (Finset.union_comm s t)
        ((localizationComparisons f).iterated M s t
          (LocalizedModule.mkLinearMap (cechSub f t) _ x)) := by
  have h : ((localizationComparisons f).iterated M t s).toLinearMap ∘ₗ
      localizedMap f s (LocalizedModule.mkLinearMap (cechSub f t) M) =
      (cechModCongr f (Finset.union_comm s t)).toLinearMap ∘ₗ
        ((localizationComparisons f).iterated M s t).toLinearMap ∘ₗ
          LocalizedModule.mkLinearMap (cechSub f t) _ := by
    refine IsLocalizedModule.ext (cechSub f s) (LocalizedModule.mkLinearMap (cechSub f s) M)
      (isUnit_algebraMap f M (t := t ∪ s) Finset.subset_union_right
        (LocalizedModule.mkLinearMap (cechSub f (t ∪ s)) M)) (LinearMap.ext fun m ↦ ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, localizedMap_mk, iterated_mk,
      cechModCongr_mk]
  exact LinearMap.congr_fun h x

/-- Each element of a glued module extends, after multiplication by a power of `aᵢ`, to a
compatible family. -/
private theorem exists_compatible_family {ι : Type*} [Finite ι] (a : ι → R)
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module (Localization.Away (a i)) (M i)]
    [∀ i, IsScalarTower R (Localization.Away (a i)) (M i)]
    (T : ι → Submonoid R) (hT : T = fun i ↦ Submonoid.powers (a i))
    (ψ : ∀ i j, LocalizedModule (T j) (M i) ≃ₗ[R] LocalizedModule (T i) (M j))
    (hc : ∀ i j k (m : M i),
      LocalizedModule.map (T i) (LocalizedModule.mkLinearMap (T j) (M k))
        (ψ i k (LocalizedModule.mkLinearMap (T k) (M i) m)) =
      LocalizedModule.map (T i) (ψ j k).toLinearMap
        (LocalizedModule.map (T i) (LocalizedModule.mkLinearMap (T k) (M j))
          (ψ i j (LocalizedModule.mkLinearMap (T j) (M i) m))))
    (i : ι) (y : M i) :
    ∃ (n : ℕ) (m : ∀ j, M j), a i ^ n • y = m i ∧
      ∀ j k, ψ j k (LocalizedModule.mkLinearMap (T k) (M j) (m j)) =
        LocalizedModule.mkLinearMap (T j) (M k) (m k) := by
  classical
  let := Fintype.ofFinite ι
  subst T
  let D : ModuleGluingData ι a :=
    { M := M
      ψ := ψ
      cocycle i j k := by ext m; exact hc i j k m }
  have := ModuleGluingData.proj_isLocalizedModule D i
  obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalizedModule.surj (Submonoid.powers (a i)) (D.proj i) y
  exact ⟨n, fun j ↦ D.proj j m, hb, fun j k ↦ D.psi_apply_of_mem_gluedModule m j k⟩

variable {S f}
variable (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f))

private theorem local_transition_cocycle (i j k : Fin r)
    (m : restrictFromAway f i (X.localPiece i)) :
    localizedMap f {i} (LocalizedModule.mkLinearMap (cechSub f {j}) _)
        (X.alphaIJ i k (LocalizedModule.mkLinearMap (cechSub f {k}) _ m)) =
      localizedMap f {i} (X.alphaIJ j k).toLinearMap
        (localizedMap f {i} (LocalizedModule.mkLinearMap (cechSub f {k}) _)
          (X.alphaIJ i j (LocalizedModule.mkLinearMap (cechSub f {j}) _ m))) := by
  have hc := LinearMap.congr_fun (X.cocycle i j k)
    (LocalizedModule.mkLinearMap (cechSub f ({j} ∪ {k})) _ m)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, iterated_symm_mk,
    localizedMap_mk, cechModCongr_mk] at hc
  apply ((localizationComparisons f).iterated
    (restrictFromAway f k (X.localPiece k)) {j} {i}).injective
  rw [iterated_localized_mk]
  rw [← iterated_localized_mk] at hc
  simpa only [LinearEquiv.symm_apply_apply] using hc.symm

/-- The difference of the two restrictions to the overlaps of a family in `∏ i, Mᵢ`. -/
private noncomputable def overlapDifference :
    (∀ i, restrictFromAway f i (X.localPiece i)) →ₗ[R]
      ∀ p : Fin r × Fin r, cechMod f (restrictFromAway f p.2 (X.localPiece p.2)) {p.1} :=
  LinearMap.pi fun p ↦
    (X.alphaIJ p.1 p.2).toLinearMap ∘ₗ LocalizedModule.mkLinearMap (cechSub f {p.2}) _ ∘ₗ
        (LinearMap.proj p.1 : (∀ i, restrictFromAway f i (X.localPiece i)) →ₗ[R] _) -
      LocalizedModule.mkLinearMap (cechSub f {p.1}) _ ∘ₗ LinearMap.proj p.2

/-- The compatible families in `∏ i, Mᵢ`. -/
private noncomputable abbrev localSections :
    Submodule R (∀ i, restrictFromAway f i (X.localPiece i)) :=
  LinearMap.ker (overlapDifference X)

private theorem mem_localSections {m : ∀ i, restrictFromAway f i (X.localPiece i)} :
    m ∈ localSections X ↔
      ∀ i j, X.alphaIJ i j (LocalizedModule.mkLinearMap (cechSub f {j}) _ (m i)) =
        LocalizedModule.mkLinearMap (cechSub f {i}) _ (m j) :=
  funext_iff.trans <| Prod.forall.trans <| forall₂_congr fun i j ↦
    sub_eq_zero (a := X.alphaIJ i j (LocalizedModule.mkLinearMap (cechSub f {j}) _ (m i)))
      (b := LocalizedModule.mkLinearMap (cechSub f {i}) _ (m j))

private noncomputable abbrev localSectionsProjection (i : Fin r) :
    localSections X →ₗ[R] restrictFromAway f i (X.localPiece i) :=
  LinearMap.proj i ∘ₗ (localSections X).subtype

private theorem localPiece_map_units (i : Fin r) (a : Submonoid.powers (f i)) :
    IsUnit (algebraMap R (Module.End R (restrictFromAway f i (X.localPiece i))) a) :=
  (IsLocalization.map_units (Localization.Away (f i)) a).map
    (Algebra.lsmul R R (restrictFromAway f i (X.localPiece i)))

/-- The module of compatible families localizes to `Mᵢ` at `fᵢ`. -/
private instance localSectionsProjection_isLocalized (i : Fin r) :
    IsLocalizedModule (Submonoid.powers (f i)) (localSectionsProjection X i) where
  map_units := localPiece_map_units X i
  surj y := by
    obtain ⟨n, m, hm, hc⟩ := exists_compatible_family f
      (fun i ↦ restrictFromAway f i (X.localPiece i)) (fun i ↦ cechSub f {i})
      (by ext i; simp only [cechSub, Finset.prod_singleton]) X.alphaIJ
      (local_transition_cocycle X) i y
    exact ⟨⟨⟨m, (mem_localSections X).2 hc⟩, ⟨_, n, rfl⟩⟩, hm⟩
  exists_of_eq {x y} h := by
    have hpow (j : Fin r) : ∃ n : ℕ, f i ^ n • (x - y).1 j = 0 := by
      have := singletonLocalization_isLocalized f (restrictFromAway f j (X.localPiece j)) i
      refine exists_pow_smul_eq_zero_of_isLocalizedModule
        (LocalizedModule.mkLinearMap (cechSub f {i}) _) ?_
      rw [← (mem_localSections X).1 (x - y).2 i j]
      have h0 : (x - y).1 i = 0 := sub_eq_zero.2 h
      rw [h0, map_zero, map_zero]
    obtain ⟨n, hn⟩ := ModuleGluingData.exists_uniform_pow_annihilator (f i) (x - y).1 hpow
    refine ⟨⟨_, n, rfl⟩, sub_eq_zero.1 ?_⟩
    exact (smul_sub (f i ^ n) x y).symm.trans (Subtype.ext (funext hn))

/-! ### The comparison with the generic module -/

private noncomputable abbrev sectionsGenericProjection :
    compatibleSections S f (localizationComparisons f) X →ₗ[R]
      restrictFromTarget (R := R) S X.generic :=
  LinearMap.fst R _ _ ∘ₗ Submodule.subtype _

private noncomputable abbrev sectionsLocalProjection (i : Fin r) :
    compatibleSections S f (localizationComparisons f) X →ₗ[R]
      restrictFromAway f i (X.localPiece i) :=
  LinearMap.proj i ∘ₗ LinearMap.snd R _ _ ∘ₗ Submodule.subtype _

private theorem isLocalizedModule_lTensor {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (i : Fin r) (l : M →ₗ[R] N)
    [IsLocalizedModule (Submonoid.powers (f i)) l] :
    IsLocalizedModule (Submonoid.powers (f i)) (l.lTensor S) :=
  isLocalized_lTensor S _ l

private theorem localSections_tensor_ext [Module.Flat R S] {x y : S ⊗[R] localSections X}
    (h : ∀ i, (localSectionsProjection X i).lTensor S x =
      (localSectionsProjection X i).lTensor S y) : x = y := by
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := S) (localSections X).subtype
    (localSections X).subtype_injective
  apply (TensorProduct.piRight R R S _).injective
  funext i
  have key (z) : TensorProduct.piRight R R S _ ((localSections X).subtype.lTensor S z) i =
      (localSectionsProjection X i).lTensor S z :=
    piRight_lTensor_pi S (localSectionsProjection X) z i
  exact (key x).trans ((h i).trans (key y).symm)

/-- The map `M' → S ⊗[R] Mᵢ` of a glueing datum. -/
private noncomputable def genericComparison (i : Fin r) :
    restrictFromTarget (R := R) S X.generic →ₗ[S] S ⊗[R] restrictFromAway f i (X.localPiece i) :=
  (X.alpha i).toLinearMap ∘ₗ
    LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R S (f i))) X.generic

private instance genericComparison_isLocalized (i : Fin r) :
    IsLocalizedModule (Submonoid.powers (f i)) ((genericComparison X i).restrictScalars R) := by
  have : IsLocalizedModule (Submonoid.powers (algebraMap R S (f i))) (genericComparison X i) :=
    IsLocalizedModule.of_linearEquiv _ (LocalizedModule.mkLinearMap _ X.generic) (X.alpha i)
  exact IsLocalizedModule.restrictScalars_powers (f i) (genericComparison X i)

/-- The `S`-linear map `M' → S ⊗[R] Z` whose components are the maps `M' → S ⊗[R] Mᵢ`. -/
private theorem exists_comparison [Module.Flat R S] :
    ∃ c : restrictFromTarget (R := R) S X.generic →ₗ[S] S ⊗[R] localSections X,
      ∀ g i, (localSectionsProjection X i).lTensor S (c g) = genericComparison X i g := by
  let γ : restrictFromTarget (R := R) S X.generic →ₗ[S]
      S ⊗[R] ∀ i, restrictFromAway f i (X.localPiece i) :=
    (TensorProduct.piRight R S S _).symm.toLinearMap ∘ₗ LinearMap.pi (genericComparison X)
  have hγ g i : (LinearMap.proj i).lTensor S (γ g) = genericComparison X i g :=
    (lTensor_proj_apply S i (γ g)).trans
      (congrFun ((TensorProduct.piRight R S S _).apply_symm_apply _) i)
  let ι := (localSections X).subtype.baseChange S
  have hι : Injective ι :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (localSections X).subtype_injective
  have h g : γ g ∈ LinearMap.range ι := by
    refine (Module.Flat.lTensor_exact S (overlapDifference X).exact_subtype_ker_map _).1 ?_
    apply (TensorProduct.piRight R R S _).injective
    funext ⟨i, j⟩
    refine (piRight_lTensor_pi S _ (γ g) (i, j)).trans ?_
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply, LinearMap.lTensor_comp_apply,
      LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply, hγ, hγ]
    exact sub_eq_zero.2 (X.alpha_compatibility i j g)
  let e := LinearEquiv.ofInjective ι hι
  refine ⟨e.symm.toLinearMap ∘ₗ γ.codRestrict _ h, fun g i ↦ ?_⟩
  refine (LinearMap.lTensor_comp_apply S (LinearMap.proj i) (localSections X).subtype _).trans ?_
  rw [← hγ]
  exact congrArg _ (congrArg Subtype.val (e.apply_symm_apply _))

/-- The projection from compatible sections to compatible local families. -/
private noncomputable def toLocalSections :
    compatibleSections S f (localizationComparisons f) X →ₗ[R] localSections X :=
  LinearMap.codRestrict _ (LinearMap.snd R _ _ ∘ₗ Submodule.subtype _) fun x ↦
    (mem_localSections X).2 x.2.2

private theorem comparison_eq_one_tmul_iff [Module.Flat R S]
    {c : restrictFromTarget (R := R) S X.generic →ₗ[S] S ⊗[R] localSections X}
    (hc : ∀ g i, (localSectionsProjection X i).lTensor S (c g) = genericComparison X i g)
    (g : restrictFromTarget (R := R) S X.generic) (z : localSections X) :
    c g = 1 ⊗ₜ z ↔ ∀ i, genericComparison X i g = 1 ⊗ₜ z.1 i :=
  ⟨fun h i ↦ by rw [← hc, h, LinearMap.lTensor_tmul]; rfl,
    fun h ↦ localSections_tensor_ext X fun i ↦ by rw [hc, h, LinearMap.lTensor_tmul]; rfl⟩

/-- Let `c : M' → S ⊗[R] Z` have the components `M' → S ⊗[R] Mᵢ`.  Then a multiple of `1 ⊗ z` by a
power of `fᵢ` lies in the image of `c`. -/
private theorem exists_comparison_eq_pow_smul
    {c : restrictFromTarget (R := R) S X.generic →ₗ[S] S ⊗[R] localSections X}
    (hc : ∀ g i, (localSectionsProjection X i).lTensor S (c g) = genericComparison X i g)
    (z : localSections X) (i : Fin r) : ∃ n : ℕ, ∃ g, c g = f i ^ n • 1 ⊗ₜ z := by
  have hci : (localSectionsProjection X i).lTensor S ∘ₗ c.restrictScalars R =
      (genericComparison X i).restrictScalars R := LinearMap.ext (hc · i)
  have := isLocalizedModule_lTensor (S := S) (f := f) i (localSectionsProjection X i)
  have : IsLocalizedModule (Submonoid.powers (f i))
      ((localSectionsProjection X i).lTensor S ∘ₗ c.restrictScalars R) := by
    rw [hci]
    infer_instance
  exact exists_pow_smul_mem_range_of_isLocalizedModule_comp (a := f i) (g := c.restrictScalars R)
    ((localSectionsProjection X i).lTensor S) _

/-- The generic component of the compatible sections becomes an isomorphism after base change to
`S`, and the local components are localizations. -/
private theorem compatibleSections_bijective_and_isLocalized [Module.Flat R S]
    (hq : Bijective (Ideal.quotientMap ((Ideal.span (Set.range f)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Bijective ((sectionsGenericProjection X).liftBaseChange S) ∧
      ∀ i, IsLocalizedModule (Submonoid.powers (f i)) (sectionsLocalProjection X i) := by
  obtain ⟨c, hc⟩ := exists_comparison X
  have hc' := comparison_eq_one_tmul_iff X hc
  have hker g (hg : c g = 0) i : ∃ n : ℕ, f i ^ n • g = 0 :=
    exists_pow_smul_eq_zero_of_isLocalizedModule ((genericComparison X i).restrictScalars R)
      ((hc g i).symm.trans (by rw [hg, map_zero]))
  have hcok := exists_comparison_eq_pow_smul X hc
  have hpb g z (h : c g = 1 ⊗ₜ z) :
      ∃ h, sectionsGenericProjection X h = g ∧ toLocalSections X h = z :=
    ⟨⟨(g, z.1), (hc' g z).1 h, (mem_localSections X).1 z.2⟩, rfl, rfl⟩
  have hab h : c (sectionsGenericProjection X h) = 1 ⊗ₜ toLocalSections X h :=
    (hc' _ _).2 h.2.1
  have hinj h (h₁ : sectionsGenericProjection X h = 0) (h₂ : toLocalSections X h = 0) : h = 0 :=
    Subtype.ext (Prod.ext h₁ (congrArg Subtype.val h₂))
  refine ⟨liftBaseChange_bijective_of_isPullback hq c _ (toLocalSections X) hab hinj hpb hker hcok,
    fun i ↦ ?_⟩
  refine isLocalizedModule_comp_of_torsion (g := toLocalSections X) (localSectionsProjection X i)
    (fun h hh ↦ ?_) fun z ↦ ?_
  · obtain ⟨n, hn⟩ := hker (sectionsGenericProjection X h) (by rw [hab, hh, tmul_zero]) i
    exact ⟨n, hinj _ ((map_smul _ _ _).trans hn) (by rw [map_smul, hh, smul_zero])⟩
  · obtain ⟨n, g, hg⟩ := hcok z i
    obtain ⟨h, -, hh⟩ := hpb g (f i ^ n • z) (by rw [hg, tmul_smul])
    exact ⟨n, h, hh⟩

/-! ### The counit -/

/-- The module of compatible sections, as an object of the category of modules.  It is an
abbreviation because its elements are used as pairs. -/
private noncomputable abbrev sectionsModule : ModuleCat.{max u v w} R :=
  ModuleCat.of R (compatibleSections S f (localizationComparisons f) X)

private noncomputable def sectionsGenericCounit :
    S ⊗[R] compatibleSections S f (localizationComparisons f) X →ₗ[S] X.generic :=
  (sectionsGenericProjection X).liftBaseChange S

private theorem sectionsGenericCounit_tmul (s : S) (x : sectionsModule X) :
    sectionsGenericCounit X (s ⊗ₜ[R] x) = s • (show X.generic from x.1.1) := rfl

private noncomputable def sectionsLocalCounit (i : Fin r) :
    canonicalLocalPiece f (sectionsModule X) i →ₗ[Localization.Away (f i)] X.localPiece i := by
  letI := canonicalLocalMk_isLocalized f (sectionsModule X) i
  exact LinearMap.extendScalarsOfIsLocalization (Submonoid.powers (f i))
    (Localization.Away (f i))
    (M := restrictFromAway f i (canonicalLocalPiece f (sectionsModule X) i))
    (N := restrictFromAway f i (X.localPiece i))
    (IsLocalizedModule.lift (Submonoid.powers (f i))
      (canonicalLocalMk f (sectionsModule X) i)
      (sectionsLocalProjection X i) (localPiece_map_units X i))

private theorem sectionsLocalCounit_mk (i : Fin r) (x : sectionsModule X) :
    sectionsLocalCounit X i (canonicalLocalMk f (sectionsModule X) i x) = x.1.2 i := by
  have := canonicalLocalMk_isLocalized f (sectionsModule X) i
  exact IsLocalizedModule.lift_apply (Submonoid.powers (f i))
    (canonicalLocalMk f (sectionsModule X) i)
    (sectionsLocalProjection X i) (localPiece_map_units X i) x

/-- The maps from the canonical glueing datum of the compatible sections are compatible with
`alpha i`. -/
private theorem sectionsGenericCounit_alpha (i : Fin r) (m : S ⊗[R] sectionsModule X) :
    X.alpha i (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R S (f i))) _
        (sectionsGenericCounit X m)) =
      TensorProduct.map LinearMap.id
        (((ModuleCat.restrictScalars (algebraMap R (Localization.Away (f i)))).map
          (ModuleCat.ofHom (sectionsLocalCounit X i))).hom)
        (canonicalAlpha S f (sectionsModule X) i (LocalizedModule.mkLinearMap _ _ m)) := by
  induction m using TensorProduct.inductionOn with
  | tmul s x =>
    rw [sectionsGenericCounit_tmul, map_smul, map_smul, x.2.1 i]
    change s • ((1 : S) ⊗ₜ[R] x.1.2 i) =
      TensorProduct.map _ _ (canonicalAlpha S f (sectionsModule X) i
        (LocalizedModule.mkLinearMap _ _ (s ⊗ₜ[R] x)))
    rw [canonicalAlpha_mk, TensorProduct.map_tmul]
    change s • ((1 : S) ⊗ₜ[R] x.1.2 i) =
      s ⊗ₜ[R] (show restrictFromAway f i (X.localPiece i) from
        sectionsLocalCounit X i (canonicalLocalMk f _ i x))
    rw [sectionsLocalCounit_mk, smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The maps from the canonical glueing datum of the compatible sections are compatible with
`alphaIJ i j`. -/
private theorem sectionsLocalCounit_alphaIJ (i j : Fin r)
    (m : restrictFromAway f i (canonicalLocalPiece f (sectionsModule X) i)) :
    X.alphaIJ i j (LocalizedModule.mkLinearMap (cechSub f {j}) _ (sectionsLocalCounit X i m)) =
      localizedMap f {i}
        (((ModuleCat.restrictScalars (algebraMap R (Localization.Away (f j)))).map
          (ModuleCat.ofHom (sectionsLocalCounit X j))).hom)
        (canonicalAlphaIJ f (sectionsModule X) i j
          (LocalizedModule.mkLinearMap (cechSub f {j}) _ m)) := by
  let M := sectionsModule X
  let li := ((ModuleCat.restrictScalars (algebraMap R (Localization.Away (f i)))).map
    (ModuleCat.ofHom (sectionsLocalCounit X i))).hom
  let lj := ((ModuleCat.restrictScalars (algebraMap R (Localization.Away (f j)))).map
    (ModuleCat.ofHom (sectionsLocalCounit X j))).hom
  have := canonicalLocalMk_isLocalized f M i
  have := singletonLocalization_isLocalized f (restrictFromAway f j (X.localPiece j)) i
  have h : (X.alphaIJ i j).toLinearMap.comp
        ((LocalizedModule.mkLinearMap (cechSub f {j}) _).comp li) =
      (localizedMap f {i} lj).comp ((canonicalAlphaIJ f M i j).toLinearMap.comp
        (LocalizedModule.mkLinearMap (cechSub f {j}) _)) := by
    apply IsLocalizedModule.ext (Submonoid.powers (f i)) (canonicalLocalMk f M i)
      (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (cechSub f {i})
        (restrictFromAway f j (X.localPiece j))))
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [canonicalAlphaIJ_mk, localizedMap_mk f {i} lj (canonicalLocalMk f M j x)]
    change X.alphaIJ i j (LocalizedModule.mkLinearMap _ _
      (sectionsLocalCounit X i (canonicalLocalMk f M i x))) =
      LocalizedModule.mkLinearMap (cechSub f {i}) (restrictFromAway f j (X.localPiece j))
        (sectionsLocalCounit X j (canonicalLocalMk f M j x))
    rw [sectionsLocalCounit_mk, sectionsLocalCounit_mk]
    exact x.2.2 i j
  exact LinearMap.congr_fun h m

private noncomputable def sectionsCounit :
    ModuleGlueingMap S f (localizationComparisons f)
      (canonicalDatum S f (sectionsModule X)) X where
  generic := ModuleCat.ofHom (sectionsGenericCounit X)
  localPiece i := ModuleCat.ofHom (sectionsLocalCounit X i)
  alpha_compatibility := sectionsGenericCounit_alpha X
  alphaIJ_compatibility := sectionsLocalCounit_alphaIJ X

/-- The map `S ⊗[R] H⁰(X) → M'` is natural in the glueing datum `X`. -/
private theorem sectionsGenericCounit_naturality
    {X Y : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)}
    (g : ModuleGlueingMap S f (localizationComparisons f) X Y) :
    (sectionsGenericCounit Y).comp
        (AlgebraTensorModule.lTensor S S (compatibleSectionsMap S f g)) =
      g.generic.hom.comp (sectionsGenericCounit X) := by
  let : Module R Y.generic := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Y.generic := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  apply AlgebraTensorModule.ext
  intro s x
  change sectionsGenericCounit Y (s ⊗ₜ[R] compatibleSectionsMap S f g x) =
    g.generic (sectionsGenericCounit X (s ⊗ₜ[R] x))
  rw [sectionsGenericCounit_tmul, sectionsGenericCounit_tmul]
  exact (g.generic.hom.map_smul s (show X.generic from x.1.1)).symm

private noncomputable def sectionsCanonicalCounit :
    letI := moduleGlueingCategory S f (localizationComparisons f)
    compatibleSectionsFunctor S f (localizationComparisons f) ⋙ canonicalFunctor S f ⟶
      𝟭 (ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) := by
  letI := moduleGlueingCategory S f (localizationComparisons f)
  exact
    { app X := sectionsCounit X
      naturality {X Y} g := by
        apply ModuleGlueingMap.ext
        · exact ModuleCat.hom_ext (sectionsGenericCounit_naturality g)
        · funext i
          apply (ModuleCat.restrictScalars (algebraMap R (Localization.Away (f i)))).map_injective
          apply ModuleCat.hom_ext
          have := canonicalLocalMk_isLocalized f (sectionsModule X) i
          apply IsLocalizedModule.ext (Submonoid.powers (f i))
            (canonicalLocalMk f (sectionsModule X) i)
            (localPiece_map_units Y i)
          ext x
          change sectionsLocalCounit Y i
            (canonicalLocalMap f (ModuleCat.ofHom (compatibleSectionsMap S f g)) i
              (canonicalLocalMk f (sectionsModule X) i x)) =
            g.localPiece i (sectionsLocalCounit X i
              (canonicalLocalMk f (sectionsModule X) i x))
          rw [canonicalLocalMap_mk, sectionsLocalCounit_mk, sectionsLocalCounit_mk]
          rfl }

section Inverse

variable {comparison : LocalizationComparisons.{u, max u v w} f}
  {X Y : ModuleGlueingDatum.{u, v, w} S f comparison} (g : ModuleGlueingMap S f comparison X Y)

/-- A bijective local component of a morphism of glueing data, as an `R`-linear equivalence. -/
private noncomputable def localPieceEquiv (i : Fin r) (hl : Bijective (g.localPiece i)) :
    restrictFromAway f i (X.localPiece i) ≃ₗ[R] restrictFromAway f i (Y.localPiece i) :=
  restrictAwayLinearEquiv f i (N := restrictFromAway f i (Y.localPiece i))
    (LinearEquiv.ofBijective (g.localPiece i).hom hl)

/-- The inverses of the components of a morphism of glueing data are compatible with `alpha i`. -/
private theorem alpha_symm (hg : Bijective g.generic) (i : Fin r)
    (hl : Bijective (g.localPiece i)) (m : Y.generic) :
    X.alpha i (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R S (f i))) _
        ((LinearEquiv.ofBijective g.generic.hom hg).symm m)) =
      TensorProduct.map LinearMap.id (localPieceEquiv g i hl).symm.toLinearMap
        (Y.alpha i (LocalizedModule.mkLinearMap _ _ m)) := by
  let eg := LinearEquiv.ofBijective g.generic.hom hg
  let er := localPieceEquiv g i hl
  apply (TensorProduct.congr (LinearEquiv.refl R S) er).injective
  have hc := g.alpha_compatibility i (eg.symm m)
  have hge : g.generic (eg.symm m) = m := eg.apply_symm_apply m
  rw [hge] at hc
  change TensorProduct.map LinearMap.id er.toLinearMap
      (X.alpha i (LocalizedModule.mkLinearMap _ _ (eg.symm m))) =
    TensorProduct.map LinearMap.id er.toLinearMap
      (TensorProduct.map LinearMap.id er.symm.toLinearMap
        (Y.alpha i (LocalizedModule.mkLinearMap _ _ m)))
  rw [TensorProduct.map_map]
  simp only [LinearMap.id_comp, LinearEquiv.comp_symm, TensorProduct.map_id, LinearMap.id_apply]
  exact hc.symm

/-- The inverses of the local components of a morphism of glueing data are compatible with
`alphaIJ i j`. -/
private theorem alphaIJ_symm (i j : Fin r) (hi : Bijective (g.localPiece i))
    (hj : Bijective (g.localPiece j)) (m : restrictFromAway f i (Y.localPiece i)) :
    X.alphaIJ i j
        (LocalizedModule.mkLinearMap (cechSub f {j}) _ ((localPieceEquiv g i hi).symm m)) =
      localizedMap f {i} (localPieceEquiv g j hj).symm.toLinearMap
        (Y.alphaIJ i j (LocalizedModule.mkLinearMap (cechSub f {j}) _ m)) := by
  let ei := localPieceEquiv g i hi
  let ej := localPieceEquiv g j hj
  apply LocalizedModule.map_injective (cechSub f {i}) ej.toLinearMap ej.injective
  have hc := g.alphaIJ_compatibility i j (ei.symm m)
  have hle : g.localPiece i (ei.symm m) = m := ei.apply_symm_apply m
  rw [hle] at hc
  change localizedMap f {i} ej.toLinearMap
      (X.alphaIJ i j (LocalizedModule.mkLinearMap _ _ (ei.symm m))) =
    localizedMap f {i} ej.toLinearMap (localizedMap f {i} ej.symm.toLinearMap
      (Y.alphaIJ i j (LocalizedModule.mkLinearMap _ _ m)))
  change _ = ((localizedMap f {i} ej.toLinearMap).comp
    (localizedMap f {i} ej.symm.toLinearMap)) _
  rw [← localizedMap_comp, LinearEquiv.comp_symm, localizedMap_id, LinearMap.id_apply]
  exact hc.symm

end Inverse

variable (S f) in
/-- A morphism of glueing data with bijective components is an isomorphism. -/
theorem glueingMap_isIso_of_bijective
    {comparison : LocalizationComparisons.{u, max u v w} f}
    {X Y : ModuleGlueingDatum.{u, v, w} S f comparison}
    (g : ModuleGlueingMap S f comparison X Y)
    (hg : Bijective g.generic) (hl : ∀ i, Bijective (g.localPiece i)) :
    letI := moduleGlueingCategory S f comparison
    IsIso (show X ⟶ Y from g) := by
  let := moduleGlueingCategory S f comparison
  let eg := LinearEquiv.ofBijective g.generic.hom hg
  let el i := LinearEquiv.ofBijective (g.localPiece i).hom (hl i)
  let h : ModuleGlueingMap S f comparison Y X :=
    { generic := ModuleCat.ofHom eg.symm.toLinearMap
      localPiece i := ModuleCat.ofHom (el i).symm.toLinearMap
      alpha_compatibility i := alpha_symm g hg i (hl i)
      alphaIJ_compatibility i j := alphaIJ_symm g i j (hl i) (hl j) }
  refine ⟨⟨h, ?_, ?_⟩⟩
  · apply ModuleGlueingMap.ext
    · apply ModuleCat.hom_ext
      ext x
      exact eg.symm_apply_apply x
    · funext i
      apply ModuleCat.hom_ext
      ext x
      exact (el i).symm_apply_apply x
  · apply ModuleGlueingMap.ext
    · apply ModuleCat.hom_ext
      ext x
      exact eg.apply_symm_apply x
    · funext i
      apply ModuleCat.hom_ext
      ext x
      exact (el i).apply_symm_apply x

private theorem sectionsLocalCounit_bijective (i : Fin r)
    [IsLocalizedModule (Submonoid.powers (f i)) (sectionsLocalProjection X i)] :
    Bijective (sectionsLocalCounit X i) :=
  have := canonicalLocalMk_isLocalized f
    (sectionsModule X) i
  (IsLocalizedModule.linearEquiv (Submonoid.powers (f i)) (canonicalLocalMk f
    (sectionsModule X) i)
      (sectionsLocalProjection X i)).bijective

/-! ### The equivalence -/

variable (f) in
private theorem canonicalAlpha_mk_eq_lTensor (M : ModuleCat.{w} R) (i : Fin r) (z : S ⊗[R] M) :
    canonicalAlpha S f M i
        (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R S (f i))) _ z) =
      (canonicalLocalMk f M i).lTensor S z :=
  IsLocalizedModule.iso_mk_one _ _ _

/-- Let `R → S` be flat and an isomorphism modulo the ideal generated by `f`.  Then every
`R`-module is the module of compatible sections of its canonical glueing datum: the unit
`𝟙 ⟶ Can ⋙ H⁰` is an isomorphism. -/
@[stacks 05EM]
theorem canonicalSectionsUnit_isIso
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    {r : ℕ} (f : Fin r → R) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap
        ((Ideal.span (Set.range f)).map (algebraMap R S))
        (algebraMap R S) Ideal.le_comap_map)) :
    let c := moduleGlueingConstruction.{u, v, w} S f
    letI := c.category
    IsIso c.canonicalSectionsUnit := by
  dsimp
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  rw [ConcreteCategory.isIso_iff_bijective]
  change Bijective (canonicalToCompatibleSections S f M)
  let X := canonicalDatum.{u, v, w} S f M
  let φ : M →ₗ[R] ∀ i, restrictFromAway f i (canonicalLocalPiece f M i) :=
    LinearMap.pi (canonicalLocalMk f M)
  have hφ m (hm : φ m = 0) i : ∃ n : ℕ, f i ^ n • m = 0 :=
    exists_pow_smul_eq_zero_of_isLocalizedModule (canonicalLocalMk f M i) (congrFun hm i)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun m hm ↦ ?_
    exact eq_zero_of_one_tmul_eq_zero (S := S) hq (hφ m (congrArg (·.1.2) hm))
      (congrArg (·.1.1) hm)
  · intro x
    let g : M →ₗ[R] localSections X := toLocalSections X ∘ₗ canonicalToCompatibleSections S f M
    have hx i : ∃ n : ℕ, f i ^ n • x.1.2 ∈ LinearMap.range φ := by
      have : IsLocalizedModule (Submonoid.powers (f i)) (localSectionsProjection X i ∘ₗ g) :=
        canonicalLocalMk_isLocalized f M i
      obtain ⟨n, m, hm⟩ := exists_pow_smul_mem_range_of_isLocalizedModule_comp (a := f i)
        (g := g) (localSectionsProjection X i) (toLocalSections X x)
      exact ⟨n, m, congrArg Subtype.val hm⟩
    have hy : φ.lTensor S x.1.1 = 1 ⊗ₜ x.1.2 := by
      apply (TensorProduct.piRight R R S _).injective
      funext i
      exact (piRight_lTensor_pi S (canonicalLocalMk f M) x.1.1 i).trans
        ((canonicalAlpha_mk_eq_lTensor f M i x.1.1).symm.trans (x.2.1 i))
    obtain ⟨m, hm, hm'⟩ := exists_of_lTensor_eq_one_tmul hq φ hφ hx hy
    exact ⟨m, Subtype.ext (Prod.ext hm' hm)⟩

/-- **Formal glueing**: if `R → S` is flat and an isomorphism modulo the ideal generated by `f`,
then the canonical functor from `R`-modules to glueing data and the functor of compatible sections
are quasi-inverse equivalences. -/
@[stacks 05ER]
theorem canonicalFunctor_sections_areQuasiInverse
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    {r : ℕ} (f : Fin r → R) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap
        ((Ideal.span (Set.range f)).map (algebraMap R S))
        (algebraMap R S) Ideal.le_comap_map)) :
    let c := moduleGlueingConstruction.{u, v, w} S f
    letI := c.category
    ∃ e : ModuleCat.{max u v w} R ≌ ModuleGlueingDatum.{u, v, w} S f c.comparison,
      e.functor = c.canonical ∧ e.inverse = c.sections := by
  dsimp only [moduleGlueingConstruction]
  let := moduleGlueingCategory S f (localizationComparisons f)
  have : IsIso (canonicalSectionsUnit.{u, v, w} S f) := canonicalSectionsUnit_isIso R S f hflat hq
  have : IsIso (sectionsCanonicalCounit.{u, v, w} (S := S) (f := f)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    obtain ⟨h, h'⟩ := compatibleSections_bijective_and_isLocalized X hq
    exact glueingMap_isIso_of_bijective S f (sectionsCounit X) h
      fun i ↦ sectionsLocalCounit_bijective X i
  exact ⟨CategoryTheory.Equivalence.mk (canonicalFunctor S f)
    (compatibleSectionsFunctor S f (localizationComparisons f))
    (asIso (canonicalSectionsUnit S f)) (asIso sectionsCanonicalCounit), rfl, rfl⟩

end FormalGlueing

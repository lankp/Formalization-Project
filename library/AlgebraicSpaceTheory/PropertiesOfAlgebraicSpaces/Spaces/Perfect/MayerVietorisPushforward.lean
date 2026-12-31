/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomMapLeftConjugate
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact

/-!
# Mayer–Vietoris for direct images

Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces and `P = U ×_X V`.
For every `𝒪_X`-module `F` the sequence `0 ⟶ F ⟶ j_{U,*}F|_U ⊕ j_{V,*}F|_V ⟶ j_{P,*}F|_P ⟶ 0` is
exact. It is the sequence of extensions by zero read through the adjunctions
`j_{Y!}(-|_Y) ⊣ j_{Y,*}(-|_Y)`.

## Main definitions

* `CategoryTheory.PushforwardMayerVietoris.conjugateUnit`: for `Ψ ⊣ Φ`, the transformation `𝟭 ⟶ Φ`
  that corresponds to a transformation `Ψ ⟶ 𝟭`.
* `AlgebraicGeometry.Space.edsRestrictPushOpen`, `AlgebraicGeometry.Space.edsRestrictPushEtale`,
  `AlgebraicGeometry.Space.edsRestrictPushInter`: the functors `F ↦ j_{Y,*}(F|_Y)` for `Y = U`, `V`
  and `U ×_X V`.
* `CategoryTheory.PushforwardMayerVietoris.rightDerivedObjIsoOfKInjective`: a right derived functor
  is computed on a K-injective complex by the functor.

## Main results

* `CategoryTheory.PushforwardMayerVietoris.shortExact_conjugate`,
  `CategoryTheory.PushforwardMayerVietoris.epi_conjugate`: the passage from the short exact sequence
  of left adjoints to that of right adjoints, in an abelian category with enough injectives.
* `CategoryTheory.PushforwardMayerVietoris.mem_distTriang_unitBiprod_of_natural_shortExact`: the
  distinguished triangle of a natural short exact sequence `0 ⟶ M ⟶ Φ_U M ⊕ Φ_V M ⟶ Φ_P M ⟶ 0` at a
  complex.
* `AlgebraicGeometry.Space.shortExact_edsRestrictPushMayerVietorisComparison`: the exact sequence of
  direct images for an elementary distinguished square.
* `AlgebraicGeometry.Space.hasRightDerivedFunctor_mapHomotopyCategory_modules`: additive
  endofunctors of the category of modules have right derived functors.

## Implementation notes

The extensions by zero are arbitrary left adjoints of the restrictions. The comparison maps between
the direct images are written out in the statements, since unification fails with abbreviations for
them.

## References

* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe w w' v v' u u'

namespace CategoryTheory.PushforwardMayerVietoris

section Conjugate

variable {A : Type*} [Category* A] {Ψ Φ : A ⥤ A}

/-- For an adjunction `Ψ ⊣ Φ`, the transformation `𝟭 ⟶ Φ` that corresponds to `c : Ψ ⟶ 𝟭`. -/
def conjugateUnit (adj : Ψ ⊣ Φ) (c : Ψ ⟶ 𝟭 A) : 𝟭 A ⟶ Φ :=
  conjugateEquiv Adjunction.id adj c

/-- The component of `conjugateUnit adj c` at `M` is the unit followed by `Φ (c_M)`. -/
lemma conjugateUnit_app (adj : Ψ ⊣ Φ) (c : Ψ ⟶ 𝟭 A) (M : A) :
    (conjugateUnit adj c).app M = adj.unit.app M ≫ Φ.map (c.app M) := by
  simp [conjugateUnit]

/-- The transpose of `c_G ≫ ψ` is `ψ` followed by the conjugate unit. -/
lemma homEquiv_comp_conjugateUnit (adj : Ψ ⊣ Φ) (c : Ψ ⟶ 𝟭 A) {G F : A} (ψ : G ⟶ F) :
    adj.homEquiv G F (c.app G ≫ ψ) = ψ ≫ (conjugateUnit adj c).app F := by
  rw [Adjunction.homEquiv_unit, Φ.map_comp, ← Category.assoc, ← conjugateUnit_app]
  exact ((conjugateUnit adj c).naturality ψ).symm

/-- The transpose of `c_F` is the conjugate unit at `F`. -/
lemma homEquiv_conjugateUnit_app (adj : Ψ ⊣ Φ) (c : Ψ ⟶ 𝟭 A) (F : A) :
    adj.homEquiv F F (c.app F) = (conjugateUnit adj c).app F := by
  simpa using homEquiv_comp_conjugateUnit adj c (𝟙 F)

/-- The transpose of zero is zero if the right adjoint preserves zero morphisms. -/
private lemma homEquiv_zero [HasZeroMorphisms A] (adj : Ψ ⊣ Φ) [Φ.PreservesZeroMorphisms]
    (G F : A) : adj.homEquiv G F 0 = 0 := by
  simp [Adjunction.homEquiv_unit]

/-- The transpose of a difference is the difference of the transposes if the right adjoint is
additive. -/
private lemma homEquiv_sub [Preadditive A] (adj : Ψ ⊣ Φ) [Φ.Additive] {G F : A}
    (f g : Ψ.obj G ⟶ F) :
    adj.homEquiv G F (f - g) = adj.homEquiv G F f - adj.homEquiv G F g := by
  simp [Adjunction.homEquiv_unit, Φ.map_sub, Preadditive.comp_sub]

/-- The conjugate unit followed by the conjugate of `α` is the transpose of `α_F ≫ c_F`. -/
private lemma conjugateUnit_app_comp_conjugateEquiv_app {Ψ' Φ' : A ⥤ A} (adj : Ψ ⊣ Φ)
    (adj' : Ψ' ⊣ Φ') (c : Ψ ⟶ 𝟭 A) (α : Ψ' ⟶ Ψ) (F : A) :
    (conjugateUnit adj c).app F ≫ (conjugateEquiv adj adj' α).app F =
      adj'.homEquiv F F (α.app F ≫ c.app F) := by
  rw [← homEquiv_conjugateUnit_app adj c F,
    homEquiv_comp_conjugateEquiv adj adj' α F F (c.app F)]

/-- If `ψ` followed by the conjugate unit is zero, then so is `c_G ≫ ψ`. -/
private lemma comp_eq_zero_of_comp_conjugateUnit_app_eq_zero [HasZeroMorphisms A]
    [Φ.PreservesZeroMorphisms] (adj : Ψ ⊣ Φ) (c : Ψ ⟶ 𝟭 A) {G F : A} (ψ : G ⟶ F)
    (h : ψ ≫ (conjugateUnit adj c).app F = 0) : c.app G ≫ ψ = 0 :=
  (adj.homEquiv G F).injective (by rw [homEquiv_comp_conjugateUnit, h, homEquiv_zero])

/-- If `c_G ≫ l` is the inverse transpose of `k`, then `l` followed by the conjugate unit is `k`. -/
private lemma comp_conjugateUnit_app_eq_of_comp_eq (adj : Ψ ⊣ Φ) (c : Ψ ⟶ 𝟭 A) {G F : A}
    (k : G ⟶ Φ.obj F) (l : G ⟶ F) (h : c.app G ≫ l = (adj.homEquiv G F).symm k) :
    l ≫ (conjugateUnit adj c).app F = k := by
  rw [← homEquiv_comp_conjugateUnit, h, Equiv.apply_symm_apply]

/-- For `r ⊣ p` and `s ⊣ r`, the conjugate of the counit of `s ⊣ r` for the composite adjunction
`r ⋙ s ⊣ r ⋙ p` is the unit of `r ⊣ p`. -/
lemma conjugateUnit_comp_counit {D : Type*} [Category* D]
    {r : A ⥤ D} {p : D ⥤ A} {s : D ⥤ A} (adjL : r ⊣ p) (adjS : s ⊣ r) :
    conjugateUnit (adjL.comp adjS) adjS.counit = adjL.unit := by
  ext M
  rw [conjugateUnit_app]
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.comp_obj, Category.assoc,
    ← p.map_comp, Adjunction.right_triangle_components, Functor.map_id, Category.comp_id]

end Conjugate

section Dualize

section Additive

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {ΨU ΨV ΨP ΦU ΦV ΦP : A ⥤ A}
  (adjU : ΨU ⊣ ΦU) (adjV : ΨV ⊣ ΦV) (adjP : ΨP ⊣ ΦP)
  (cU : ΨU ⟶ 𝟭 A) (cV : ΨV ⟶ 𝟭 A) (α : ΨP ⟶ ΨU) (β : ΨP ⟶ ΨV)
  (hz : ∀ M, biprod.lift (α.app M) (-(β.app M)) ≫
    biprod.desc (cU.app M) (cV.app M) = 0)

/-- The composite of `(a, -b)` and `(f, g)` is zero if and only if `a ≫ f = b ≫ g`. -/
private lemma lift_neg_comp_desc_eq_zero_iff {X Y Z W : A} (a : X ⟶ Y) (b : X ⟶ Z) (f : Y ⟶ W)
    (g : Z ⟶ W) : biprod.lift a (-b) ≫ biprod.desc f g = 0 ↔ a ≫ f = b ≫ g := by
  rw [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg, sub_eq_zero]

include hz in
/-- If the sequence `Ψ_P M ⟶ Ψ_U M ⊕ Ψ_V M ⟶ M` is a complex, then `α_M ≫ c_U = β_M ≫ c_V`. -/
private lemma comp_counit_eq (M : A) : α.app M ≫ cU.app M = β.app M ≫ cV.app M :=
  (lift_neg_comp_desc_eq_zero_iff _ _ _ _).mp (hz M)

include hz in
/-- The sequence `F ⟶ Φ_U F ⊕ Φ_V F ⟶ Φ_P F` of the conjugate maps is a complex. -/
lemma zero_conjugate (F : A) :
    biprod.lift ((conjugateUnit adjU cU).app F) ((conjugateUnit adjV cV).app F) ≫
        biprod.desc ((conjugateEquiv adjU adjP α).app F)
          (-((conjugateEquiv adjV adjP β).app F)) = 0 := by
  rw [biprod.lift_desc, Preadditive.comp_neg, conjugateUnit_app_comp_conjugateEquiv_app,
    conjugateUnit_app_comp_conjugateEquiv_app, comp_counit_eq cU cV α β hz F]
  simp

include hz in
/-- The statement of `zero_conjugate` for maps equal to the conjugate units. -/
private lemma zero_conjugate_of_eq (ηU : 𝟭 A ⟶ ΦU) (ηV : 𝟭 A ⟶ ΦV)
    (hηU : ηU = conjugateUnit adjU cU) (hηV : ηV = conjugateUnit adjV cV) (F : A) :
    biprod.lift (ηU.app F) (ηV.app F) ≫
      biprod.desc ((conjugateEquiv adjU adjP α).app F)
        (-((conjugateEquiv adjV adjP β).app F)) = 0 := by
  subst hηU hηV
  exact zero_conjugate adjU adjV adjP cU cV α β hz F

end Additive

variable {A : Type u} [Category.{v} A] [Abelian A]
  {ΨU ΨV ΨP ΦU ΦV ΦP : A ⥤ A} [ΦU.Additive] [ΦV.Additive] [ΦP.Additive]
  (adjU : ΨU ⊣ ΦU) (adjV : ΨV ⊣ ΦV) (adjP : ΨP ⊣ ΦP)
  (cU : ΨU ⟶ 𝟭 A) (cV : ΨV ⟶ 𝟭 A) (α : ΨP ⟶ ΨU) (β : ΨP ⟶ ΨV)
  (hz : ∀ M, biprod.lift (α.app M) (-(β.app M)) ≫
    biprod.desc (cU.app M) (cV.app M) = 0)
  (hGV : ∀ M, (ShortComplex.mk (biprod.lift (α.app M) (-(β.app M)))
  (biprod.desc (cU.app M) (cV.app M)) (hz M)).ShortExact)

include hz hGV in
/-- The map `F ⟶ Φ_U F ⊕ Φ_V F` is a monomorphism if the sequence of the left adjoints is short
exact at every object. -/
private lemma mono_conjugateUnit_lift (F : A) :
    Mono (biprod.lift ((conjugateUnit adjU cU).app F) ((conjugateUnit adjV cV).app F)) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro G ψ hψ
  have hU : ψ ≫ (conjugateUnit adjU cU).app F = 0 := by
    simpa using congrArg (fun t ↦ t ≫ biprod.fst) hψ
  have hV : ψ ≫ (conjugateUnit adjV cV).app F = 0 := by
    simpa using congrArg (fun t ↦ t ≫ biprod.snd) hψ
  have hd : biprod.desc (cU.app G) (cV.app G) ≫ ψ = 0 := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;>
      simp [comp_eq_zero_of_comp_conjugateUnit_app_eq_zero _ _ _ hU,
        comp_eq_zero_of_comp_conjugateUnit_app_eq_zero _ _ _ hV]
  have := (hGV G).epi_g
  exact zero_of_epi_comp (biprod.desc (cU.app G) (cV.app G)) hd

omit [ΦP.Additive] in
include hz hGV in
/-- If the sequence of the left adjoints is short exact at every object, then `F` is the kernel of
`Φ_U F ⊕ Φ_V F ⟶ Φ_P F`. -/
private lemma exact_and_mono_conjugate (F : A) :
    (ShortComplex.mk
        (biprod.lift ((conjugateUnit adjU cU).app F) ((conjugateUnit adjV cV).app F))
        (biprod.desc ((conjugateEquiv adjU adjP α).app F)
          (-((conjugateEquiv adjV adjP β).app F)))
        (zero_conjugate adjU adjV adjP cU cV α β hz F)).Exact ∧
      Mono (biprod.lift ((conjugateUnit adjU cU).app F)
        ((conjugateUnit adjV cV).app F)) := by
  have hmono := mono_conjugateUnit_lift adjU adjV cU cV α β hz hGV F
  refine (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr ⟨?_⟩
  refine KernelFork.IsLimit.ofι' _ _ (fun {G} k hk ↦ ?_)
  have hkey : (k ≫ biprod.fst) ≫ (conjugateEquiv adjU adjP α).app F =
      (k ≫ biprod.snd) ≫ (conjugateEquiv adjV adjP β).app F := by
    refine sub_eq_zero.mp ?_
    simpa [biprod.desc_eq, Preadditive.comp_add, Preadditive.comp_neg, sub_eq_add_neg]
      using hk
  set φU := (adjU.homEquiv G F).symm (k ≫ biprod.fst) with hφU
  set φV := (adjV.homEquiv G F).symm (k ≫ biprod.snd) with hφV
  have hφ : α.app G ≫ φU = β.app G ≫ φV := by
    refine (adjP.homEquiv G F).injective ?_
    rw [← homEquiv_comp_conjugateEquiv adjU adjP α G F φU,
      ← homEquiv_comp_conjugateEquiv adjV adjP β G F φV,
      hφU, hφV, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hkey
  have hz0 : biprod.lift (α.app G) (-(β.app G)) ≫ biprod.desc φU φV = 0 :=
    (lift_neg_comp_desc_eq_zero_iff _ _ _ _).mpr hφ
  have hepiG := (hGV G).epi_g
  have hl := (hGV G).exact.g_desc (biprod.desc φU φV) hz0
  refine ⟨(hGV G).exact.desc (biprod.desc φU φV) hz0, ?_⟩
  have hlU : cU.app G ≫ (hGV G).exact.desc (biprod.desc φU φV) hz0 = φU := by
    simpa using congrArg (fun t ↦ biprod.inl ≫ t) hl
  have hlV : cV.app G ≫ (hGV G).exact.desc (biprod.desc φU φV) hz0 = φV := by
    simpa using congrArg (fun t ↦ biprod.inr ≫ t) hl
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, biprod.lift_fst]
    exact comp_conjugateUnit_app_eq_of_comp_eq adjU cU _ _ hlU
  · rw [Category.assoc, biprod.lift_snd]
    exact comp_conjugateUnit_app_eq_of_comp_eq adjV cV _ _ hlV

omit [ΦP.Additive] in
include hz hGV in
/-- If the sequence of the left adjoints is short exact at every object and `Φ_U F ⊕ Φ_V F ⟶ Φ_P F`
is an epimorphism, then `0 ⟶ F ⟶ Φ_U F ⊕ Φ_V F ⟶ Φ_P F ⟶ 0` is short exact. -/
lemma shortExact_conjugate (F : A)
    (hepi : Epi (biprod.desc ((conjugateEquiv adjU adjP α).app F)
      (-((conjugateEquiv adjV adjP β).app F)))) :
    (ShortComplex.mk
      (biprod.lift ((conjugateUnit adjU cU).app F) ((conjugateUnit adjV cV).app F))
      (biprod.desc ((conjugateEquiv adjU adjP α).app F)
        (-((conjugateEquiv adjV adjP β).app F)))
      (zero_conjugate adjU adjV adjP cU cV α β hz F)).ShortExact :=
  have h := exact_and_mono_conjugate adjU adjV adjP cU cV α β hz hGV F
  ShortComplex.ShortExact.mk' h.1 h.2 hepi

omit [ΦP.Additive] in
include hz hGV in
/-- The statement of `shortExact_conjugate` for maps equal to the conjugate units. -/
lemma shortExact_conjugate_of_eq (ηU : 𝟭 A ⟶ ΦU) (ηV : 𝟭 A ⟶ ΦV)
    (hηU : ηU = conjugateUnit adjU cU) (hηV : ηV = conjugateUnit adjV cV) (F : A)
    (hz' : biprod.lift (ηU.app F) (ηV.app F) ≫
      biprod.desc ((conjugateEquiv adjU adjP α).app F)
        (-((conjugateEquiv adjV adjP β).app F)) = 0)
    (hepi : Epi (biprod.desc ((conjugateEquiv adjU adjP α).app F)
      (-((conjugateEquiv adjV adjP β).app F)))) :
    (ShortComplex.mk (biprod.lift (ηU.app F) (ηV.app F))
      (biprod.desc ((conjugateEquiv adjU adjP α).app F)
        (-((conjugateEquiv adjV adjP β).app F))) hz').ShortExact := by
  subst hηU hηV
  exact shortExact_conjugate adjU adjV adjP cU cV α β hz hGV F hepi

omit [ΦU.Additive] [ΦV.Additive] in
/-- A morphism `σ : G ⟶ Φ_P F` factors through `Φ_U F ⊕ Φ_V F ⟶ Φ_P F` if its transpose `Ψ_P G ⟶ F`
extends along `(α, -β) : Ψ_P G ⟶ Ψ_U G ⊕ Ψ_V G`. -/
private lemma exists_lift_of_extension {F G : A} (σ : G ⟶ ΦP.obj F)
    (ψ : ΨU.obj G ⊞ ΨV.obj G ⟶ F)
    (hψ : biprod.lift (α.app G) (-(β.app G)) ≫ ψ = (adjP.homEquiv G F).symm σ) :
    ∃ τ : G ⟶ ΦU.obj F ⊞ ΦV.obj F,
      τ ≫ biprod.desc ((conjugateEquiv adjU adjP α).app F)
        (-((conjugateEquiv adjV adjP β).app F)) = σ := by
  refine ⟨biprod.lift (adjU.homEquiv G F (biprod.inl ≫ ψ))
    (adjV.homEquiv G F (biprod.inr ≫ ψ)), ?_⟩
  have hsplit : α.app G ≫ biprod.inl ≫ ψ - β.app G ≫ biprod.inr ≫ ψ =
      biprod.lift (α.app G) (-(β.app G)) ≫ ψ := by
    rw [biprod.lift_eq, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
      Preadditive.neg_comp, Category.assoc, ← sub_eq_add_neg]
  rw [biprod.lift_desc, Preadditive.comp_neg,
    homEquiv_comp_conjugateEquiv adjU adjP α G F (biprod.inl ≫ ψ),
    homEquiv_comp_conjugateEquiv adjV adjP β G F (biprod.inr ≫ ψ),
    ← sub_eq_add_neg, ← homEquiv_sub adjP, hsplit, hψ, Equiv.apply_symm_apply]

include hz hGV in
/-- Let `s : Ψ_P G ⟶ F` and let `F ⟶ I` be a monomorphism to an injective object. Then `s ≫ (F ⟶ I)`
extends along `(α, -β)` to a morphism `t : Ψ_U G ⊕ Ψ_V G ⟶ I`, and the composite of `t` with
`I ⟶ I/F` factors through `Ψ_U G ⊕ Ψ_V G ⟶ G`. -/
private lemma exists_extension_to_injective [EnoughInjectives A] {F G : A} (s : ΨP.obj G ⟶ F) :
    ∃ (t : ΨU.obj G ⊞ ΨV.obj G ⟶ Injective.under F) (q : G ⟶ cokernel (Injective.ι F)),
      biprod.lift (α.app G) (-(β.app G)) ≫ t = s ≫ Injective.ι F ∧
        biprod.desc (cU.app G) (cV.app G) ≫ q = t ≫ cokernel.π (Injective.ι F) := by
  have : Mono (biprod.lift (α.app G) (-(β.app G))) := (hGV G).mono_f
  have : Epi (biprod.desc (cU.app G) (cV.app G)) := (hGV G).epi_g
  let t := Injective.factorThru (s ≫ Injective.ι F) (biprod.lift (α.app G) (-(β.app G)))
  have ht : biprod.lift (α.app G) (-(β.app G)) ≫ t = s ≫ Injective.ι F :=
    Injective.comp_factorThru _ _
  have hz' : biprod.lift (α.app G) (-(β.app G)) ≫ t ≫ cokernel.π (Injective.ι F) = 0 := by
    rw [← Category.assoc, ht, Category.assoc, cokernel.condition, comp_zero]
  exact ⟨t, (hGV G).exact.desc _ hz', ht, (hGV G).exact.g_desc _ hz'⟩

include hz hGV in
/-- For every `s : Ψ_P G ⟶ F` there is an epimorphism `v : G' ⟶ G` such that `Ψ_P v ≫ s` extends
along `(α, -β)`. -/
private lemma exists_epi_extension [EnoughInjectives A] {F G : A} (s : ΨP.obj G ⟶ F) :
    ∃ (G' : A) (v : G' ⟶ G) (ψ : ΨU.obj G' ⊞ ΨV.obj G' ⟶ F), Epi v ∧
      biprod.lift (α.app G') (-(β.app G')) ≫ ψ = ΨP.map v ≫ s := by
  obtain ⟨t, q, ht, hq⟩ := exists_extension_to_injective cU cV α β hz hGV s
  obtain ⟨G', v, r, hrv, hv⟩ : ∃ (G' : A) (v : G' ⟶ G) (r : G' ⟶ Injective.under F),
      r ≫ cokernel.π (Injective.ι F) = v ≫ q ∧ Epi v :=
    ⟨_, pullback.snd _ _, pullback.fst _ _, pullback.condition, inferInstance⟩
  let m := biprod.map (ΨU.map v) (ΨV.map v)
  have hi : biprod.lift (α.app G') (-(β.app G')) ≫ m =
      ΨP.map v ≫ biprod.lift (α.app G) (-(β.app G)) := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [m, α.naturality, β.naturality]
  have hc : m ≫ biprod.desc (cU.app G) (cV.app G) = biprod.desc (cU.app G') (cV.app G') ≫ v := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [m, cU.naturality, cV.naturality]
  have hw : (m ≫ t - biprod.desc (cU.app G') (cV.app G') ≫ r) ≫
      cokernel.π (Injective.ι F) = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, ← hq, ← Category.assoc, hc, Category.assoc,
      Category.assoc, hrv, sub_self]
  refine ⟨G', v, Abelian.monoLift (Injective.ι F) _ hw, hv, ?_⟩
  rw [← cancel_mono (Injective.ι F), Category.assoc, Abelian.monoLift_comp, Preadditive.comp_sub,
    ← Category.assoc _ _ r, hz G', zero_comp, sub_zero, ← Category.assoc, hi, Category.assoc, ht,
    Category.assoc]

include hz hGV in
omit [ΦU.Additive] [ΦV.Additive] in
/-- The map `Φ_U F ⊕ Φ_V F ⟶ Φ_P F` of the Mayer–Vietoris sequence of the right adjoints is an
epimorphism if that of the left adjoints is short exact at every object and the category has enough
injectives. -/
lemma epi_conjugate [EnoughInjectives A] (F : A) :
    Epi (biprod.desc ((conjugateEquiv adjU adjP α).app F)
      (-((conjugateEquiv adjV adjP β).app F))) := by
  obtain ⟨G, v, ψ, hv, hψ⟩ := exists_epi_extension cU cV α β hz hGV
    ((adjP.homEquiv (ΦP.obj F) F).symm (𝟙 _))
  rw [← Adjunction.homEquiv_naturality_left_symm, Category.comp_id] at hψ
  obtain ⟨τ, hτ⟩ := exists_lift_of_extension adjU adjV adjP α β v ψ hψ
  exact epi_of_epi_fac hτ

end Dualize

section DerivedTriangle

variable {A : Type u} [Category.{v} A] [Abelian A]
  {ΦU ΦV ΦP : A ⥤ A} [ΦU.Additive] [ΦV.Additive] [ΦP.Additive]

/-- The morphism of complexes `K ⟶ Φ K` that a transformation `𝟭 ⟶ Φ` gives in each degree. -/
def unitCochainMap {Φ : A ⥤ A} [Φ.PreservesZeroMorphisms] (η : 𝟭 A ⟶ Φ)
    (K : CochainComplex A ℤ) :
    K ⟶ (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K where
  f n := η.app (K.X n)
  comm' i j _ := (η.naturality (K.d i j)).symm

/-- The component of `unitCochainMap η K` in degree `n` is `η` at `K^n`. -/
@[simp]
lemma unitCochainMap_f {Φ : A ⥤ A} [Φ.PreservesZeroMorphisms] (η : 𝟭 A ⟶ Φ)
    (K : CochainComplex A ℤ) (n : ℤ) :
    (unitCochainMap η K).f n = η.app (K.X n) :=
  rfl

variable [HasDerivedCategory.{w} A]

/-- Let `Φ_U`, `Φ_V`, `Φ_P` be additive endofunctors of an abelian category, and `η_U : 𝟭 ⟶ Φ_U`,
`η_V : 𝟭 ⟶ Φ_V`, `a : Φ_U ⟶ Φ_P`, `b : Φ_V ⟶ Φ_P` transformations such that
`0 ⟶ M ⟶ Φ_U M ⊕ Φ_V M ⟶ Φ_P M ⟶ 0` with the maps `(η_U, η_V)` and `a - b` is short exact for every
`M`. Then every complex `K` has a distinguished triangle `K ⟶ Φ_U K ⊕ Φ_V K ⟶ Φ_P K ⟶ K[1]` in the
derived category. -/
theorem mem_distTriang_unitBiprod_of_natural_shortExact
    (ηU : 𝟭 A ⟶ ΦU) (ηV : 𝟭 A ⟶ ΦV) (a : ΦU ⟶ ΦP) (b : ΦV ⟶ ΦP)
    (hzero : ∀ M, biprod.lift (ηU.app M) (ηV.app M) ≫
      biprod.desc (a.app M) (-(b.app M)) = 0)
    (hex : ∀ M, (ShortComplex.mk (biprod.lift (ηU.app M) (ηV.app M))
      (biprod.desc (a.app M) (-(b.app M))) (hzero M)).ShortExact)
    (K : CochainComplex A ℤ) :
    ∃ δ, Triangle.mk
        (biprod.lift (DerivedCategory.Q.map (unitCochainMap ηU K))
          (DerivedCategory.Q.map (unitCochainMap ηV K)))
        (biprod.desc
          (DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app K))
          (-(DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex b (ComplexShape.up ℤ)).app K))))
        δ ∈ distTriang (DerivedCategory A) := by
  simp only [← Functor.map_neg]
  exact exists_mem_distTriang_biprod_of_shortExact (unitCochainMap ηU K) (unitCochainMap ηV K)
    ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app K)
    (-(NatTrans.mapHomologicalComplex b (ComplexShape.up ℤ)).app K)
    (fun n ↦ hzero (K.X n)) (fun n ↦ hex (K.X n))

end DerivedTriangle

section KInjective

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- If every complex has a quasi-isomorphism to a K-injective complex, then every object of the
derived category is represented by a K-injective complex. -/
lemma exists_isKInjective_representative_of_universe
    (hres : ∀ K : CochainComplex A ℤ,
      ∃ (J : CochainComplex A ℤ) (i : K ⟶ J), J.IsKInjective ∧ QuasiIso i)
    (E : DerivedCategory A) :
    ∃ I : CochainComplex A ℤ, I.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj I ≅ E) := by
  obtain ⟨I, i, hI, hi⟩ := hres (DerivedCategory.Q.objPreimage E)
  have := hi
  exact ⟨I, hI, ⟨(asIso (DerivedCategory.Q.map i)).symm ≪≫
    DerivedCategory.Q.objObjPreimageIso E⟩⟩

/-- The value of a right derived functor of `F` at a K-injective complex `I` is `F I`. -/
def rightDerivedObjIsoOfKInjective {C : Type u'} [Category.{v'} C] [Abelian C]
    [HasDerivedCategory.{w'} C]
    (hres : ∀ K : CochainComplex A ℤ,
      ∃ (J : CochainComplex A ℤ) (i : K ⟶ J), J.IsKInjective ∧ QuasiIso i)
    (F : A ⥤ C) (hF : F.Additive)
    (RF : DerivedCategory A ⥤ DerivedCategory C)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    (hRF : RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (I : CochainComplex A ℤ) (hI : I.IsKInjective) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      RF.obj (DerivedCategory.Q.obj I) := by
  have := hF
  have := hRF
  have := hI
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hres).2
    DerivedCategory.Qh RF α I inferInstance
  exact (DerivedCategory.quotientCompQhIso C).symm.app _ ≪≫
    DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm.app I) ≪≫
    asIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) ≪≫
    RF.mapIso ((DerivedCategory.quotientCompQhIso A).app I)

end KInjective

end CategoryTheory.PushforwardMayerVietoris

namespace AlgebraicGeometry.Space

open CategoryTheory.PushforwardMayerVietoris

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The functor `F ↦ j_{U,*}(F|_U)` of an elementary distinguished square. -/
abbrev edsRestrictPushOpen :
    Modules.{u, u} B S hS W.1 W.2 ⥤ Modules.{u, u} B S hS W.1 W.2 :=
  etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq) ⋙
    modulePushforward B S hS (edsOpenHom B S hS hsq)

/-- The functor `F ↦ j_{V,*}(F|_V)` of an elementary distinguished square. -/
abbrev edsRestrictPushEtale :
    Modules.{u, u} B S hS W.1 W.2 ⥤ Modules.{u, u} B S hS W.1 W.2 :=
  etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq) ⋙
    modulePushforward B S hS (edsEtaleHom B S hS hsq)

/-- The functor `F ↦ j_{P,*}(F|_P)` for `P = U ×_X V`. -/
abbrev edsRestrictPushInter :
    Modules.{u, u} B S hS W.1 W.2 ⥤ Modules.{u, u} B S hS W.1 W.2 :=
  etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq) ⋙
    modulePushforward B S hS (edsInterHom B S hS hsq)

/-- The restriction to `U` is left adjoint to `j_{U,*}`. -/
abbrev edsAdjOpen :
    etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq) ⊣
      modulePushforward B S hS (edsOpenHom B S hS hsq) :=
  etaleModulePullbackAdjunction B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)

/-- The restriction to `V` is left adjoint to `j_{V,*}`. -/
abbrev edsAdjEtale :
    etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq) ⊣
      modulePushforward B S hS (edsEtaleHom B S hS hsq) :=
  etaleModulePullbackAdjunction B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)

/-- The restriction to `P = U ×_X V` is left adjoint to `j_{P,*}`. -/
abbrev edsAdjInter :
    etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq) ⊣
      modulePushforward B S hS (edsInterHom B S hS hsq) :=
  etaleModulePullbackAdjunction B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq)

section Clause

variable
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjU : shriekU ⊣ etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq))
  (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))
  (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq))
  (a : etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq) ⋙ shriekP ⟶
      etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq) ⋙ shriekU)
  (b : etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq) ⋙ shriekP ⟶
      etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq) ⋙ shriekV)
  (hzero : ∀ F, biprod.lift (a.app F) (-(b.app F)) ≫
    biprod.desc (adjU.counit.app F) (adjV.counit.app F) = 0)

include hzero in
/-- The sequence `F ⟶ j_{U,*}F|_U ⊕ j_{V,*}F|_V ⟶ j_{P,*}F|_P` is a complex. -/
theorem zero_edsRestrictPushMayerVietoris (F : Modules.{u, u} B S hS W.1 W.2) :
    biprod.lift ((edsAdjOpen B S hS hsq).unit.app F)
        ((edsAdjEtale B S hS hsq).unit.app F) ≫
      biprod.desc ((conjugateEquiv ((edsAdjOpen B S hS hsq).comp adjU)
            ((edsAdjInter B S hS hsq).comp adjP) a).app F)
        (-((conjugateEquiv ((edsAdjEtale B S hS hsq).comp adjV)
            ((edsAdjInter B S hS hsq).comp adjP) b).app F)) = 0 :=
  zero_conjugate_of_eq ((edsAdjOpen B S hS hsq).comp adjU)
    ((edsAdjEtale B S hS hsq).comp adjV) ((edsAdjInter B S hS hsq).comp adjP)
    adjU.counit adjV.counit a b hzero _ _
    (conjugateUnit_comp_counit (edsAdjOpen B S hS hsq) adjU).symm
    (conjugateUnit_comp_counit (edsAdjEtale B S hS hsq) adjV).symm F

variable (hMV : ∀ F, (ShortComplex.mk (biprod.lift (a.app F) (-(b.app F)))
  (biprod.desc (adjU.counit.app F) (adjV.counit.app F)) (hzero F)).ShortExact)

include hzero hMV in
/-- The map `j_{U,*}F|_U ⊕ j_{V,*}F|_V ⟶ j_{P,*}F|_P` is an epimorphism if the sequences of
extensions by zero are short exact. -/
theorem epi_edsRestrictPushMayerVietoris (F : Modules.{u, u} B S hS W.1 W.2) :
    Epi (biprod.desc ((conjugateEquiv ((edsAdjOpen B S hS hsq).comp adjU)
          ((edsAdjInter B S hS hsq).comp adjP) a).app F)
        (-((conjugateEquiv ((edsAdjEtale B S hS hsq).comp adjV)
          ((edsAdjInter B S hS hsq).comp adjP) b).app F))) :=
  have := isGrothendieckAbelian_modules B S hS W.1 W.2
  epi_conjugate ((edsAdjOpen B S hS hsq).comp adjU) ((edsAdjEtale B S hS hsq).comp adjV)
    ((edsAdjInter B S hS hsq).comp adjP) adjU.counit adjV.counit a b hzero hMV F

include hzero hMV in
/-- The sequence `0 ⟶ F ⟶ j_{U,*}F|_U ⊕ j_{V,*}F|_V ⟶ j_{P,*}F|_P ⟶ 0` is short exact for every
`𝒪_X`-module `F` if the sequences of extensions by zero are short exact and its last map is an
epimorphism. -/
theorem shortExact_edsRestrictPushMayerVietoris
    (hepi : ∀ F, Epi (biprod.desc ((conjugateEquiv ((edsAdjOpen B S hS hsq).comp adjU)
          ((edsAdjInter B S hS hsq).comp adjP) a).app F)
        (-((conjugateEquiv ((edsAdjEtale B S hS hsq).comp adjV)
          ((edsAdjInter B S hS hsq).comp adjP) b).app F)))) :
    ∀ F : Modules.{u, u} B S hS W.1 W.2,
      (ShortComplex.mk
        (biprod.lift ((edsAdjOpen B S hS hsq).unit.app F)
          ((edsAdjEtale B S hS hsq).unit.app F))
        (biprod.desc ((conjugateEquiv ((edsAdjOpen B S hS hsq).comp adjU)
              ((edsAdjInter B S hS hsq).comp adjP) a).app F)
          (-((conjugateEquiv ((edsAdjEtale B S hS hsq).comp adjV)
              ((edsAdjInter B S hS hsq).comp adjP) b).app F)))
        (zero_edsRestrictPushMayerVietoris B S hS hsq adjU adjV adjP a b hzero F)).ShortExact :=
  fun F ↦
    shortExact_conjugate_of_eq ((edsAdjOpen B S hS hsq).comp adjU)
      ((edsAdjEtale B S hS hsq).comp adjV) ((edsAdjInter B S hS hsq).comp adjP)
      adjU.counit adjV.counit a b hzero hMV _ _
      (conjugateUnit_comp_counit (edsAdjOpen B S hS hsq) adjU).symm
      (conjugateUnit_comp_counit (edsAdjEtale B S hS hsq) adjV).symm F _ (hepi F)

/-- The map `j_{U,*}F|_U ⊕ j_{V,*}F|_V ⟶ j_{P,*}F|_P` for the comparison maps of the square is an
epimorphism. -/
theorem epi_edsRestrictPushMayerVietorisComparison (F : Modules.{u, u} B S hS W.1 W.2) :
    Epi (biprod.desc ((conjugateEquiv ((edsAdjOpen B S hS hsq).comp adjU)
          ((edsAdjInter B S hS hsq).comp adjP)
          (edsShriekOpenComparison B S hS hsq adjU adjP)).app F)
        (-((conjugateEquiv ((edsAdjEtale B S hS hsq).comp adjV)
          ((edsAdjInter B S hS hsq).comp adjP)
          (edsShriekEtaleComparison B S hS hsq adjV adjP)).app F))) :=
  epi_edsRestrictPushMayerVietoris B S hS hsq adjU adjV adjP
    (edsShriekOpenComparison B S hS hsq adjU adjP)
    (edsShriekEtaleComparison B S hS hsq adjV adjP)
    (zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP)
    (shortExact_edsShriekMayerVietoris B S hS hsq adjU adjV adjP) F

/-- For an elementary distinguished square `(U ⊆ X, V ⟶ X)`, `P = U ×_X V` and every `𝒪_X`-module
`F`, the sequence `0 ⟶ F ⟶ j_{U,*}F|_U ⊕ j_{V,*}F|_V ⟶ j_{P,*}F|_P ⟶ 0` is short exact. The first
map is given by the units, the second is the difference of the restrictions. -/
theorem shortExact_edsRestrictPushMayerVietorisComparison :
    ∀ F : Modules.{u, u} B S hS W.1 W.2,
      (ShortComplex.mk
        (biprod.lift ((edsAdjOpen B S hS hsq).unit.app F)
          ((edsAdjEtale B S hS hsq).unit.app F))
        (biprod.desc ((conjugateEquiv ((edsAdjOpen B S hS hsq).comp adjU)
              ((edsAdjInter B S hS hsq).comp adjP)
              (edsShriekOpenComparison B S hS hsq adjU adjP)).app F)
          (-((conjugateEquiv ((edsAdjEtale B S hS hsq).comp adjV)
              ((edsAdjInter B S hS hsq).comp adjP)
              (edsShriekEtaleComparison B S hS hsq adjV adjP)).app F)))
        (zero_edsRestrictPushMayerVietoris B S hS hsq adjU adjV adjP
          (edsShriekOpenComparison B S hS hsq adjU adjP)
          (edsShriekEtaleComparison B S hS hsq adjV adjP)
          (zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP) F)).ShortExact :=
  shortExact_edsRestrictPushMayerVietoris B S hS hsq adjU adjV adjP
    (edsShriekOpenComparison B S hS hsq adjU adjP)
    (edsShriekEtaleComparison B S hS hsq adjV adjP)
    (zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP)
    (shortExact_edsShriekMayerVietoris B S hS hsq adjU adjV adjP)
    (epi_edsRestrictPushMayerVietorisComparison B S hS hsq adjU adjV adjP)

end Clause

section Derived

variable [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS W.1 W.2)]

/-- An additive endofunctor of the category of `𝒪_X`-modules has a right derived functor. -/
theorem hasRightDerivedFunctor_mapHomotopyCategory_modules
    (Φ : Modules.{u, u} B S hS W.1 W.2 ⥤ Modules.{u, u} B S hS W.1 W.2) [Φ.Additive] :
    (Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) :=
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u + 1, u + 1, u + 1, u + 1, u + 1, u + 1}
    (Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (exists_quasiIso_isKInjective_modules B S hS W.1 W.2)).1
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

end Derived

end Square

end AlgebraicGeometry.Space

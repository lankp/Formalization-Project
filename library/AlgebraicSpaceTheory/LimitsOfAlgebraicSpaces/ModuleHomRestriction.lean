/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ModuleHomRestriction.lean and
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ModuleHomRestrictionTwoSided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined and revised.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomTransport
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberEffectivity
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberPerMemberIsoDirect
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.RepresentedZariskiModuleBase
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportFlatPullback
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackAlongIso
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportMonoEpi
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringAtlas
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FpqcCoverings
import Preliminaries.Categories.Functor.ConjugateHom
import SchemeTheory.PicardSchemesOfCurves.Group

/-!
# Restriction of morphisms between inverse images of modules

Let `M` be a module on an algebraic space `Z₁` and `N` a module on `Z₂`.  A morphism
`x : p^*M ⟶ p'^*N` on an algebraic space `P` restricts along `g : Q ⟶ P` to a morphism
`(g ≫ p)^*M ⟶ (g ≫ p')^*N`.  Restriction is functorial in `g`, and morphisms descend along an étale
covering if their restrictions to the test spaces of its fibre square agree.

## Main definitions

* `AlgebraicGeometry.Space.moduleHomRestrict`: the restriction of a morphism.
* `AlgebraicGeometry.Space.moduleHomFlatten`: a morphism `a^*(f₁^*M) ⟶ b^*(f₂^*N)` as a morphism
  `(a ≫ f₁)^*M ⟶ (b ≫ f₂)^*N`.

## Main results

* `AlgebraicGeometry.Space.moduleHomRestrict_moduleHomRestrict`: functoriality.
* `AlgebraicGeometry.Space.exists_moduleHomRestrict_eq`: descent along an étale covering.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open QuasiCoherentDescent

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Z₁ Z₂ Z₃ V P Q R : AlgebraicSpaces B S hS}
  {M : Modules.{u, u} B S hS Z₁.1 Z₁.2} {N : Modules.{u, u} B S hS Z₂.1 Z₂.2}
  {K : Modules.{u, u} B S hS Z₃.1 Z₃.2}

/-- The restriction of a morphism `p^*M ⟶ p'^*N` along `g : Q ⟶ P`, as a morphism `q^*M ⟶ q'^*N`
for `q = g ≫ p` and `q' = g ≫ p'`. -/
noncomputable def moduleHomRestrict (g : Q ⟶ P) {p : P ⟶ Z₁} {p' : P ⟶ Z₂} {q : Q ⟶ Z₁}
    {q' : Q ⟶ Z₂} (h : g ≫ p = q) (h' : g ≫ p' = q')
    (x : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p').obj N) :
    (modulePullback B S hS q).obj M ⟶ (modulePullback B S hS q').obj N :=
  (pullbackComparison B S hS g p q h M).hom ≫ (modulePullback B S hS g).map x ≫
    (pullbackComparison B S hS g p' q' h' N).inv

/-- The restriction of a morphism between inverse images along one morphism is `homTransport`. -/
theorem moduleHomRestrict_eq_homTransport {N : Modules.{u, u} B S hS Z₁.1 Z₁.2} (g : Q ⟶ P)
    {p : P ⟶ Z₁} {q : Q ⟶ Z₁} (h : g ≫ p = q)
    (x : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p).obj N) :
    moduleHomRestrict g h h x = homTransport M N g h x := rfl

/-- Two morphisms have equal inverse images along `f ≫ g` if and only if their iterated inverse
images are equal. -/
theorem modulePullback_map_map_eq_iff (f : Q ⟶ P) (g : P ⟶ Z₁) {k : Q ⟶ Z₁} (hk : f ≫ g = k)
    {N : Modules.{u, u} B S hS Z₁.1 Z₁.2} {x y : M ⟶ N} :
    (modulePullback B S hS f).map ((modulePullback B S hS g).map x) =
        (modulePullback B S hS f).map ((modulePullback B S hS g).map y) ↔
      (modulePullback B S hS k).map x = (modulePullback B S hS k).map y := by
  subst hk
  exact ⟨DCAG.AlgebraicGeometry.ModuleLimits.map_eq_of_natIso (modulePullbackCompIso B S hS f g),
    DCAG.AlgebraicGeometry.ModuleLimits.map_eq_of_natIso (modulePullbackCompIso B S hS f g).symm⟩

section Restrict

variable {p : P ⟶ Z₁} {p' : P ⟶ Z₂} {p'' : P ⟶ Z₃}

/-- Restriction is compatible with composition. -/
theorem moduleHomRestrict_comp (g : Q ⟶ P) {q : Q ⟶ Z₁} {q' : Q ⟶ Z₂} {q'' : Q ⟶ Z₃}
    (h : g ≫ p = q) (h' : g ≫ p' = q') (h'' : g ≫ p'' = q'')
    (x : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p').obj N)
    (y : (modulePullback B S hS p').obj N ⟶ (modulePullback B S hS p'').obj K) :
    moduleHomRestrict g h h'' (x ≫ y) =
      moduleHomRestrict g h h' x ≫ moduleHomRestrict g h' h'' y := by
  simp [moduleHomRestrict]

/-- The restriction of the identity is the identity. -/
@[simp]
theorem moduleHomRestrict_id (g : Q ⟶ P) {q : Q ⟶ Z₁} (h : g ≫ p = q) :
    moduleHomRestrict g h h (𝟙 ((modulePullback B S hS p).obj M)) = 𝟙 _ := by
  simp [moduleHomRestrict]

/-- The restriction of an isomorphism. -/
@[simps]
noncomputable def moduleIsoRestrict (g : Q ⟶ P) {q : Q ⟶ Z₁} {q' : Q ⟶ Z₂} (h : g ≫ p = q)
    (h' : g ≫ p' = q') (x : (modulePullback B S hS p).obj M ≅ (modulePullback B S hS p').obj N) :
    (modulePullback B S hS q).obj M ≅ (modulePullback B S hS q').obj N where
  hom := moduleHomRestrict g h h' x.hom
  inv := moduleHomRestrict g h' h x.inv
  hom_inv_id := by rw [← moduleHomRestrict_comp, x.hom_inv_id, moduleHomRestrict_id]
  inv_hom_id := by rw [← moduleHomRestrict_comp, x.inv_hom_id, moduleHomRestrict_id]

/-- The restriction of the inverse image of a morphism is its inverse image. -/
@[simp]
theorem moduleHomRestrict_map {N : Modules.{u, u} B S hS Z₁.1 Z₁.2} (g : Q ⟶ P) {q : Q ⟶ Z₁}
    (h : g ≫ p = q) (χ : M ⟶ N) :
    moduleHomRestrict g h h ((modulePullback B S hS p).map χ) = (modulePullback B S hS q).map χ :=
  homTransport_map g h χ

/-- Two morphisms have equal restrictions along `g` if and only if their inverse images along `g`
are equal. -/
theorem moduleHomRestrict_inj (g : Q ⟶ P) {q : Q ⟶ Z₁} {q' : Q ⟶ Z₂} (h : g ≫ p = q)
    (h' : g ≫ p' = q')
    {x y : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p').obj N} :
    moduleHomRestrict g h h' x = moduleHomRestrict g h h' y ↔
      (modulePullback B S hS g).map x = (modulePullback B S hS g).map y := by
  rw [moduleHomRestrict, moduleHomRestrict, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right]

/-- Restriction is functorial. -/
theorem moduleHomRestrict_moduleHomRestrict (g : Q ⟶ P) (g' : R ⟶ Q) {k : R ⟶ P} (hk : g' ≫ g = k)
    {q : Q ⟶ Z₁} {q' : Q ⟶ Z₂} {r : R ⟶ Z₁} {r' : R ⟶ Z₂} (h : g ≫ p = q) (h' : g ≫ p' = q')
    (hr : g' ≫ q = r) (hr' : g' ≫ q' = r')
    (x : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p').obj N) :
    moduleHomRestrict g' hr hr' (moduleHomRestrict g h h' x) =
      moduleHomRestrict k (by rw [← hk, Category.assoc, h, hr])
        (by rw [← hk, Category.assoc, h', hr']) x := by
  subst hk h h' hr hr'
  have hM := pullbackComparison_trans_hom B S hS g' g p _ rfl _ rfl _ rfl (Category.assoc _ _ _) M
  have hN := pullbackComparison_trans_inv B S hS g' g p' _ rfl _ rfl _ rfl (Category.assoc _ _ _) N
  have hx := pullbackComparison_inv_naturality B S hS g' g _ rfl x
  simp only [moduleHomRestrict, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hM, hN, reassoc_of% hx, Iso.hom_inv_id_assoc]

/-- Restriction along the identity is the identity. -/
@[simp]
theorem moduleHomRestrict_id_left (h : 𝟙 P ≫ p = p) (h' : 𝟙 P ≫ p' = p')
    (x : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p').obj N) :
    moduleHomRestrict (𝟙 P) h h' x = x := by
  have := faithful_modulePullback_of_isIso (𝟙 P)
  exact (modulePullback B S hS (𝟙 P)).map_injective <| (moduleHomRestrict_inj (𝟙 P) h h').1 <|
    moduleHomRestrict_moduleHomRestrict (𝟙 P) (𝟙 P) (Category.comp_id _) h h' h h' x

/-- The restriction along `s` of the comparison `(f ≫ v)^*M ⟶ f^*(v^*M)` is the comparison for
`s ≫ f`. -/
theorem moduleHomRestrict_pullbackComparison_hom (f : P ⟶ V) (v : V ⟶ Z₁) (hfp : f ≫ v = p)
    (s : Q ⟶ P) {t : Q ⟶ V} (ht : s ≫ f = t) {q : Q ⟶ Z₁} (hq : s ≫ p = q) (hq' : t ≫ v = q) :
    moduleHomRestrict s hq ht (pullbackComparison B S hS f v p hfp M).hom =
      (pullbackComparison B S hS t v q hq' M).hom := by
  subst hfp ht hq
  have h := pullbackComparison_trans_hom B S hS s f v _ rfl _ rfl _ rfl hq' M
  rw [moduleHomRestrict, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- The restriction along `s` of the comparison `f^*(v^*M) ⟶ (f ≫ v)^*M` is the comparison for
`s ≫ f`. -/
theorem moduleHomRestrict_pullbackComparison_inv (f : P ⟶ V) (v : V ⟶ Z₁) (hfp : f ≫ v = p)
    (s : Q ⟶ P) {t : Q ⟶ V} (ht : s ≫ f = t) {q : Q ⟶ Z₁} (hq : s ≫ p = q) (hq' : t ≫ v = q) :
    moduleHomRestrict s ht hq (pullbackComparison B S hS f v p hfp M).inv =
      (pullbackComparison B S hS t v q hq' M).inv :=
  congrArg Iso.inv (Iso.ext (moduleHomRestrict_pullbackComparison_hom f v hfp s ht hq hq') :
    moduleIsoRestrict s hq ht (pullbackComparison B S hS f v p hfp M) = _)

end Restrict

/-! ### Iterated inverse images -/

/-- The morphisms `a^*(f₁^*M) ⟶ b^*(f₂^*N)` correspond to the morphisms
`(a ≫ f₁)^*M ⟶ (b ≫ f₂)^*N`. -/
noncomputable def moduleHomFlatten {a b : P ⟶ V} {f₁ : V ⟶ Z₁} {f₂ : V ⟶ Z₂} {p : P ⟶ Z₁}
    {p' : P ⟶ Z₂} (h : a ≫ f₁ = p) (h' : b ≫ f₂ = p') :
    ((modulePullback B S hS a).obj ((modulePullback B S hS f₁).obj M) ⟶
      (modulePullback B S hS b).obj ((modulePullback B S hS f₂).obj N)) ≃
    ((modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p').obj N) :=
  (pullbackComparison B S hS a f₁ p h M).symm.homCongr (pullbackComparison B S hS b f₂ p' h' N).symm

section Flatten

variable {a b : P ⟶ V} {f₁ : V ⟶ Z₁} {f₂ : V ⟶ Z₂} {p : P ⟶ Z₁} {p' : P ⟶ Z₂} (h : a ≫ f₁ = p)
  (h' : b ≫ f₂ = p')

/-- `moduleHomFlatten` as a composition. -/
theorem moduleHomFlatten_apply
    (x : (modulePullback B S hS a).obj ((modulePullback B S hS f₁).obj M) ⟶
      (modulePullback B S hS b).obj ((modulePullback B S hS f₂).obj N)) :
    moduleHomFlatten h h' x = (pullbackComparison B S hS a f₁ p h M).hom ≫ x ≫
      (pullbackComparison B S hS b f₂ p' h' N).inv := rfl

/-- `moduleHomFlatten` of an inverse image is a restriction. -/
theorem moduleHomFlatten_map (h' : a ≫ f₂ = p')
    (x : (modulePullback B S hS f₁).obj M ⟶ (modulePullback B S hS f₂).obj N) :
    moduleHomFlatten h h' ((modulePullback B S hS a).map x) = moduleHomRestrict a h h' x := rfl

/-- `moduleHomFlatten` of the identity is the identity. -/
@[simp]
theorem moduleHomFlatten_id :
    moduleHomFlatten h h (𝟙 ((modulePullback B S hS a).obj ((modulePullback B S hS f₁).obj M))) =
      𝟙 _ := by
  simp [moduleHomFlatten_apply]

/-- `moduleHomFlatten` is compatible with composition. -/
theorem moduleHomFlatten_comp {c : P ⟶ V} {f₃ : V ⟶ Z₃} {p'' : P ⟶ Z₃} (h'' : c ≫ f₃ = p'')
    (x : (modulePullback B S hS a).obj ((modulePullback B S hS f₁).obj M) ⟶
      (modulePullback B S hS b).obj ((modulePullback B S hS f₂).obj N))
    (y : (modulePullback B S hS b).obj ((modulePullback B S hS f₂).obj N) ⟶
      (modulePullback B S hS c).obj ((modulePullback B S hS f₃).obj K)) :
    moduleHomFlatten h h'' (x ≫ y) = moduleHomFlatten h h' x ≫ moduleHomFlatten h' h'' y := by
  simp [moduleHomFlatten_apply]

/-- `moduleHomFlatten` commutes with restriction. -/
theorem moduleHomRestrict_moduleHomFlatten (s : Q ⟶ P) {qa qb : Q ⟶ V} (ha : s ≫ a = qa)
    (hb : s ≫ b = qb) {q : Q ⟶ Z₁} {q' : Q ⟶ Z₂} (hq : s ≫ p = q) (hq' : s ≫ p' = q')
    (hqa : qa ≫ f₁ = q) (hqb : qb ≫ f₂ = q')
    (x : (modulePullback B S hS a).obj ((modulePullback B S hS f₁).obj M) ⟶
      (modulePullback B S hS b).obj ((modulePullback B S hS f₂).obj N)) :
    moduleHomRestrict s hq hq' (moduleHomFlatten h h' x) =
      moduleHomFlatten hqa hqb (moduleHomRestrict s ha hb x) := by
  rw [moduleHomFlatten_apply, moduleHomFlatten_apply, moduleHomRestrict_comp s hq ha hq',
    moduleHomRestrict_comp s ha hb hq', moduleHomRestrict_pullbackComparison_hom a f₁ h s ha hq hqa,
    moduleHomRestrict_pullbackComparison_inv b f₂ h' s hb hq' hqb]

/-- `moduleHomFlatten` of the canonical comparison `a^*(f^*M) ≅ b^*(f^*M)` is the identity. -/
@[simp]
theorem moduleHomFlatten_canonicalComparison (a b : P ⟶ V) (f : V ⟶ Z₁) (h : a ≫ f = b ≫ f) :
    moduleHomFlatten rfl h.symm (canonicalComparison a b f f h M).hom = 𝟙 _ := by
  rw [moduleHomFlatten_apply, canonicalComparison_hom_eq_pullbackComparison]
  simp

end Flatten

/-! ### Descent along an étale covering -/

section Descent

variable {U X : AlgebraicSpaces B S hS} {g : U ⟶ X} {p : X ⟶ Z₁} {p' : X ⟶ Z₂}

/-- Restriction along an étale covering is injective. -/
theorem moduleHomRestrict_injective
    (hg : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ g.hom)) {q : U ⟶ Z₁} {q' : U ⟶ Z₂}
    (h : g ≫ p = q) (h' : g ≫ p' = q') :
    Function.Injective (moduleHomRestrict (M := M) (N := N) g h h') := fun x y hxy ↦
  modulePullback_map_injective_of_isEtaleCovering B S hS (fun _ : Unit ↦ U) (fun _ ↦ g) hg x y
    fun _ ↦ (moduleHomRestrict_inj g h h').1 hxy

/-- A morphism on an étale covering `U ⟶ X` whose restrictions along all `a`, `b : T ⟶ U` that are
equal over `X` agree is the restriction of a morphism on `X`. -/
theorem exists_moduleHomRestrict_eq
    (hg : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ g.hom)) {q : U ⟶ Z₁} {q' : U ⟶ Z₂}
    (h : g ≫ p = q) (h' : g ≫ p' = q')
    (y : (modulePullback B S hS q).obj M ⟶ (modulePullback B S hS q').obj N)
    (hy : ∀ (T : AlgebraicSpaces B S hS) (a b : T ⟶ U) (r : T ⟶ Z₁) (r' : T ⟶ Z₂)
      (ha : a ≫ q = r) (ha' : a ≫ q' = r') (hb : b ≫ q = r) (hb' : b ≫ q' = r'), a ≫ g = b ≫ g →
      moduleHomRestrict a ha ha' y = moduleHomRestrict b hb hb' y) :
    ∃ x : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p').obj N,
      moduleHomRestrict g h h' x = y := by
  obtain ⟨x, hx⟩ := exists_modulePullback_map_eq_of_dominated B S hS g (hg.etale ()) hg
    ((moduleHomFlatten h h').symm y) fun T a b hab ↦ by
      rw [map_comp_canonicalComparison_iff, ← moduleHomRestrict_eq_homTransport,
        ← moduleHomRestrict_eq_homTransport]
      have ha {Z : AlgebraicSpaces B S hS} {f : X ⟶ Z} {k : U ⟶ Z} (hk : g ≫ f = k) :
          (a ≫ g) ≫ f = a ≫ k := by rw [Category.assoc, hk]
      have hb {Z : AlgebraicSpaces B S hS} {f : X ⟶ Z} {k : U ⟶ Z} (hk : g ≫ f = k) :
          b ≫ k = a ≫ k := by rw [← hk, ← Category.assoc, ← hab, Category.assoc]
      apply (moduleHomFlatten (ha h) (ha h')).injective
      rw [← moduleHomRestrict_moduleHomFlatten h h' a rfl rfl rfl rfl,
        ← moduleHomRestrict_moduleHomFlatten h h' b hab.symm hab.symm (hb h) (hb h'),
        Equiv.apply_symm_apply]
      exact hy T a b _ _ rfl rfl (hb h) (hb h') hab
  exact ⟨x, by rw [← moduleHomFlatten_map h h', hx, Equiv.apply_symm_apply]⟩

/-- An isomorphism on an étale covering `U ⟶ X` whose restrictions along all `a`, `b : T ⟶ U` that
are equal over `X` agree comes from an isomorphism on `X`. -/
theorem nonempty_iso_of_moduleIsoRestrict_eq
    (hg : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ g.hom)) {q : U ⟶ Z₁} {q' : U ⟶ Z₂}
    (h : g ≫ p = q) (h' : g ≫ p' = q')
    (y : (modulePullback B S hS q).obj M ≅ (modulePullback B S hS q').obj N)
    (hy : ∀ (T : AlgebraicSpaces B S hS) (a b : T ⟶ U) (r : T ⟶ Z₁) (r' : T ⟶ Z₂)
      (ha : a ≫ q = r) (ha' : a ≫ q' = r') (hb : b ≫ q = r) (hb' : b ≫ q' = r'), a ≫ g = b ≫ g →
      moduleHomRestrict a ha ha' y.hom = moduleHomRestrict b hb hb' y.hom) :
    Nonempty ((modulePullback B S hS p).obj M ≅ (modulePullback B S hS p').obj N) := by
  obtain ⟨x, hx⟩ := exists_moduleHomRestrict_eq hg h h' y.hom hy
  obtain ⟨x', hx'⟩ := exists_moduleHomRestrict_eq hg h' h y.inv
    fun T a b r' r ha' ha hb' hb hab ↦ congrArg Iso.inv
      (Iso.ext (hy T a b r r' ha ha' hb hb' hab) :
        moduleIsoRestrict a ha ha' y = moduleIsoRestrict b hb hb' y)
  refine ⟨⟨x, x', moduleHomRestrict_injective hg h h ?_, moduleHomRestrict_injective hg h' h' ?_⟩⟩
  · rw [moduleHomRestrict_comp g h h' h, hx, hx', y.hom_inv_id, moduleHomRestrict_id]
  · rw [moduleHomRestrict_comp g h' h h', hx, hx', y.inv_hom_id, moduleHomRestrict_id]

end Descent

end AlgebraicGeometry.Space

end

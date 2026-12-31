/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.Construction
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction

/-!
# The sheaf associated to a graded module on Proj

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring and let `M = ⨁_{i ∈ ℤ} 𝒨 i` be a graded `A`-module. The
sections of the sheaf `M̃` over an open `U` of `Proj 𝒜` are the functions into the localizations
`M_p` that are locally a fraction `m / s` with `m ∈ 𝒨 n` and `s ∈ 𝒜 n`. For `f` homogeneous of
positive degree, the canonical map `M₍f₎ → Γ(D₊(f), M̃)` is an isomorphism, compatible with
restriction.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf`: The sheaf associated to a
  graded module. Its sections are the families that are locally homogeneous fractions of degree
  zero.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeZeroToSection`: The canonical map `M_(f) →
  Γ(D₊(f), M̃)`, which sends a homogeneous fraction to this fraction in every fiber.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheafStandardOpenEquiv`: The canonical
  linear isomorphism of the sections over `D₊(f)` with `M_(f)`.

## Main results

* `degreeZeroToSection_injective` and `degreeZeroToSection_surjective`: the standard-open comparison
  is bijective for `f` homogeneous of positive degree.
* `degreeZeroToSection_fraction`: The standard-open comparison has the expected formula on
  homogeneous fractions.
* `degreeZeroToSection_restriction`: The standard-open comparison intertwines sheaf restriction with
  the canonical degree-zero restriction map of 01M4.

## References

* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
-/

@[expose] public section

add_to_stacks 01M6 "part (1), the structure sheaf"
  AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf

add_to_stacks 01M6 "part (2), the homogeneous spectrum as a locally ringed space"
  AlgebraicGeometry.Proj.toLocallyRingedSpace

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum
open AlgebraicGeometry

universe u v w t

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The action of `ℕ` on `ℤ` by addition: `n +ᵥ z = n + z`. -/
local instance : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒜 𝒨]

/-- The homogeneous ideal of a point of `Proj` is prime. -/
local instance (x : ProjectiveSpectrum.top 𝒜) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

/-- The localization of the module at a homogeneous prime, in all degrees. -/
abbrev ModuleFiber (x : ProjectiveSpectrum.top 𝒜) :=
  LocalizedModule x.asHomogeneousIdeal.toIdeal.primeCompl M

/-- A homogeneous fraction with numerator and denominator of the same degree. -/
def IsModuleFraction {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (a : ∀ x : U, ModuleFiber (M := M) 𝒜 x.1) : Prop :=
  ∃ (n : ℕ) (m : M) (s : S), m ∈ 𝒨 (n : ℤ) ∧ s ∈ 𝒜 n ∧
    ∃ hs : ∀ x : U, s ∉ x.1.asHomogeneousIdeal,
      ∀ x : U, a x = LocalizedModule.mk m ⟨s, hs x⟩

/-- Homogeneous fraction representatives restrict to smaller opens. -/
def moduleFractionPrelocal : PrelocalPredicate (ModuleFiber (M := M) 𝒜) where
  pred := IsModuleFraction 𝒜 𝒨
  res := by
    rintro V U i a ⟨n, m, s, hm, hs, hn, ha⟩
    exact ⟨n, m, s, hm, hs, fun x ↦ hn (i x), fun x ↦ ha (i x)⟩

/-- The local degree-zero fraction condition defining the associated sheaf. -/
def locallyModuleFraction : LocalPredicate (ModuleFiber (M := M) 𝒜) :=
  (moduleFractionPrelocal 𝒜 𝒨).sheafify

/-- Pointwise action of the structure sheaf on the ambient module fibers. -/
noncomputable def moduleScalarMap (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj (op U) →+*
      ∀ x : U, Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl where
  toFun r x := HomogeneousLocalization.val (r.1 x)
  map_zero' := funext fun _ ↦ HomogeneousLocalization.val_zero
  map_one' := funext fun _ ↦ HomogeneousLocalization.val_one
  map_add' _ _ := funext fun _ ↦ HomogeneousLocalization.val_add _ _
  map_mul' _ _ := funext fun _ ↦ HomogeneousLocalization.val_mul _ _

/-- The structure sheaf acts on the dependent functions into the module fibers. -/
noncomputable instance moduleFunctionModule (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    Module ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj (op U))
      (∀ x : U, ModuleFiber (M := M) 𝒜 x.1) :=
  Module.compHom _ (moduleScalarMap 𝒜 U)

omit [AddSubgroupClass σ S] [GradedRing 𝒜] [AddSubgroupClass τ M] [Decomposition 𝒨] in
/-- The product of `s` of degree `i` and `m` of degree `j` has degree `i + j`. -/
private lemma smul_mem_natCast_add {s : S} {m : M} {i j : ℕ} (hs : s ∈ 𝒜 i) (hm : m ∈ 𝒨 (j : ℤ)) :
    s • m ∈ 𝒨 ((i + j : ℕ) : ℤ) := by
  simpa only [Nat.cast_add] using
    (show s • m ∈ 𝒨 ((i : ℤ) + j) from SetLike.GradedSMul.smul_mem hs hm)

/-- Sections of the associated module sheaf, with their pointwise module structure. -/
noncomputable def moduleSections (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    Submodule ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj (op U))
      (∀ x : U, ModuleFiber (M := M) 𝒜 x.1) where
  carrier := {a | (locallyModuleFraction 𝒜 𝒨).pred a}
  zero_mem' x := ⟨U, x.2, 𝟙 _, 0, 0, 1, zero_mem _,
    SetLike.one_mem_graded 𝒜, fun y ↦ y.1.isPrime.one_notMem, fun y ↦ by simp⟩
  add_mem' {a b} ha hb x := by
    obtain ⟨V, hxV, iV, n, m, s, hm, hs, hn, ha⟩ := ha x
    obtain ⟨W, hxW, iW, k, l, r, hl, hr, hp, hb⟩ := hb x
    refine ⟨V ⊓ W, ⟨hxV, hxW⟩, Opens.infLELeft _ _ ≫ iV,
      n + k, r • m + s • l, s * r,
      add_mem (add_comm k n ▸ smul_mem_natCast_add 𝒜 𝒨 hr hm) (smul_mem_natCast_add 𝒜 𝒨 hs hl),
      SetLike.mul_mem_graded hs hr,
      fun y ↦ y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
        (hn ⟨y.1, y.2.1⟩) (hp ⟨y.1, y.2.2⟩), fun y ↦ ?_⟩
    exact congrArg₂ (· + ·) (ha ⟨y.1, y.2.1⟩) (hb ⟨y.1, y.2.2⟩) |>.trans
      (LocalizedModule.mk_add_mk ..)
  smul_mem' r {a} ha x := by
    obtain ⟨V, hxV, iV, n, ⟨b, hr⟩, ⟨s, hs⟩, hn, h⟩ := r.2 x
    obtain ⟨W, hxW, iW, k, m, t, hm, ht, hp, ha⟩ := ha x
    refine ⟨V ⊓ W, ⟨hxV, hxW⟩, Opens.infLELeft _ _ ≫ iV,
      n + k, b • m, t * s, smul_mem_natCast_add 𝒜 𝒨 hr hm, ?_,
      fun y ↦ y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
        (hp ⟨y.1, y.2.2⟩) (hn ⟨y.1, y.2.1⟩), ?_⟩
    · simpa [add_comm] using SetLike.mul_mem_graded ht hs
    · rintro ⟨y, hyV, hyW⟩
      change HomogeneousLocalization.val (r.1 (iV ⟨y, hyV⟩)) •
        a (iW ⟨y, hyW⟩) = _
      exact congrArg₂ (· • ·) (congrArg HomogeneousLocalization.val (h ⟨y, hyV⟩))
        (ha ⟨y, hyW⟩)

/-- The underlying presheaf of abelian groups of the associated sheaf. -/
noncomputable def modulePresheaf : Presheaf AddCommGrpCat.{max u v}
    (ProjectiveSpectrum.top 𝒜) where
  obj U := AddCommGrpCat.of (moduleSections 𝒜 𝒨 U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun a := ⟨fun x ↦ a.1 (i.unop x),
        (locallyModuleFraction 𝒜 𝒨).res i.unop a.1 a.2⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The sections of `modulePresheaf` are a module over the sections of the structure sheaf. -/
noncomputable instance modulePresheafModule
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    Module ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj U)
      ((modulePresheaf 𝒜 𝒨).obj U) :=
  inferInstanceAs (Module _ (moduleSections 𝒜 𝒨 U.unop))

omit [Decomposition 𝒨] in
/-- Restriction in `modulePresheaf` is semilinear over restriction in the structure sheaf. -/
lemma modulePresheaf_map_smul {U V : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ}
    (i : U ⟶ V) (r : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj U)
    (a : (modulePresheaf 𝒜 𝒨).obj U) :
    (modulePresheaf 𝒜 𝒨).map i (r • a) =
      (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.map i r •
        (modulePresheaf 𝒜 𝒨).map i a := rfl

/-- The sheaf associated to a graded module. Its sections are the families that are locally
homogeneous fractions of degree zero. -/
@[stacks 01M6 "part (3), the sheaf associated to a graded module", sga "6 VI 2.3.2" "affine base"]
noncomputable def associatedModuleSheaf :
    SheafOfModules.{max u v}
      ((sheafCompose (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒜))
        (forget₂ CommRingCat.{u} RingCat.{u})).obj
        (ProjectiveSpectrum.Proj.structureSheaf 𝒜)) := by
  letI : ∀ U, Module
      (((ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj U) ((modulePresheaf 𝒜 𝒨).obj U) :=
    fun U ↦ modulePresheafModule 𝒜 𝒨 U
  exact SheafOfModules.mk
    (PresheafOfModules.ofPresheaf
      (R := (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat)
      (modulePresheaf 𝒜 𝒨) (fun {_ _} i r a ↦ modulePresheaf_map_smul 𝒜 𝒨 i r a)) (by
      rw [PresheafOfModules.ofPresheaf_presheaf]
      exact CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp _ (modulePresheaf 𝒜 𝒨)
        (forget AddCommGrpCat.{max u v})
        (subsheafToTypes (locallyModuleFraction 𝒜 𝒨)).property)

/-- The canonical map from the ordinary localization to the fiber at a point of `D₊(f)`. -/
noncomputable def moduleToFiber (f : S) (x : ProjectiveSpectrum.basicOpen 𝒜 f) :
    LocalizedModule.Away (R := S) f M →ₗ[S] ModuleFiber (M := M) 𝒜 x.1 :=
  LocalizedModule.liftOfLE _ _ (Submonoid.powers_le.mpr x.2)

/-- `moduleToFiber` sends the fraction `m / s` to the same fraction `m / s` in the fiber. -/
@[simp]
lemma moduleToFiber_mk (f : S) (x : ProjectiveSpectrum.basicOpen 𝒜 f)
    (m : M) (s : Submonoid.powers f) :
    moduleToFiber (M := M) 𝒜 f x (LocalizedModule.mk m s) =
      LocalizedModule.mk m ⟨s.1, (Submonoid.powers_le.mpr x.2) s.2⟩ := by
  simpa only [moduleToFiber, IsLocalizedModule.mk_eq_mk'] using
    IsLocalizedModule.liftOfLE_mk' (Submonoid.powers f)
      x.1.asHomogeneousIdeal.toIdeal.primeCompl (Submonoid.powers_le.mpr x.2)
      (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ M) m s

/-- Passing to a fiber is semilinear over the embedding of the degree-zero localization. -/
lemma moduleToFiber_smul (f : S) (x : ProjectiveSpectrum.basicOpen 𝒜 f)
    (r : HomogeneousLocalization.Away 𝒜 f) (a : LocalizedModule.Away (R := S) f M) :
    moduleToFiber (M := M) 𝒜 f x (HomogeneousLocalization.val r • a) =
      HomogeneousLocalization.val
        (HomogeneousLocalization.mapId 𝒜
          (Q := x.1.asHomogeneousIdeal.toIdeal.primeCompl)
          (Submonoid.powers_le.mpr x.2) r) •
          moduleToFiber (M := M) 𝒜 f x a := by
  obtain ⟨r, rfl⟩ := HomogeneousLocalization.mk_surjective r
  induction a using LocalizedModule.induction_on with
  | h m s =>
    change moduleToFiber 𝒜 f x (Localization.mk _ _ • LocalizedModule.mk m s) =
      Localization.mk _ _ • moduleToFiber 𝒜 f x (LocalizedModule.mk m s)
    simp only [LocalizedModule.mk_smul_mk, moduleToFiber_mk, Submonoid.coe_mul,
      Submonoid.mk_mul_mk, GradedRingHom.id_apply]

/-- The image of a degree-zero localization element is locally a homogeneous fraction. -/
lemma degreeZeroToSection_mem (f : S)
    (a : GradedModuleDegreeZeroLocalization 𝒜 𝒨 f) :
    (fun x ↦ moduleToFiber (M := M) 𝒜 f x a.1) ∈
      moduleSections 𝒜 𝒨 (ProjectiveSpectrum.basicOpen 𝒜 f) := by
  let := moduleFunctionModule (M := M) 𝒜 (ProjectiveSpectrum.basicOpen 𝒜 f)
  rcases a with ⟨a, ha⟩
  let F : LocalizedModule.Away (R := S) f M →ₗ[S]
      (∀ x : ProjectiveSpectrum.basicOpen 𝒜 f, ModuleFiber (M := M) 𝒜 x.1) :=
    LinearMap.pi (fun x ↦ moduleToFiber 𝒜 f x)
  change F a ∈ _
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨d, n, hf, m, hm, rfl⟩ := ha
    intro x
    refine ⟨_, x.2, 𝟙 _, n * d, m, f ^ n, ?_, ?_,
      fun y ↦ y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem y.2 n, ?_⟩
    · simpa only [nsmul_eq_mul, Nat.cast_mul] using hm
    · simpa using SetLike.pow_mem_graded n hf
    · intro y
      exact moduleToFiber_mk 𝒜 f y m _
  | zero =>
    rw [map_zero]
    exact (moduleSections 𝒜 𝒨 (ProjectiveSpectrum.basicOpen 𝒜 f)).zero_mem
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (moduleSections 𝒜 𝒨 (ProjectiveSpectrum.basicOpen 𝒜 f)).add_mem ha hb
  | smul r a _ ha =>
    have h := (moduleSections 𝒜 𝒨 (ProjectiveSpectrum.basicOpen 𝒜 f)).smul_mem
      (ProjectiveSpectrum.Proj.awayToSection 𝒜 f r) ha
    have heq : F (HomogeneousLocalization.val r • a) =
        (ProjectiveSpectrum.Proj.awayToSection 𝒜 f r) • F a :=
      funext fun x ↦ moduleToFiber_smul 𝒜 f x r a
    exact heq.symm ▸ h

/-- The sections over a standard open form a module over the degree-zero localization there. -/
noncomputable instance standardOpenModule (f : S) :
    Module (HomogeneousLocalization.Away 𝒜 f)
      (moduleSections 𝒜 𝒨 (ProjectiveSpectrum.basicOpen 𝒜 f)) :=
  Module.compHom _ (ProjectiveSpectrum.Proj.awayToSection 𝒜 f).hom

/-- The canonical map `M_(f) → Γ(D₊(f), M̃)`, which sends a homogeneous fraction to this fraction in
every fiber. -/
noncomputable def degreeZeroToSection (f : S) :
    GradedModuleDegreeZeroLocalization 𝒜 𝒨 f →ₗ[HomogeneousLocalization.Away 𝒜 f]
      moduleSections 𝒜 𝒨 (ProjectiveSpectrum.basicOpen 𝒜 f) where
  toFun a := ⟨fun x ↦ moduleToFiber (M := M) 𝒜 f x a.1, degreeZeroToSection_mem 𝒜 𝒨 f a⟩
  map_add' a b := by ext x; exact map_add (moduleToFiber 𝒜 f x) a.1 b.1
  map_smul' r a := by ext x; exact moduleToFiber_smul 𝒜 f x r a.1

/-- A homogeneous fraction `m / f^n` in the degree-zero localization. -/
noncomputable def degreeZeroFraction {f : S} {d : ℕ} (hf : f ∈ 𝒜 d)
    (n : ℕ) (m : M) (hm : m ∈ 𝒨 (n • (d : ℤ))) :
    GradedModuleDegreeZeroLocalization 𝒜 𝒨 f := by
  letI := Module.compHom (R := Localization.Away f)
    (LocalizedModule.Away (R := S) f M)
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  exact ⟨LocalizedModule.mk m ⟨f ^ n, ⟨n, rfl⟩⟩,
    Submodule.subset_span ⟨d, n, hf, m, hm, rfl⟩⟩

/-- The standard-open comparison has the expected formula on homogeneous fractions. -/
@[simp]
theorem degreeZeroToSection_fraction {f : S} {d : ℕ} (hf : f ∈ 𝒜 d)
    (n : ℕ) (m : M) (hm : m ∈ 𝒨 (n • (d : ℤ)))
    (x : ProjectiveSpectrum.basicOpen 𝒜 f) :
    (degreeZeroToSection 𝒜 𝒨 f (degreeZeroFraction 𝒜 𝒨 hf n m hm)).1 x =
      LocalizedModule.mk m
        ⟨f ^ n, x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem x.2 n⟩ :=
  moduleToFiber_mk 𝒜 f x m _

/-- Localization restriction followed by evaluation is evaluation at the same prime. -/
lemma moduleToFiber_restriction (f g : S)
    (hf : ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d) (hg : ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f)
    (x : ProjectiveSpectrum.basicOpen 𝒜 g) (a : LocalizedModule.Away (R := S) f M) :
    moduleToFiber 𝒜 g x
        ((ProjectiveSpectrum.moduleRestrictionMaps 𝒜 𝒨 f g hf hg hfg).localizedMap a) =
      moduleToFiber 𝒜 f ⟨x.1, hfg x.2⟩ a := by
  have hu := ProjectiveSpectrum.isUnit_algebraMap_of_basicOpen_le 𝒜 hf hg hfg
  have heq : (moduleToFiber 𝒜 g x).comp (ProjectiveSpectrum.localizedModuleMap M hu) =
      moduleToFiber 𝒜 f ⟨x.1, hfg x.2⟩ := by
    refine IsLocalizedModule.ext (Submonoid.powers f)
      (LocalizedModule.mkLinearMap (Submonoid.powers f) M)
      (fun s ↦ IsLocalizedModule.map_units
        (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl M)
        ⟨s.1, (Submonoid.powers_le (P := x.1.asHomogeneousIdeal.toIdeal.primeCompl)).mpr
          (hfg x.2) s.2⟩) (LinearMap.ext fun m ↦ ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      ProjectiveSpectrum.localizedModuleMap_mkLinearMap, LinearMap.comp_apply]
    exact (moduleToFiber_mk 𝒜 g x m 1).trans (moduleToFiber_mk 𝒜 f ⟨x.1, hfg x.2⟩ m 1).symm
  exact DFunLike.congr_fun heq a

/-- Degree-zero restriction followed by evaluation is evaluation at the same prime. -/
private lemma moduleToFiber_degreeZeroMap (f g : S)
    (hf : ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d) (hg : ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f)
    (x : ProjectiveSpectrum.basicOpen 𝒜 g) (a : GradedModuleDegreeZeroLocalization 𝒜 𝒨 f) :
    moduleToFiber (M := M) 𝒜 g x
        ((ProjectiveSpectrum.moduleRestrictionMaps 𝒜 𝒨 f g hf hg hfg).degreeZeroMap a).1 =
      moduleToFiber 𝒜 f ⟨x.1, hfg x.2⟩ a.1 := by
  rw [(ProjectiveSpectrum.moduleRestrictionMaps 𝒜 𝒨 f g hf hg hfg).degreeZeroMap_val]
  exact moduleToFiber_restriction 𝒜 𝒨 f g hf hg hfg x a.1

/-- The standard-open comparison intertwines sheaf restriction with the canonical
degree-zero restriction map of 01M4. -/
theorem degreeZeroToSection_restriction (f g : S)
    (hf : ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d) (hg : ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f)
    (a : GradedModuleDegreeZeroLocalization 𝒜 𝒨 f) :
    (associatedModuleSheaf 𝒜 𝒨).val.map (homOfLE hfg).op
        (degreeZeroToSection 𝒜 𝒨 f a) =
      degreeZeroToSection 𝒜 𝒨 g
        ((ProjectiveSpectrum.moduleRestrictionMaps 𝒜 𝒨 f g hf hg hfg).degreeZeroMap a) := by
  apply Subtype.ext
  funext x
  change moduleToFiber 𝒜 f ⟨x.1, hfg x.2⟩ a.1 =
    moduleToFiber 𝒜 g x
      ((ProjectiveSpectrum.moduleRestrictionMaps 𝒜 𝒨 f g hf hg hfg).degreeZeroMap a).1
  exact (moduleToFiber_degreeZeroMap 𝒜 𝒨 f g hf hg hfg x a).symm

/-- The sections of the associated sheaf over an open are a module over the structure sheaf. -/
noncomputable instance associatedModuleSheafSectionModule
    (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    Module ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj (op U))
      ((associatedModuleSheaf 𝒜 𝒨).val.obj (op U)) :=
  modulePresheafModule 𝒜 𝒨 (op U)

/-- The displayed section modules are the section modules of the constructed sheaf. -/
noncomputable def associatedModuleSheafSectionsEquiv
    (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    (associatedModuleSheaf 𝒜 𝒨).val.obj (op U) ≃ₗ[
      (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj (op U)]
      moduleSections 𝒜 𝒨 U := LinearEquiv.refl _ _

omit [Decomposition 𝒨] in
/-- In the section description, restriction is precomposition with the inclusion of opens. -/
@[simp]
theorem associatedModuleSheaf_restrict_apply
    {U V : Opens (ProjectiveSpectrum.top 𝒜)} (i : V ⟶ U)
    (a : (associatedModuleSheaf 𝒜 𝒨).val.obj (op U)) (x : V) :
    (associatedModuleSheafSectionsEquiv 𝒜 𝒨 V
      ((associatedModuleSheaf 𝒜 𝒨).val.map i.op a)).1 x =
        (associatedModuleSheafSectionsEquiv 𝒜 𝒨 U a).1 (i x) := rfl

/-- The components of `s • m`, for `m` homogeneous, are the products of the components of `s`
with `m`. -/
private lemma decompose_smul_of_mem (s : S) {m : M} {j : ℤ} (hm : m ∈ 𝒨 j) (i : ℕ) :
    (decompose 𝒨 (s • m) (i + j) : M) = (decompose 𝒜 s i : S) • m := by
  induction s using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous k s =>
    have hsm : (s : S) • m ∈ 𝒨 ((k : ℤ) + j) := SetLike.GradedSMul.smul_mem s.2 hm
    by_cases hik : k = i
    · subst hik
      rw [decompose_of_mem_same 𝒨 hsm, decompose_of_mem_same 𝒜 s.2]
    · rw [decompose_of_mem_ne 𝒨 hsm (by lia), decompose_of_mem_ne 𝒜 s.2 hik, zero_smul]
  | add s t hs ht =>
    rw [add_smul, decompose_add, decompose_add, DirectSum.add_apply, DirectSum.add_apply,
      AddMemClass.coe_add, AddMemClass.coe_add, hs, ht, add_smul]

/-- A homogeneous element of `M` whose image is zero in the fibers over `D₊(h)` is annihilated by a
power of `h`. -/
private lemma exists_pow_smul_eq_zero {h : S} {k : ℕ} (hh : h ∈ 𝒜 k) (hk : 0 < k) {m : M} {j : ℤ}
    (hm : m ∈ 𝒨 j) (H : ∀ x ∈ ProjectiveSpectrum.basicOpen 𝒜 h,
      ∃ s : S, s ∉ x.asHomogeneousIdeal ∧ s • m = 0) : ∃ n : ℕ, h ^ n • m = 0 := by
  classical
  refine ProjectiveSpectrum.exists_pow_mem_of_forall_mem_basicOpen 𝒜 hh hk
    (LinearMap.toSpanSingleton S M m).ker fun x hx ↦ ?_
  obtain ⟨s, hsx, hs⟩ := H x hx
  obtain ⟨i, hi⟩ : ∃ i, (decompose 𝒜 s i : S) ∉ x.asHomogeneousIdeal := by
    by_contra hc
    push Not at hc
    exact hsx (sum_support_decompose 𝒜 s ▸ Ideal.sum_mem _ fun i _ ↦ hc i)
  refine ⟨_, ?_, ⟨i, SetLike.coe_mem _⟩, hi⟩
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← decompose_smul_of_mem 𝒜 𝒨 s hm i, hs,
    decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

/-- A fraction `m / s` is zero if and only if some element of the multiplicative set annihilates
`m`. -/
private lemma mk_eq_zero_iff {T : Submonoid S} {m : M} {s : T} :
    LocalizedModule.mk m s = 0 ↔ ∃ u : T, u • m = 0 := by
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_eq_zero']

/-- A degree-zero fraction that vanishes in every fiber over `D₊(f)` is zero. -/
private lemma degreeZeroLocalization_eq_zero_of_fibers {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (a : GradedModuleDegreeZeroLocalization 𝒜 𝒨 f)
    (ha : ∀ x : ProjectiveSpectrum.basicOpen 𝒜 f,
      moduleToFiber (M := M) 𝒜 f x a.1 = 0) : a = 0 := by
  obtain ⟨a, haf⟩ := a
  obtain ⟨n, m, hm, rfl⟩ :=
    (ProjectiveSpectrum.mem_gradedModuleDegreeZeroLocalization_iff 𝒜 𝒨 hf a).1 haf
  obtain ⟨N, hN⟩ := exists_pow_smul_eq_zero 𝒜 𝒨 hf hd hm fun x hx ↦ by
    obtain ⟨s, hs⟩ := mk_eq_zero_iff.1 ((moduleToFiber_mk ..).symm.trans (ha ⟨x, hx⟩))
    exact ⟨s, s.2, hs⟩
  exact Subtype.ext (mk_eq_zero_iff.2 ⟨⟨f ^ N, N, rfl⟩, hN⟩)

/-- Distinct degree-zero fractions give distinct sections on a positive-degree standard open. -/
@[stacks 01M6 "part (3), injectivity of the standard-open comparison"]
theorem degreeZeroToSection_injective {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    Function.Injective (degreeZeroToSection 𝒜 𝒨 f) := by
  intro a b hab
  apply sub_eq_zero.mp
  have hsub : degreeZeroToSection 𝒜 𝒨 f (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have hval : (degreeZeroToSection 𝒜 𝒨 f (a - b)).1 = 0 :=
    congrArg Subtype.val hsub
  have hfib : ∀ x : ProjectiveSpectrum.basicOpen 𝒜 f,
      moduleToFiber (M := M) 𝒜 f x (a.1 - b.1) = 0 := by
    intro x
    have hx := congrFun hval x
    change moduleToFiber (M := M) 𝒜 f x (a.1 - b.1) = 0 at hx
    exact hx
  exact degreeZeroLocalization_eq_zero_of_fibers 𝒜 𝒨 hf hd (a - b) hfib

omit [Decomposition 𝒨] in
/-- A section over `D₊(f)` is given by homogeneous fractions `m i / g i` over the members of a
finite covering of `D₊(f)` by standard opens `D₊(g i)`. -/
private lemma exists_fractions {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (a : moduleSections 𝒜 𝒨 (ProjectiveSpectrum.basicOpen 𝒜 f)) :
    ∃ (n : ℕ) (g : Fin n → S) (m : Fin n → M) (e : Fin n → ℕ),
      (∀ i, 0 < e i ∧ g i ∈ 𝒜 (e i) ∧ m i ∈ 𝒨 (e i)) ∧
      ProjectiveSpectrum.basicOpen 𝒜 f = ⨆ i, ProjectiveSpectrum.basicOpen 𝒜 (g i) ∧
      ∀ i y (hy : y ∈ ProjectiveSpectrum.basicOpen 𝒜 f)
        (hi : y ∈ ProjectiveSpectrum.basicOpen 𝒜 (g i)),
        a.1 ⟨y, hy⟩ = LocalizedModule.mk (m i) ⟨g i, hi⟩ := by
  choose V hxV iV k m s hm hs hsV ha using a.2
  obtain ⟨n, g, e, hg, hU, hsub⟩ := ProjectiveSpectrum.exists_finite_basicOpen_refinement 𝒜 hf hd V
    fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  choose x hx using hsub
  have hgs (i : Fin n) : ProjectiveSpectrum.basicOpen 𝒜 (g i * s (x i)) =
      ProjectiveSpectrum.basicOpen 𝒜 (g i) := by
    rw [ProjectiveSpectrum.basicOpen_mul]
    exact inf_eq_left.2 fun y hy ↦ hsV (x i) ⟨y, hx i hy⟩
  refine ⟨n, fun i ↦ g i * s (x i), fun i ↦ g i • m (x i), fun i ↦ e i + k (x i),
    fun i ↦ ⟨Nat.add_pos_left (hg i).1 _, SetLike.mul_mem_graded (hg i).2 (hs _), ?_⟩,
    by simp only [hU, hgs], fun i y hy hi ↦ ?_⟩
  · rw [Nat.cast_add]
    exact SetLike.GradedSMul.smul_mem (hg i).2 (hm (x i))
  · have hi' : y ∈ ProjectiveSpectrum.basicOpen 𝒜 (g i) := hgs i ▸ hi
    exact (ha (x i) ⟨y, hx i hi'⟩).trans (LocalizedModule.mk_cancel_common_left
      (⟨g i, hi'⟩ : y.asHomogeneousIdeal.toIdeal.primeCompl) ⟨_, hsV (x i) ⟨y, hx i hi'⟩⟩ _).symm

/-- The fractions of `exists_fractions` can be chosen with `g j • m i = g i • m j`. -/
private lemma exists_compatible_fractions {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (a : moduleSections 𝒜 𝒨 (ProjectiveSpectrum.basicOpen 𝒜 f)) :
    ∃ (n : ℕ) (g : Fin n → S) (m : Fin n → M) (e : Fin n → ℕ),
      (∀ i, g i ∈ 𝒜 (e i) ∧ m i ∈ 𝒨 (e i)) ∧
      ProjectiveSpectrum.basicOpen 𝒜 f = ⨆ i, ProjectiveSpectrum.basicOpen 𝒜 (g i) ∧
      (∀ i j, g j • m i = g i • m j) ∧
      ∀ i y (hy : y ∈ ProjectiveSpectrum.basicOpen 𝒜 f)
        (hi : y ∈ ProjectiveSpectrum.basicOpen 𝒜 (g i)),
        a.1 ⟨y, hy⟩ = LocalizedModule.mk (m i) ⟨g i, hi⟩ := by
  obtain ⟨n, g, m, e, hg, hU, ha⟩ := exists_fractions 𝒜 𝒨 hf hd a
  have hN (p : Fin n × Fin n) :
      ∃ N, (g p.1 * g p.2) ^ N • (g p.2 • m p.1 - g p.1 • m p.2) = 0 := by
    refine exists_pow_smul_eq_zero 𝒜 𝒨 (SetLike.mul_mem_graded (hg p.1).2.1 (hg p.2).2.1)
      (Nat.add_pos_left (hg p.1).1 _) (j := (e p.1 : ℤ) + e p.2) (sub_mem ?_ ?_) fun x hx ↦ ?_
    · rw [add_comm]
      exact SetLike.GradedSMul.smul_mem (hg p.2).2.1 (hg p.1).2.2
    · exact SetLike.GradedSMul.smul_mem (hg p.1).2.1 (hg p.2).2.2
    · rw [ProjectiveSpectrum.basicOpen_mul] at hx
      have hxf : x ∈ ProjectiveSpectrum.basicOpen 𝒜 f := hU ▸ Opens.mem_iSup.2 ⟨p.1, hx.1⟩
      obtain ⟨s, hs⟩ := LocalizedModule.mk_eq.1 ((ha p.1 x hxf hx.1).symm.trans (ha p.2 x hxf hx.2))
      exact ⟨s, s.2, by rw [smul_sub, sub_eq_zero]; exact hs⟩
  choose N hN using hN
  let K := Finset.univ.sup N
  refine ⟨n, fun i ↦ g i ^ (K + 1), fun i ↦ g i ^ K • m i, fun i ↦ (K + 1) • e i, fun i ↦
    ⟨SetLike.pow_mem_graded _ (hg i).2.1, ?_⟩, ?_, fun i j ↦ ?_, fun i y hy hi ↦ ?_⟩
  · have h : g i ^ K • m i ∈ 𝒨 ((K • e i : ℕ) + (e i : ℤ)) :=
      SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded K (hg i).2.1) (hg i).2.2
    simpa only [add_smul, one_smul, Nat.cast_add] using h
  · simp only [hU, ProjectiveSpectrum.basicOpen_pow 𝒜 _ _ K.succ_pos]
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := N) (Finset.mem_univ (i, j)))
    have h : (g i * g j) ^ K • (g j • m i - g i • m j) = 0 := by
      rw [show K = c + N (i, j) from hc, pow_add, mul_smul, hN (i, j), smul_zero]
    rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at h
    rw [smul_smul, smul_smul]
    convert h using 2 <;> ring
  · have hi' : y ∈ ProjectiveSpectrum.basicOpen 𝒜 (g i) :=
      ProjectiveSpectrum.basicOpen_pow 𝒜 (g i) _ K.succ_pos ▸ hi
    refine (ha i y hy hi').trans (LocalizedModule.mk_eq.2 ⟨1, ?_⟩)
    simp only [one_smul, Submonoid.smul_def, smul_smul, pow_succ']

omit [Decomposition 𝒨] in
/-- If the `D₊(g i)` cover `D₊(f)`, then a power of `f` is a combination of the `g i` with
homogeneous coefficients. -/
private lemma exists_pow_eq_sum {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) {n : ℕ}
    {g : Fin n → S} {m : Fin n → M} {e : Fin n → ℕ} (hg : ∀ i, g i ∈ 𝒜 (e i) ∧ m i ∈ 𝒨 (e i))
    (hU : ProjectiveSpectrum.basicOpen 𝒜 f = ⨆ i, ProjectiveSpectrum.basicOpen 𝒜 (g i)) :
    ∃ (k : ℕ) (c : Fin n → S), (∀ i, c i • m i ∈ 𝒨 (k • (d : ℤ))) ∧ ∑ i, c i * g i = f ^ k := by
  obtain ⟨k, hk⟩ := ProjectiveSpectrum.exists_pow_mem_of_forall_mem_basicOpen 𝒜 hf hd
    (Ideal.span (Set.range g)) fun x hx ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU ▸ hx)
      exact ⟨g i, Ideal.subset_span ⟨i, rfl⟩, ⟨e i, (hg i).1⟩, hi⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hk
  refine ⟨k, fun i ↦ if e i ≤ k • d then decompose 𝒜 (c i) (k • d - e i) else 0, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · have hcm : (decompose 𝒜 (c i) (k • d - e i) : S) • m i ∈ 𝒨 ((k • d - e i : ℕ) +ᵥ (e i : ℤ)) :=
        SetLike.GradedSMul.smul_mem (SetLike.coe_mem _) (hg i).2
      rwa [vadd_nat_int, Nat.cast_sub h, sub_add_cancel, smul_eq_mul, Nat.cast_mul,
        ← nsmul_eq_mul] at hcm
    · rw [zero_smul]
      exact zero_mem _
  · rw [← decompose_of_mem_same 𝒜 (SetLike.pow_mem_graded k hf), ← hc, decompose_sum,
      DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    split_ifs with h
    · exact (coe_decompose_mul_of_right_mem_of_le 𝒜 (hg i).1 h).symm
    · rw [coe_decompose_mul_of_right_mem_of_not_le 𝒜 (hg i).1 h, zero_mul]

/-- Every section on a positive-degree standard open comes from a degree-zero fraction. -/
@[stacks 01M6 "part (3), surjectivity of the standard-open comparison"]
theorem degreeZeroToSection_surjective {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    Function.Surjective (degreeZeroToSection 𝒜 𝒨 f) := by
  intro a
  obtain ⟨n, g, m, e, hg, hU, hgm, ha⟩ := exists_compatible_fractions 𝒜 𝒨 hf hd a
  obtain ⟨k, c, hc, hck⟩ := exists_pow_eq_sum 𝒜 𝒨 hf hd hg hU
  refine ⟨degreeZeroFraction 𝒜 𝒨 hf k (∑ i, c i • m i) (sum_mem fun i _ ↦ hc i),
    Subtype.ext (funext fun ⟨y, hy⟩ ↦ ?_)⟩
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU ▸ hy)
  rw [degreeZeroToSection_fraction, ha j y hy hj, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, Finset.smul_sum, ← hck, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, hgm i j, smul_smul]

/-- The sections over a standard open form a module over the degree-zero localization there. -/
noncomputable instance associatedModuleSheafStandardOpenModule (f : S) :
    Module (HomogeneousLocalization.Away 𝒜 f)
      ((associatedModuleSheaf 𝒜 𝒨).val.obj (.op (ProjectiveSpectrum.basicOpen 𝒜 f))) :=
  standardOpenModule 𝒜 𝒨 f

/-- The canonical linear isomorphism of the sections over `D₊(f)` with `M_(f)`. -/
@[stacks 01M6 "part (3), canonical linear identification on standard opens"]
noncomputable def associatedModuleSheafStandardOpenEquiv {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    (associatedModuleSheaf 𝒜 𝒨).val.obj (.op (ProjectiveSpectrum.basicOpen 𝒜 f))
      ≃ₗ[HomogeneousLocalization.Away 𝒜 f]
        GradedModuleDegreeZeroLocalization 𝒜 𝒨 f :=
  (LinearEquiv.ofBijective (degreeZeroToSection 𝒜 𝒨 f)
    ⟨degreeZeroToSection_injective 𝒜 𝒨 hf hd,
      degreeZeroToSection_surjective 𝒜 𝒨 hf hd⟩).symm

end AlgebraicGeometry.ProjectiveSpectrum.Proj

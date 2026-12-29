/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExteriorSymmetricConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebraUniversal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Preliminaries.ModulesOnSites.Presheaf.Tensor
public import Preliminaries.ModulesOnSites.Sheaf.IntGradedExtension
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.CommutativeAlgebra.TensorAlgebra.SemilinearMap
public import Preliminaries.CommutativeAlgebra.TensorAlgebra.ToTensorPowerRange

/-!
# The tensor, exterior and symmetric algebras of a sheaf of modules

`SheafOfModules.TensorExteriorSymmetricAlgebras J F` (in
`Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras`) bundles the three
graded algebras Stacks Section 17.21 attaches to a sheaf of modules `F` on a ringed site,
together with their three universal properties, the identification of the homogeneous pieces of
`T(F)` with the sheafified tensor powers of `F`, and the two quotient maps. This file
**constructs the three algebras and every field of that bundle** for a sheaf of modules `F`; the
inhabitant of the bundle is assembled as `SheafOfModules.sheafifiedAlgebras` in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk`, and its ringed-space
case
`SheafOfModules.ringedSpaceAlgebras` there carries the `@[stacks 01CF]` attribution.

The three algebras are the degreewise sheafifications
(`DCAG.GradedAlgebra.sheafify`) of the three *sectionwise* graded algebras
`U ↦ T_{O(U)}(F(U))`, `U ↦ ⋀_{O(U)}(F(U))` and `U ↦ Sym_{O(U)}(F(U))` of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseTensorAlgebra` and
`.SectionwiseExteriorSymmetricAlgebra`, whose universal properties are
`Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebraUniversal`. The sheafification is
taken along the **identity** of the ring presheaf of the sheaf of rings, so that the presheaf
being sheafified in degree one is `F.val` itself and the sheafification counit identifies its
sheafification with `F`.

## Main definitions

* `SheafOfModules.sheafifiedTensorAlgebra`, `sheafifiedExteriorAlgebra` and
  `sheafifiedSymmetricAlgebra`: the three sheaves of graded algebras, with their degree-one
  generators `sheafifiedTensorGenerator`, `sheafifiedExteriorGenerator` and
  `sheafifiedSymmetricGenerator`.
* `SheafOfModules.sheafifiedValIso`: the sheafification of `F.val` is `F`, a case of
  `PresheafOfModules.sheafifyCounitIso`.
* `PresheafOfModules.tensorAlgebraPieceZeroIso` and `exteriorAlgebraPieceZeroIso`: the degree-zero
  pieces of the two sectionwise algebras are the structure presheaf, by
  `TensorAlgebra.algebraMapInv` respectively `ExteriorAlgebra.algebraMapInv`.

## Main results

* `SheafOfModules.GradedAlgebra.IsUniversal.ofIso` and its three instances
  `isTensorAlgebra_ofIso`, `isExteriorAlgebra_ofIso`, `isSymmetricAlgebra_ofIso`: **a universal
  property transports along an isomorphism of the generating sheaf of modules.**
* `ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_intPiece_zero` and
  `algebraMapInv_mapₛₗ_of_mem_intPiece_zero`: the exterior analogues of
  `TensorAlgebra.algebraMap_algebraMapInv_of_mem_intPiece_zero` and
  `TensorAlgebra.algebraMapInv_mapₛₗ_of_mem_intPiece_zero`.

## Implementation notes

**Why the sheafification is along the identity.** `DCAG.GradedAlgebra.sheafify` sheafifies
along any locally bijective `α : R₀ ⟶ R.obj`. Taking `R₀ := R.obj` and `α := 𝟙 R.obj` makes
`PresheafOfModules.restrictScalars α` the identity on objects *definitionally*, so the right
adjoint `SheafOfModules.forget R ⋙ restrictScalars α` sends `F` to `F.val` on the nose and the
sheafification counit is an isomorphism `(sheafification α).obj F.val ≅ F` with no transport.
With any other `α` the degree-one identification would have to cross a restriction of scalars.
`CategoryTheory.Sheaf.toRingCatMap J (𝟙 Osharp.obj) = 𝟙 (toRingCat J Osharp).obj` holds by `rfl`,
which is what lets `SheafOfModules.tensorPowerSheafifyIso` — stated for a morphism of presheaves
of *commutative* rings — be applied here.

**Universes.** The module universe is the ring universe `w`, exactly as in the bundle: the
degree-zero identifications compare with `PresheafOfModules.unit`, whose sections are the ring's,
and `SheafOfModules.unit` exists only there. This is the constraint the bundle itself records,
not a new one, and the ringed-space case of Section 17.21 — where
`structureSheafRing X = CategoryTheory.Sheaf.toRingCat _ X.sheaf` by `rfl` — has
all the universes equal anyway.

**The degree transport is paid once, at free degrees.** The `tensorPieceIso_mul_left` field
multiplies a degree-`1` by a degree-`n+1` section and compares the result with degree `n+2`,
so it carries `Eq.mp (congrArg _ h)` for `h : 1 + (n + 1) = n + 2` — an equality that cannot be
`subst`ed where the field is stated, since the degrees there are not local variables.
`DCAG.GradedAlgebra.eq_mp_sheafifyUnit` and `SheafOfModules.GradedAlgebra.map_eq_mp_mul` state
the two steps that transport is used in at *free* integer degrees, where `subst` applies, and are
then applied at the concrete ones.

**Why several steps are their own lemmas.** `sheafifiedTensorMul_gen_unit_eq_mp`,
`sheafifiedTensorPieceIso_add_two_unit_of_eq` and `tensorMulLeftSection_map` are split out of
`tensorMulLeftSection_eq` rather than inlined. Each of the three is a single application whose
arguments the elaborator would otherwise unify at once, exhausting its budget at `whnf`: the
homogeneous pieces of the sheafified algebra are spelled `((A.sheafify α).piece k).val.obj X` on
one side of each equation and `(PresheafOfModules.sheafifyRestrict α (P k)).obj X` on the other,
and the two agree only after unfolding the sheafification. Splitting the applications — and, in
`sheafifiedTensorPieceIso_add_two_unit_of_eq`, taking the sectionwise section as a *parameter*
with its presentation as a pure tensor as a hypothesis rather than writing it out — makes each
unification happen against a goal that is already fixed.

**No `@[stacks]` tag.** Tag 0FQW is the definition of a sheaf of graded algebras, carried by
`SheafOfModules.GradedAlgebra`; Section 17.21 is a section rather than a tagged statement, and
the bundle `SheafOfModules.TensorExteriorSymmetricAlgebras` it inhabits is itself untagged. What
is here is the construction the implementation notes of
`Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras` and
`.TensorAlgebraConstruction` record as missing.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

universe v u w t a

/-! ## Degree zero of the exterior algebra -/

namespace ExteriorAlgebra

section IntPieceZero

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- The degree-zero exterior power is the image of the base ring. -/
theorem intPiece_zero : intPiece R M 0 = 1 := pow_zero _

/-- The image of a scalar lies in degree zero. -/
theorem algebraMap_mem_intPiece_zero (r : R) :
    algebraMap R (ExteriorAlgebra R M) r ∈ intPiece R M 0 :=
  (intPiece_zero R M).symm ▸ Submodule.mem_one.mpr ⟨r, rfl⟩

/-- A degree-zero element of the exterior algebra is the image of a scalar, and
`ExteriorAlgebra.algebraMapInv` names that scalar. -/
theorem algebraMap_algebraMapInv_of_mem_intPiece_zero {x : ExteriorAlgebra R M}
    (hx : x ∈ intPiece R M 0) : algebraMap R (ExteriorAlgebra R M) (algebraMapInv x) = x := by
  rw [intPiece_zero] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
  exact congrArg (algebraMap R (ExteriorAlgebra R M)) (algebraMap_leftInverse M r)

/-- **Base change on degree zero is the ring homomorphism itself**, read through
`ExteriorAlgebra.algebraMapInv`. -/
theorem algebraMapInv_mapₛₗ_of_mem_intPiece_zero {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] (φ : R →+* S) (u : M →ₛₗ[φ] N) {x : ExteriorAlgebra R M}
    (hx : x ∈ intPiece R M 0) : algebraMapInv (mapₛₗ φ u x) = φ (algebraMapInv x) := by
  conv_lhs => rw [← algebraMap_algebraMapInv_of_mem_intPiece_zero R M hx]
  rw [mapₛₗ_algebraMap, algebraMap_leftInverse]

end IntPieceZero

end ExteriorAlgebra

/-! ## Sheafification of the underlying presheaf of a sheaf of modules -/

namespace PresheafOfModules

section Counit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- **The sheafification of the underlying presheaf of a sheaf of modules is that sheaf.** This
is the counit of the sheafification adjunction, which Mathlib proves to be an isomorphism. -/
noncomputable def sheafifyCounitIso (M : SheafOfModules.{a} R) :
    (sheafification α).obj ((SheafOfModules.forget R ⋙ restrictScalars α).obj M) ≅ M :=
  (asIso ((sheafificationAdjunction α).counit)).app M

/-- The counit isomorphism undoes the sheafification unit on local sections. -/
theorem sheafifyCounitIso_hom_sheafifyUnit_apply (M : SheafOfModules.{a} R) (X : Cᵒᵖ)
    (t : ((SheafOfModules.forget R ⋙ restrictScalars α).obj M).obj X) :
    (sheafifyCounitIso α M).hom.val.app X
        (Hom.app (sheafifyUnit α ((SheafOfModules.forget R ⋙ restrictScalars α).obj M)) X t) =
      t :=
  hom_congr_apply' ((sheafificationAdjunction α).right_triangle_components M) X t

/-- The inverse of the counit isomorphism *is* the sheafification unit on local sections. -/
theorem sheafifyCounitIso_inv_apply (M : SheafOfModules.{a} R) (X : Cᵒᵖ)
    (t : ((SheafOfModules.forget R ⋙ restrictScalars α).obj M).obj X) :
    (sheafifyCounitIso α M).inv.val.app X t =
      Hom.app (sheafifyUnit α ((SheafOfModules.forget R ⋙ restrictScalars α).obj M)) X t := by
  conv_lhs => rw [← sheafifyCounitIso_hom_sheafifyUnit_apply α M X t]
  exact SheafOfModules.iso_inv_hom_app_apply (sheafifyCounitIso α M) X _

/-- **The transpose of a morphism into a sheaf, on unit images.** The morphism out of the
sheafification that the adjunction produces from `φ` — written here as `sheafification α` applied
to `φ` followed by the counit, which is what the adjunction's `homEquiv` unfolds to — agrees with
`φ` on the unit image of a local section. -/
theorem sheafifyCounitIso_map_comp_apply (M : SheafOfModules.{a} R)
    {N : PresheafOfModules.{a} R₀}
    (φ : N ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj M) (X : Cᵒᵖ) (s : N.obj X) :
    ((sheafification α).map φ ≫ (sheafifyCounitIso α M).hom).val.app X
        (Hom.app (sheafifyUnit α N) X s) = Hom.app φ X s := by
  rw [show (((sheafification α).map φ ≫ (sheafifyCounitIso α M).hom)).val.app X
      (Hom.app (sheafifyUnit α N) X s) =
    (sheafifyCounitIso α M).hom.val.app X
      (((sheafification α).map φ).val.app X (Hom.app (sheafifyUnit α N) X s)) from rfl,
    unit_naturality_apply φ X s, sheafifyCounitIso_hom_sheafifyUnit_apply]

end Counit

/-! ## The sectionwise degree-one and degree-zero identifications -/

section PieceIsos

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

variable (F : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat))

/-- **Degree zero of the sectionwise exterior algebra, on sections, is the base ring.** -/
noncomputable def exteriorAlgebraPieceZeroEquiv (X : Cᵒᵖ) :
    (exteriorAlgebraPiece (0 : ℤ) F).obj X ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      ((O ⋙ forget₂ _ RingCat).obj X) where
  toFun x := ExteriorAlgebra.algebraMapInv (exteriorAlgebraPieceVal (0 : ℤ) F X x)
  map_add' x y := map_add _ _ _
  map_smul' r x := by
    change ExteriorAlgebra.algebraMapInv (r • exteriorAlgebraPieceVal (0 : ℤ) F X x) = _
    rw [map_smul]
    rfl
  invFun r := ⟨algebraMap _ _ r, ExteriorAlgebra.algebraMap_mem_intPiece_zero _ _ r⟩
  left_inv x := Subtype.ext
    (ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_intPiece_zero _ _
      (x : ↥(ExteriorAlgebra.intPiece _ _ (0 : ℤ))).2)
  right_inv r := ExteriorAlgebra.algebraMap_leftInverse _ r

/-- **The degree-zero piece of the sectionwise exterior algebra is the structure presheaf.** -/
noncomputable def exteriorAlgebraPieceZeroIso :
    exteriorAlgebraPiece (0 : ℤ) F ≅ unit (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := by
  refine isoMk (fun X => (exteriorAlgebraPieceZeroEquiv F X).toModuleIso) ?_
  intro X Y f
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact ExteriorAlgebra.algebraMapInv_mapₛₗ_of_mem_intPiece_zero _ _ _ (F.restrictₛₗ f)
    (x : ↥(ExteriorAlgebra.intPiece _ _ (0 : ℤ))).2

/-- The degree-zero identification takes the algebra unit to `1`. -/
theorem exteriorAlgebraPieceZeroIso_hom_one (X : Cᵒᵖ) :
    Hom.app (exteriorAlgebraPieceZeroIso F).hom X ((exteriorAlgebraOne F).eval X) =
      (1 : (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) := by
  change ExteriorAlgebra.algebraMapInv
      (1 : ExteriorAlgebra ((O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) (F.obj X)) = 1
  exact map_one _

/-- The degree-zero identification of the sectionwise exterior algebra, on sections. -/
@[simp]
theorem exteriorAlgebraPieceZeroIso_hom_apply (X : Cᵒᵖ)
    (x : (exteriorAlgebraPiece (0 : ℤ) F).obj X) :
    Hom.app (exteriorAlgebraPieceZeroIso F).hom X x =
      ExteriorAlgebra.algebraMapInv (exteriorAlgebraPieceVal (0 : ℤ) F X x) := rfl

end PieceIsos

end PresheafOfModules

/-! ## Transport of a universal property along an isomorphism -/

namespace SheafOfModules

section IsoSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- An isomorphism of sheaves of modules undoes its inverse on local sections. -/
theorem iso_hom_app_apply_inv {M N : SheafOfModules.{a} R} (e : M ≅ N) (X : Cᵒᵖ)
    (y : N.val.obj X) : e.hom.val.app X (e.inv.val.app X y) = y :=
  iso_inv_hom_app_apply e.symm X y

/-- An isomorphism of sheaves of modules is surjective on local sections over every object. -/
theorem iso_hom_app_surjective {M N : SheafOfModules.{a} R} (e : M ≅ N) (X : Cᵒᵖ) :
    Function.Surjective (e.hom.val.app X) := fun y =>
  ⟨e.inv.val.app X y, iso_hom_app_apply_inv e X y⟩

end IsoSections

namespace GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {M N : SheafOfModules.{a} R}

/-- Squaring to zero is unchanged by precomposing a degree-one generator with an isomorphism of
the generating sheaf of modules. -/
theorem squareZero_comp_iff (e : N ≅ M) {B : GradedAlgebra.{t, a} R} (κ : M ⟶ B.piece 1) :
    SquareZero (e.hom ≫ κ) ↔ SquareZero κ := by
  refine ⟨fun h U s => ?_, fun h U s => h U _⟩
  obtain ⟨s', rfl⟩ := iso_hom_app_surjective e U s
  exact h U s'

/-- Pairwise commutation is unchanged by precomposing a degree-one generator with an isomorphism
of the generating sheaf of modules. -/
theorem pairwiseCommutes_comp_iff (e : N ≅ M) {B : GradedAlgebra.{t, a} R}
    (κ : M ⟶ B.piece 1) : PairwiseCommutes (e.hom ≫ κ) ↔ PairwiseCommutes κ := by
  refine ⟨fun h U s u => ?_, fun h U s u => h U _ _⟩
  obtain ⟨s', rfl⟩ := iso_hom_app_surjective e U s
  obtain ⟨u', rfl⟩ := iso_hom_app_surjective e U u
  exact h U s' u'

/-- **A universal property of a sheaf of graded algebras transports along an isomorphism of the
generating sheaf of modules**, provided the property of generators transports. -/
theorem IsUniversal.ofIso (e : N ≅ M)
    {P : ∀ B : GradedAlgebra.{t, a} R, (M ⟶ B.piece 1) → Prop}
    {P' : ∀ B : GradedAlgebra.{t, a} R, (N ⟶ B.piece 1) → Prop}
    (hP : ∀ (B : GradedAlgebra.{t, a} R) (κ : M ⟶ B.piece 1), P' B (e.hom ≫ κ) ↔ P B κ)
    {A : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1} (hA : IsUniversal P A ι) :
    IsUniversal P' A (e.hom ≫ ι) := by
  refine ⟨(hP A ι).2 hA.1, fun B κ' hκ' => ?_⟩
  obtain ⟨g, hg, hgu⟩ := hA.2 B (e.inv ≫ κ') ((hP B (e.inv ≫ κ')).1 (by
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]; exact hκ'))
  refine ⟨g, ?_, fun h hh => hgu h ?_⟩
  · change (e.hom ≫ ι) ≫ g.app 1 = κ'
    rw [Category.assoc, hg, Iso.hom_inv_id_assoc]
  · change ι ≫ h.app 1 = e.inv ≫ κ'
    have hh' : (e.hom ≫ ι) ≫ h.app 1 = κ' := hh
    rw [← hh', Category.assoc, Iso.inv_hom_id_assoc]

/-- The exterior-algebra universal property transports along an isomorphism of the generating
sheaf of modules. -/
theorem isExteriorAlgebra_ofIso (e : N ≅ M) {A : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1}
    (hA : IsExteriorAlgebra A ι) : IsExteriorAlgebra A (e.hom ≫ ι) :=
  IsUniversal.ofIso e (fun _ κ => squareZero_comp_iff e κ) hA

/-- The symmetric-algebra universal property transports along an isomorphism of the generating
sheaf of modules. -/
theorem isSymmetricAlgebra_ofIso (e : N ≅ M) {A : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1}
    (hA : IsSymmetricAlgebra A ι) : IsSymmetricAlgebra A (e.hom ≫ ι) :=
  IsUniversal.ofIso e (fun _ κ => pairwiseCommutes_comp_iff e κ) hA

end GradedAlgebra

/-! ## The construction -/

open PresheafOfModules DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))

/-- **The sheafification of the underlying presheaf of `F` is `F`.** The sheafification is taken
along the identity of the ring presheaf, so the right adjoint of the sheafification sends `F` to
`F.val` definitionally and this is the counit. -/
noncomputable def sheafifiedValIso :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj F.val ≅ F :=
  PresheafOfModules.sheafifyCounitIso (𝟙 (toRingCat J Osharp).obj) F

/-! ### The exterior algebra -/

/-- **The exterior algebra `⋀(F)`**: the degreewise sheafification of the sectionwise exterior
algebra `U ↦ ⋀_{O(U)}(F(U))`. -/
noncomputable def sheafifiedExteriorAlgebra : GradedAlgebra.{w, w} (toRingCat J Osharp) :=
  (exteriorAlgebraGradedAlgebra F.val).sheafify (𝟙 (toRingCat J Osharp).obj)

/-- **The degree-one generator of `⋀(F)`.** -/
noncomputable def sheafifiedExteriorGenerator : F ⟶ (sheafifiedExteriorAlgebra J F).piece 1 :=
  (sheafifiedValIso J F).inv ≫
    (exteriorAlgebraGradedAlgebra F.val).sheafifyGen (𝟙 (toRingCat J Osharp).obj)
      (exteriorAlgebraGen F.val)

/-- **`⋀(F)` has the universal property of the exterior algebra on `F`.** -/
theorem isExteriorAlgebra_sheafifiedExteriorAlgebra :
    GradedAlgebra.IsExteriorAlgebra (sheafifiedExteriorAlgebra J F)
      (sheafifiedExteriorGenerator J F) :=
  GradedAlgebra.isExteriorAlgebra_ofIso (sheafifiedValIso J F).symm
    (isExteriorAlgebra_sheafify_exteriorAlgebra (𝟙 (toRingCat J Osharp).obj) F.val)

/-- **The degree-zero identification** `⋀⁰(F) ≅ O`, with the structure sheaf spelled as the
zeroth tensor power, which it is definitionally. -/
noncomputable def sheafifiedExteriorPieceZeroIso :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj
        (exteriorAlgebraPiece (0 : ℤ) F.val) ≅ SheafOfModules.unit (toRingCat J Osharp) :=
  (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).mapIso
      (exteriorAlgebraPieceZeroIso F.val) ≪≫
    PresheafOfModules.sheafifyCounitIso (𝟙 (toRingCat J Osharp).obj)
      (SheafOfModules.unit (toRingCat J Osharp))

/-- The degree-zero identification of `⋀(F)` takes the algebra unit to `1`. -/
theorem sheafifiedExteriorPieceZeroIso_one (U : Cᵒᵖ) :
    (sheafifiedExteriorPieceZeroIso J F).hom.val.app U
        ((sheafifiedExteriorAlgebra J F).one.eval U) =
      (1 : (toRingCat J Osharp).obj.obj U) :=
  (PresheafOfModules.sheafifyCounitIso_map_comp_apply (𝟙 (toRingCat J Osharp).obj)
    (SheafOfModules.unit (toRingCat J Osharp)) (exteriorAlgebraPieceZeroIso F.val).hom U
    ((exteriorAlgebraOne F.val).eval U)).trans (exteriorAlgebraPieceZeroIso_hom_one F.val U)

/-- `⋀(F)` has no nonzero sections in a negative degree. -/
theorem exteriorPiece_eq_zero_of_neg_sheafifiedExteriorAlgebra (n : ℤ) (hn : n < 0) (U : Cᵒᵖ)
    (x : ((sheafifiedExteriorAlgebra J F).piece n).val.obj U) : x = 0 :=
  (exteriorAlgebraGradedAlgebra F.val).sheafify_piece_eq_zero (𝟙 (toRingCat J Osharp).obj) n
    (fun X m => exteriorAlgebraPiece_eq_zero_of_neg hn F.val X m) U x

/-! ### The symmetric algebra -/

/-- **The symmetric algebra `Sym(F)`**: the degreewise sheafification of the sectionwise
symmetric algebra `U ↦ Sym_{O(U)}(F(U))`. -/
noncomputable def sheafifiedSymmetricAlgebra : GradedAlgebra.{w, w} (toRingCat J Osharp) :=
  (symPowIntGradedAlgebra F.val).sheafify (𝟙 (toRingCat J Osharp).obj)

/-- **The degree-one generator of `Sym(F)`.** -/
noncomputable def sheafifiedSymmetricGenerator : F ⟶ (sheafifiedSymmetricAlgebra J F).piece 1 :=
  (sheafifiedValIso J F).inv ≫
    (symPowIntGradedAlgebra F.val).sheafifyGen (𝟙 (toRingCat J Osharp).obj)
      (symPowIntGen F.val)

/-- **`Sym(F)` has the universal property of the symmetric algebra on `F`.** -/
theorem isSymmetricAlgebra_sheafifiedSymmetricAlgebra :
    GradedAlgebra.IsSymmetricAlgebra (sheafifiedSymmetricAlgebra J F)
      (sheafifiedSymmetricGenerator J F) :=
  GradedAlgebra.isSymmetricAlgebra_ofIso (sheafifiedValIso J F).symm
    (isSymmetricAlgebra_sheafify_symmetricAlgebra (𝟙 (toRingCat J Osharp).obj) F.val)

/-- `Sym(F)` has no nonzero sections in a negative degree. -/
theorem symmetricPiece_eq_zero_of_neg_sheafifiedSymmetricAlgebra (n : ℤ) (hn : n < 0) (U : Cᵒᵖ)
    (x : ((sheafifiedSymmetricAlgebra J F).piece n).val.obj U) : x = 0 :=
  (symPowIntGradedAlgebra F.val).sheafify_piece_eq_zero (𝟙 (toRingCat J Osharp).obj) n
    (fun X m => symPowInt_eq_zero_of_neg n F.val hn X m) U x

/-! ### The direct-sum comparison -/

/-- Sheaves of modules on `toRingCat J Osharp` have `ℕ`-indexed coproducts, from the presheaf
case; instance search alone exhausts its budget here. -/
noncomputable instance :
    HasColimitsOfShape (Discrete ℕ) (SheafOfModules.{w} (toRingCat J Osharp)) :=
  @SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
    _ _ _ (toRingCat J Osharp) _ _ _ _ (PresheafOfModules.hasColimitsOfShape _ _)

/-! ### The multiplication field -/

section MulLeft

/-- The inverse of `SheafOfModules.sheafifiedValIso` is the sheafification unit on sections. -/
theorem sheafifiedValIso_inv_apply (U : Cᵒᵖ) (s : F.val.obj U) :
    (sheafifiedValIso J F).inv.val.app U s =
      Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj) F.val) U s :=
  PresheafOfModules.sheafifyCounitIso_inv_apply (𝟙 (toRingCat J Osharp).obj) F U s

end MulLeft

end SheafOfModules

end

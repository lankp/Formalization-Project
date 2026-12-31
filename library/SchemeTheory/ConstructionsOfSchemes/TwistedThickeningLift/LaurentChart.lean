/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedThickeningLift/LaurentChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerInvertible
public import Preliminaries.SheavesOfModules.AmplePowers.ModuleStalk
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.SymmetricToLaurentEpi
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.NonvanishingLocusRestrict
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# Local generators of an invertible sheaf in the ring of its tensor powers

Let `L` be an invertible sheaf on a scheme `X`. For an open `W` the sections over `W` of all tensor
powers of `L` form the graded commutative ring `⨁ L^{⊗k}(W)`, for `k ∈ ℤ`. A chart of `L` over `U`
is a unit `ε` of this ring of degree one whose inverse has degree `-1`. Over a chart every element
of degree `k ≥ 0` is `f ε^k` for a unique function `f`.

## Main definitions

* `DCAG.TwistedThickeningLift.LRing`: the ring of the sections of all tensor powers over an open.
* `DCAG.TwistedThickeningLift.IsHom`: the elements of a given degree.
* `DCAG.TwistedThickeningLift.IsChart`: the charts.

## Main results

* `DCAG.TwistedThickeningLift.IsChart.exists_eq`, `DCAG.TwistedThickeningLift.IsChart.eq_of_eq`:
  every element of degree `k ≥ 0` is `f ε^k` for a unique function `f`.
* `DCAG.TwistedThickeningLift.IsChart.nonvanishingLocusOn_eq`: the locus where the
  section `f ε^k` does not vanish is the locus where `f` does not vanish.
* `DCAG.TwistedThickeningLift.exists_isAffineOpen_isChart`: every point has an affine neighbourhood
  with a chart.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped DCAG.ModuleStalk
open DCAG.Ample (IsInvertibleModule)

universe u

namespace DCAG.TwistedThickeningLift

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- The scheme `X` with the invertible sheaf `L`, with the identity as the morphism to the base. -/
abbrev situation : DCAG.LineBundle.Situation.{u} where
  X := X
  S := X
  f := 𝟙 X
  L := L
  invertible := ‹IsInvertibleModule X L›

/-- The `k`-th tensor power of `L`. -/
abbrev pow (k : ℤ) : X.Modules := (situation L).tensorPower k

/-- The graded algebra of the tensor powers `L^{⊗k}`, for `k ∈ ℤ`, as presheaves. -/
abbrev laurent : DCAG.GradedAlgebra fun k : ℤ ↦ (pow L k).val :=
  (situation L).laurentAlgebra.toPresheafGradedAlgebra

/-- The ring `⨁ L^{⊗k}(W)`, for `k ∈ ℤ`. -/
abbrev LRing (W : X.Opens) : Type u := (laurent L).Total (op W)

/-- The ring `⨁ L^{⊗k}(W)` is commutative. -/
instance (W : X.Opens) : CommRing (LRing L W) :=
  (laurent L).commRingTotal (situation L).laurentAlgebra_mul_comm (op W)

variable {L}

/-- A section of `L^{⊗k}` over `W` as an element of the ring `⨁ L^{⊗k}(W)`. -/
abbrev incl {W : X.Opens} (k : ℤ) (y : Γ(pow L k, W)) : LRing L W :=
  (laurent L).incl k y

/-- The restriction of a section of a tensor power to a smaller open. -/
abbrev pres {W W' : X.Opens} (h : W' ≤ W) {k : ℤ} (y : Γ(pow L k, W)) : Γ(pow L k, W') :=
  DCAG.sectionRestrict (pow L k).val (homOfLE h).op y

/-- The restriction homomorphism of the rings `⨁ L^{⊗k}(W)`. -/
def res {W W' : X.Opens} (h : W' ≤ W) : LRing L W →+* LRing L W' :=
  (laurent L).totalRestrictRingHom (homOfLE h).op

variable (L) in
/-- The homomorphism from the functions on `W` to the ring `⨁ L^{⊗k}(W)`. -/
def alg (W : X.Opens) : Γ(X, W) →+* LRing L W :=
  (laurent L).structureMap (op W)

variable (L) in
/-- An element of the ring `⨁ L^{⊗k}(W)` has degree `k` if it is a section of `L^{⊗k}`. -/
def IsHom {W : X.Opens} (k : ℤ) (a : LRing L W) : Prop :=
  ∃ y : Γ(pow L k, W), incl k y = a

/-- The inclusion of the sections of `L^{⊗k}` into the ring is injective. -/
theorem incl_injective {W : X.Opens} (k : ℤ) :
    Function.Injective (incl (L := L) (W := W) k) :=
  DirectSum.of_injective (β := fun i ↦ ((pow L i).val.obj (op W) : Type u)) k

/-- The product of elements of degrees `i` and `j` is the product of the sections, of degree
`i + j`. -/
theorem incl_mul {W : X.Opens} (i j : ℤ) (x : Γ(pow L i, W)) (y : Γ(pow L j, W)) :
    incl i x * incl j y = incl (i + j) (((situation L).laurentAlgebra.mul i j).app (op W) x y) :=
  (laurent L).incl_mul_incl i j x y

/-- The inclusion of the sections of `L^{⊗k}` commutes with subtraction. -/
theorem incl_sub {W : X.Opens} (k : ℤ) (x y : Γ(pow L k, W)) :
    incl k (x - y) = incl k x - incl k y :=
  map_sub (DirectSum.of (fun i ↦ ((pow L i).val.obj (op W) : Type u)) k) x y

/-- The element given by `f • y` is the product of `f` with the element given by `y`. -/
theorem incl_smul {W : X.Opens} (k : ℤ) (f : Γ(X, W)) (y : Γ(pow L k, W)) :
    incl k (f • y) = alg L W f * incl k y := by
  have h := (laurent L).smul_mul_eq (X := op W) f 1 ((laurent L).incl k y)
  rw [one_mul] at h
  exact ((laurent L).incl_smul (X := op W) k f y).trans h.symm

/-- The restriction of the element given by a section is given by the restriction of the section. -/
theorem res_incl {W W' : X.Opens} (h : W' ≤ W) (k : ℤ) (y : Γ(pow L k, W)) :
    res h (incl k y) = incl k (pres h y) :=
  (laurent L).totalRestrict_incl (homOfLE h).op k y

/-- The restriction of a function in the ring is the restriction of the function. -/
theorem res_alg {W W' : X.Opens} (h : W' ≤ W) (f : Γ(X, W)) :
    res h (alg L W f) = alg L W' (TopCat.Presheaf.restrictOpen f W' h) :=
  (laurent L).structureMap_naturality _ f

/-- Restriction commutes with powers. -/
theorem res_pow {W W' : X.Opens} (h : W' ≤ W) (a : LRing L W) (k : ℕ) :
    res h (a ^ k) = res h a ^ k :=
  map_pow (res h) a k

/-- The restriction of `f a^k` is the restriction of `f` times the `k`-th power of the restriction
of `a`. -/
theorem res_alg_mul_pow {W W' : X.Opens} (h : W' ≤ W) (f : Γ(X, W)) (a : LRing L W) (k : ℕ) :
    res h (alg L W f * a ^ k) = alg L W' (TopCat.Presheaf.restrictOpen f W' h) * res h a ^ k := by
  rw [map_mul, res_pow, res_alg]

/-- The restriction of a restriction is the restriction. -/
theorem res_res {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W') (a : LRing L W) :
    res h' (res h a) = res (h'.trans h) a :=
  ((laurent L).totalRestrict_comp _ _ a).symm

/-- The sections of `L^{⊗0}` are the functions. -/
theorem incl_zero_eq_alg {W : X.Opens} (y : Γ(X, W)) :
    incl (L := L) 0 (show Γ(pow L 0, W) from y) = alg L W y := by
  have h1 : (show Γ(pow L 0, W) from y) =
      y • (show Γ(pow L 0, W) from (situation L).laurentAlgebra.one.eval (op W)) := by
    change y = y * (1 : Γ(X, W))
    rw [mul_one]
  exact (congrArg _ h1).trans ((laurent L).incl_smul 0 y _)

/-- The homomorphism from the functions to the ring is injective. -/
theorem alg_injective (W : X.Opens) : Function.Injective (alg L W) := by
  intro f g h
  rw [← incl_zero_eq_alg, ← incl_zero_eq_alg] at h
  exact incl_injective 0 h

namespace IsHom

/-- The product of elements of degrees `i` and `j` has degree `i + j`. -/
theorem mul {W : X.Opens} {i j : ℤ} {a b : LRing L W} (ha : IsHom L i a) (hb : IsHom L j b) :
    IsHom L (i + j) (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨_, (incl_mul i j x y).symm⟩

/-- An element of degree `i` has degree `j` if `i = j`. -/
theorem of_eq {W : X.Opens} {i j : ℤ} {a : LRing L W} (ha : IsHom L i a) (h : i = j) :
    IsHom L j a := h ▸ ha

/-- The restriction of an element of degree `k` has degree `k`. -/
theorem res {W W' : X.Opens} (h : W' ≤ W) {k : ℤ} {a : LRing L W} (ha : IsHom L k a) :
    IsHom L k (TwistedThickeningLift.res h a) := by
  obtain ⟨y, rfl⟩ := ha
  exact ⟨_, (res_incl h k y).symm⟩

/-- The product of a function and an element of degree `k` has degree `k`. -/
theorem alg_mul {W : X.Opens} {k : ℤ} {a : LRing L W} (ha : IsHom L k a) (f : Γ(X, W)) :
    IsHom L k (alg L W f * a) := by
  obtain ⟨y, rfl⟩ := ha
  exact ⟨f • y, incl_smul k f y⟩

/-- The element `1` has degree zero. -/
theorem one (W : X.Opens) : IsHom L 0 (1 : LRing L W) :=
  ⟨_, ((laurent L).one_eq_incl (op W)).symm⟩

/-- The `n`-th power of an element of degree `k` has degree `n * k`. -/
theorem pow {W : X.Opens} {k : ℤ} {a : LRing L W} (ha : IsHom L k a) (n : ℕ) :
    IsHom L (n * k) (a ^ n) := by
  induction n with
  | zero => simpa using one W
  | succ n ih => exact (ih.mul ha).of_eq (by push_cast; ring)

/-- An element of degree zero is a function. -/
theorem exists_alg {W : X.Opens} {a : LRing L W} (ha : IsHom L 0 a) :
    ∃ f : Γ(X, W), a = TwistedThickeningLift.alg L W f := by
  obtain ⟨y, rfl⟩ := ha
  exact ⟨y, incl_zero_eq_alg (L := L) y⟩

end IsHom

/-! ### Charts -/

variable (L) in
/-- A chart of `L` over `U` is an element `ε` of degree one of the ring over `U` that has an inverse
of degree `-1`. -/
def IsChart {U : X.Opens} (ε : LRing L U) : Prop :=
  IsHom L 1 ε ∧ ∃ ε' : LRing L U, IsHom L (-1) ε' ∧ ε * ε' = 1

namespace IsChart

/-- The restriction of a chart is a chart. -/
theorem res {U W : X.Opens} (h : W ≤ U) {ε : LRing L U} (hε : IsChart L ε) :
    IsChart L (TwistedThickeningLift.res h ε) := by
  obtain ⟨h1, ε', h2, h3⟩ := hε
  refine ⟨h1.res h, _, h2.res h, ?_⟩
  rw [← map_mul, h3, map_one]

/-- Over a chart `ε`, every element of degree `k ≥ 0` is `f ε^k` for a function `f`. -/
theorem exists_eq {U : X.Opens} {ε : LRing L U} (hε : IsChart L ε) {k : ℕ} {a : LRing L U}
    (ha : IsHom L k a) : ∃ f : Γ(X, U), a = alg L U f * ε ^ k := by
  obtain ⟨-, ε', h2, h3⟩ := hε
  obtain ⟨f, hf⟩ := ((ha.mul (h2.pow k)).of_eq (by ring)).exists_alg
  refine ⟨f, ?_⟩
  rw [← hf, mul_assoc, ← mul_pow, mul_comm ε' ε, h3, one_pow, mul_one]

/-- Over a chart `ε`, the function `f` is determined by `f ε^k`. -/
theorem eq_of_eq {U : X.Opens} {ε : LRing L U} (hε : IsChart L ε) {k : ℕ} {f g : Γ(X, U)}
    (h : alg L U f * ε ^ k = alg L U g * ε ^ k) : f = g := by
  obtain ⟨-, ε', -, h3⟩ := hε
  apply alg_injective (L := L) U
  simpa only [mul_assoc, ← mul_pow, h3, one_pow, mul_one] using congrArg (· * ε' ^ k) h

/-- The power `ε^k` of a chart is given by a section of `L^{⊗k}`. -/
theorem exists_pow_section {U : X.Opens} {ε : LRing L U} (hε : IsChart L ε) (k : ℕ) :
    ∃ E : Γ(pow L k, U), incl k E = ε ^ k :=
  (hε.1.pow k).of_eq (by ring)

end IsChart

/-! ### The nonvanishing locus in a chart -/

/-- The tensor powers of an invertible sheaf are invertible. -/
instance isInvertibleModule_pow (k : ℤ) : IsInvertibleModule X (pow L k) :=
  (situation L).isInvertible_tensorPower k

/-- Over a chart `ε`, every section of `L^{⊗k}`, for `k ≥ 0`, is a multiple of the section given by
`ε^k`. -/
theorem IsChart.eq_smul {U : X.Opens} {ε : LRing L U} (hε : IsChart L ε) {k : ℕ}
    {E : Γ(pow L k, U)} (hE : incl k E = ε ^ k) (y : Γ(pow L k, U)) :
    ∃ g : Γ(X, U), y = g • E := by
  obtain ⟨g, hg⟩ := hε.exists_eq (k := k) ⟨y, rfl⟩
  refine ⟨g, incl_injective (L := L) k ?_⟩
  rw [incl_smul, hE, hg]

/-- Over a chart `ε`, the locus where the section `f ε^k` does not vanish is the basic open
of `f`. -/
theorem IsChart.nonvanishingLocusOn_eq {U : X.Opens} {ε : LRing L U} (hε : IsChart L ε) (k : ℕ)
    {y : Γ(pow L k, U)} {f : Γ(X, U)} (hy : incl k y = alg L U f * ε ^ k) :
    DCAG.NonvanishingLocusRestrict.nonvanishingLocusOn (pow L k) U y =
      (X.basicOpen f : Set X) := by
  obtain ⟨E, hE⟩ := hε.exists_pow_section k
  have hyE : y = f • E := incl_injective (L := L) k (by rw [incl_smul, hE, hy])
  ext p
  constructor
  · rintro ⟨hp, hnot⟩
    refine (Scheme.mem_basicOpen X f p hp).mpr ?_
    by_contra hunit
    apply hnot
    rw [hyE, DCAG.ModuleStalk.germ_smul]
    exact (DCAG.ModuleStalk.smul_mem_maximalSmul_iff _ _).mpr (Or.inl hunit)
  · intro hp
    have hpU : p ∈ U := X.basicOpen_le f hp
    refine ⟨hpU, ?_⟩
    have hgen : ∀ w : TopCat.Presheaf.stalk (C := Ab.{u}) (pow L k).presheaf p,
        ∃ r : X.presheaf.stalk p, w = r • ((pow L k).presheaf.germ U p hpU).hom E := by
      intro w
      obtain ⟨V, hVU, hpV, z, hz⟩ := TopCat.Presheaf.exists_le_germ_eq (pow L k).presheaf w hpU
      have hEV : incl k (pres hVU E) = (TwistedThickeningLift.res hVU ε) ^ k := by
        rw [← res_incl, hE, map_pow]
      obtain ⟨g, hg⟩ := (hε.res hVU).eq_smul hEV z
      refine ⟨(X.presheaf.germ V p hpV).hom g, ?_⟩
      rw [← hz, hg, DCAG.ModuleStalk.germ_smul]
      congr 1
      exact TopCat.Presheaf.germ_res_apply (pow L k).presheaf (homOfLE hVU) p hpV E
    have hE' := DCAG.SectionProduct.notMem_maximalSmul_of_generates (pow L k) p hgen
    rw [hyE, DCAG.ModuleStalk.germ_smul]
    exact fun hmem ↦ ((DCAG.ModuleStalk.smul_mem_maximalSmul_iff _ _).mp hmem).elim
      (· ((Scheme.mem_basicOpen X f p hpU).mp hp)) hE'

/-! ### Every point lies in an affine chart -/

/-- Let `t` be a section of the tensor product of `L` and `L^{⊗-1}` whose image in the functions is
a unit at `p`. Then there are sections `a` and `b` of `L` and `L^{⊗-1}` whose product is a unit at
`p`. -/
private theorem exists_isUnit_germ_mul_of_isUnit {V : X.Opens} {p : X} (hpV : p ∈ V)
    (t : (PresheafOfModules.tensorObj ((situation L).laurentAlgebra.piece 1).val
      ((situation L).laurentAlgebra.piece (-1)).val).obj (op V))
    (h : IsUnit ((X.presheaf.germ V p hpV).hom (PresheafOfModules.Hom.app
      ((situation L).laurentMulPresheaf 1 (-1)) (op V) t : Γ(X, V)))) :
    ∃ (a : Γ(pow L 1, V)) (b : Γ(pow L (-1), V)), IsUnit ((X.presheaf.germ V p hpV).hom
      (((situation L).laurentAlgebra.mul 1 (-1)).app (op V) a b : Γ(X, V))) := by
  let F : (PresheafOfModules.tensorObj ((situation L).laurentAlgebra.piece 1).val
      ((situation L).laurentAlgebra.piece (-1)).val).obj (op V) →+ X.presheaf.stalk p :=
    { toFun := fun t' ↦ (X.presheaf.germ V p hpV).hom (PresheafOfModules.Hom.app
        ((situation L).laurentMulPresheaf 1 (-1)) (op V) t' : Γ(X, V))
      map_zero' := by
        rw [map_zero]
        exact map_zero (X.presheaf.germ V p hpV).hom
      map_add' := fun x y ↦ by
        rw [map_add]
        exact map_add (X.presheaf.germ V p hpV).hom _ _ }
  change IsUnit (F t) at h
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact ⟨a, b, h⟩
  | add x y hx hy =>
    have h' : IsUnit (F x + F y) := by
      convert h using 1
      exact (F.map_add x y).symm
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h').elim hx hy

/-- Every point has a neighbourhood with sections `a` and `b` of `L` and `L^{⊗-1}` whose product is
a unit at the point. -/
private theorem exists_isUnit_germ_mul (p : X) :
    ∃ (V : X.Opens) (hpV : p ∈ V) (a : Γ(pow L 1, V)) (b : Γ(pow L (-1), V)),
      IsUnit ((X.presheaf.germ V p hpV).hom
        (((situation L).laurentAlgebra.mul 1 (-1)).app (op V) a b : Γ(X, V))) := by
  let D := situation L
  let μ := D.laurentMulPresheaf 1 (-1)
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map μ) := D.isLocallySurjective_laurentMulPresheaf 1 (-1)
  let s : ToType (((PresheafOfModules.toPresheaf _).obj (D.laurentAlgebra.piece (1 + -1)).val).obj
      (op ⊤)) := ((1 : Γ(X, ⊤)) : (D.laurentAlgebra.piece (1 + -1)).val.obj (op ⊤))
  obtain ⟨V, g, ⟨t, ht⟩, hpV⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    ((PresheafOfModules.toPresheaf _).map μ) s p trivial
  refine ⟨V, hpV, exists_isUnit_germ_mul_of_isUnit hpV t ?_⟩
  have h1 : (PresheafOfModules.Hom.app μ (op V) t : Γ(X, V)) = (1 : Γ(X, V)) :=
    ht.trans (map_one (X.presheaf.map g.op).hom)
  change IsUnit ((X.presheaf.germ V p hpV).hom (PresheafOfModules.Hom.app μ (op V) t : Γ(X, V)))
  rw [h1, map_one]
  exact isUnit_one

/-- Every point has an affine neighbourhood with a chart of `L`. -/
theorem exists_isAffineOpen_isChart (p : X) :
    ∃ U : X.Opens, p ∈ U ∧ IsAffineOpen U ∧ ∃ ε : LRing L U, IsChart L ε := by
  obtain ⟨V, hpV, a, b, hab⟩ := exists_isUnit_germ_mul (L := L) p
  let c : Γ(X, V) := (((situation L).laurentAlgebra.mul 1 (-1)).app (op V) a b : Γ(X, V))
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, hUc⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    ((Scheme.mem_basicOpen X c p hpV).mpr hab) (X.basicOpen c).isOpen
  have hUc' : U ≤ X.basicOpen c := hUc
  have hUV : U ≤ V := hUc'.trans (X.basicOpen_le c)
  have hcU : IsUnit ((X.presheaf.map (homOfLE hUV).op).hom c) := by
    have h4 : (X.presheaf.map (homOfLE hUV).op).hom c = (X.presheaf.map (homOfLE hUc').op).hom
        ((X.presheaf.map (homOfLE (X.basicOpen_le c)).op).hom c) :=
      congr($(X.presheaf.map_comp (homOfLE (X.basicOpen_le c)).op (homOfLE hUc').op).hom c)
    rw [h4]
    exact (X.toRingedSpace.isUnit_res_basicOpen c).map (X.presheaf.map (homOfLE hUc').op).hom
  obtain ⟨cu, hcu⟩ := hcU
  refine ⟨U, hpU, hU, TwistedThickeningLift.res hUV (incl 1 a), ⟨_, (res_incl hUV 1 a).symm⟩,
    alg L U (↑cu⁻¹ : Γ(X, U)) * TwistedThickeningLift.res hUV (incl (-1) b),
    ((IsHom.res hUV ⟨b, rfl⟩).alg_mul _), ?_⟩
  rw [mul_left_comm, ← map_mul, incl_mul]
  have h4 : incl (L := L) (W := V) (1 + -1)
      (((situation L).laurentAlgebra.mul 1 (-1)).app (op V) a b) =
      alg L V c := incl_zero_eq_alg (L := L) c
  rw [h4, res_alg]
  change alg L U (↑cu⁻¹ : Γ(X, U)) * alg L U ((X.presheaf.map (homOfLE hUV).op).hom c) = 1
  rw [← map_mul, ← hcu, Units.inv_mul, map_one]

end DCAG.TwistedThickeningLift

end

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AdjoinEvenVariables
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.EvenVariablePages
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.OddVariableSequence

/-!
# Adjoining a variable which kills a cycle

Let $A$ be a strictly graded-commutative differential graded algebra and $z$ a cycle of degree
$d\ge0$, with class $w$ in $H(A)$.  The algebra $A\langle x \mid \partial x = z\rangle$ has a
variable $x$ of degree $d+1$, which is an exterior variable if $d$ is even and a divided power
variable if $d$ is odd.  No divided powers on $A$ are needed.

The class $w$ is regular on $H(A)$ if its annihilator is zero for $d$ even, and $wH(A)$ for $d$ odd
([Avr98, Example 6.1.2]).  This is the case if and only if $H(A) \to H(A\langle x\rangle)$ is
surjective, and then the kernel is $wH(A)$: the case of one variable of
[Avr98, Proposition 6.1.7].

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.HomogeneousCycle`: a cycle with its degree.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.Under`: a differential graded algebra with a
  morphism from $A$.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.adjoinCycle`:
  $A\langle x \mid \partial x = z\rangle$.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.IsRegularClass`: the class of a cycle is regular
  on $H(A)$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `homologyMap_adjoinCycle_surjective`, `ker_homologyMap_adjoinCycle`: the map
  $H(A) \to H(A\langle x\rangle)$ for a regular class.
* `isRegularClass_of_surjective`: the converse.
* `ker_homologyMap_adjoinCycle_le`: the kernel of $H_n(A) \to H_n(A\langle x\rangle)$ for an
  algebra $A$ over $B$, if the classes of smaller degree come from $H(B)$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §6.1.

## Tags

Tate resolution, divided power variable, exterior variable, regular sequence
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

open EvenVariableAlgebra

namespace StrictCommDGAlgebra

variable {R : Type u} [CommRing R]

/-- The homology $H_n(A)$.  An abbreviation, so that the module structure of a quotient applies. -/
abbrev homology (A : StrictCommDGAlgebra.{u, v} R) (n : ℕ) : Type v :=
  gradeHomology A.grade A.differential n

/-- A homogeneous cycle, of any degree. -/
structure HomogeneousCycle (A : StrictCommDGAlgebra.{u, v} R) where
  /-- The degree. -/
  degree : ℕ
  /-- The element of the algebra. -/
  val : A.carrier
  /-- The element has the given degree. -/
  mem_grade : val ∈ A.grade degree
  /-- The element is a cycle. -/
  differential_eq_zero : A.differential val = 0

/-! ### Algebras over a differential graded algebra -/

/-- A strictly graded-commutative differential graded algebra with a morphism from `A`. -/
structure Under (A : StrictCommDGAlgebra.{u, v} R) where
  /-- The algebra. -/
  algebra : StrictCommDGAlgebra.{u, v} R
  /-- The structure morphism. -/
  hom : A.carrier →ₐ[R] algebra.carrier
  /-- The structure morphism preserves the degrees. -/
  map_grade {n : ℕ} {a : A.carrier} (ha : a ∈ A.grade n) : hom a ∈ algebra.grade n
  /-- The structure morphism commutes with the differentials. -/
  comm (a : A.carrier) : algebra.differential (hom a) = hom (A.differential a)

namespace Under

variable {A : StrictCommDGAlgebra.{u, v} R}

/-- The algebra `A` over itself. -/
@[simps]
def refl (A : StrictCommDGAlgebra.{u, v} R) : A.Under where
  algebra := A
  hom := AlgHom.id R A.carrier
  map_grade ha := ha
  comm _ := rfl

/-- An algebra over an algebra over `A` is an algebra over `A`. -/
@[simps]
def comp (C : A.Under) (D : C.algebra.Under) : A.Under where
  algebra := D.algebra
  hom := D.hom.comp C.hom
  map_grade ha := D.map_grade (C.map_grade ha)
  comm a := (D.comm _).trans (congrArg D.hom (C.comm a))

/-- The image of a homogeneous cycle. -/
@[simps]
def mapCycle (C : A.Under) (z : A.HomogeneousCycle) : C.algebra.HomogeneousCycle where
  degree := z.degree
  val := C.hom z.val
  mem_grade := C.map_grade z.mem_grade
  differential_eq_zero := by rw [C.comm, z.differential_eq_zero, map_zero]

/-- The map $H_n(A) \to H_n(C)$ induced by the structure morphism of an algebra `C` over `A`. -/
def homologyMap (C : A.Under) (n : ℕ) : A.homology n →ₗ[R] C.algebra.homology n :=
  gradeHomologyMap A.grade A.differential C.algebra.grade C.algebra.differential C.hom.toLinearMap
    n n (fun _ hx _ ↦ C.map_grade hx) (fun x _ hdx ↦ (C.comm x).trans (by rw [hdx, map_zero]))
    fun y hy ↦ ⟨C.hom y, C.map_grade hy, C.comm y⟩

/-- The map on homology sends the class of a cycle to the class of its image. -/
theorem homologyMap_mk (C : A.Under) {n : ℕ} (x : gradeCycles A.grade A.differential n)
    (y : gradeCycles C.algebra.grade C.algebra.differential n)
    (hy : ((y : C.algebra.grade n) : C.algebra.carrier) = C.hom ((x : A.grade n) : A.carrier)) :
    C.homologyMap n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
  gradeHomologyMap_mk_eq _ _ _ _ _ _ _ _ _ _ x y hy

/-- The map on homology induced by the algebra `A` over itself is the identity. -/
@[simp]
theorem homologyMap_refl (n : ℕ) : (refl A).homologyMap n = LinearMap.id :=
  LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl

/-- For an algebra `C` over `A` and an algebra `D` over `C`, the map $H_n(A)\to H_n(D)$ is the
composite $H_n(A)\to H_n(C)\to H_n(D)$. -/
theorem homologyMap_comp (C : A.Under) (D : C.algebra.Under) (n : ℕ) :
    (C.comp D).homologyMap n = D.homologyMap n ∘ₗ C.homologyMap n :=
  LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl

/-- The map on homology commutes with the multiplication by the class of a cycle. -/
theorem homologyMap_mulLeft (C : A.Under) (z : A.HomogeneousCycle) (n : ℕ) (x : A.homology n) :
    C.homologyMap (z.degree + n) (gradeHomologyMulLeft A.grade A.differential z.val z.mem_grade
        z.differential_eq_zero n x) =
      gradeHomologyMulLeft C.algebra.grade C.algebra.differential (C.mapCycle z).val
        (C.mapCycle z).mem_grade (C.mapCycle z).differential_eq_zero n (C.homologyMap n x) :=
  Submodule.Quotient.induction_on _ x fun _ ↦
    congrArg Submodule.Quotient.mk (gradeCycles.ext (map_mul C.hom _ _))

end Under

variable (A : StrictCommDGAlgebra.{u, v} R) (z : A.HomogeneousCycle)

/-! ### Adjoining one variable -/

/-- For a cycle `z` of even degree, $A\langle x \mid \partial x = z\rangle$ is a differential graded
algebra. -/
theorem isDifferentialGradedAlgebra_adjoinExteriorVariable (h : Even z.degree) :
    IsDifferentialGradedAlgebra (OddVariableExtension.grade A.grade (z.degree + 1))
      (oddExtensionDifferential A.grade A.differential (z.degree + 1) z.val) :=
  oddExtensionDifferential_isDGA A.grade A.differential (z.degree + 1) z.degree.succ_pos h.add_one
    z.val z.mem_grade z.differential_eq_zero

/-- The algebra $A\langle x \mid \partial x = z\rangle$, for a cycle `z` of even degree $d$: the
variable `x` is an exterior variable, of degree $d+1$ ([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinExteriorVariable (h : Even z.degree) : A.Under where
  algebra :=
    { carrier := OddVariableExtension A.grade (z.degree + 1)
      grade := OddVariableExtension.grade A.grade (z.degree + 1)
      strict :=
        haveI : Fact (Odd (z.degree + 1)) := ⟨h.add_one⟩
        inferInstance
      differential := oddExtensionDifferential A.grade A.differential (z.degree + 1) z.val
      dga := A.isDifferentialGradedAlgebra_adjoinExteriorVariable z h }
  hom := OddVariableExtension.inclusionAlgHom A.grade (z.degree + 1)
  map_grade ha := OddVariableExtension.inclusion_mem_grade A.grade (z.degree + 1) _ ha
  comm a := oddExtensionDifferential_inclusion A.grade A.differential (z.degree + 1) z.val a

/-- The algebra $A\langle x \mid \partial x = z\rangle$, for a cycle `z` of odd degree $d$: the
variable `x` is a divided power variable, of degree $d+1$ ([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinDividedPowerVariable (h : Odd z.degree) : A.Under where
  algebra := A.adjoinEvenVariable z.degree h
    ⟨z.val, mem_cycles_iff.2 ⟨z.mem_grade, z.differential_eq_zero⟩⟩
  hom := A.adjoinEvenVariableHom z.degree h _
  map_grade ha := A.adjoinEvenVariableHom_mem_grade z.degree h _ ha
  comm a := A.differential_adjoinEvenVariableHom z.degree h _ a

/-- The algebra $A\langle x \mid \partial x = z\rangle$ over `A`, for a homogeneous cycle `z`
([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinCycle : A.Under :=
  if h : Even z.degree then A.adjoinExteriorVariable z h
  else A.adjoinDividedPowerVariable z (Nat.not_even_iff_odd.1 h)

variable {A z} in
/-- If the cycle `z` has even degree, $A\langle x\mid\partial x=z\rangle$ is the algebra with an
exterior variable `x`. -/
theorem adjoinCycle_of_even (h : Even z.degree) :
    A.adjoinCycle z = A.adjoinExteriorVariable z h :=
  dite_eq_left h

variable {A z} in
/-- If the cycle `z` has odd degree, $A\langle x\mid\partial x=z\rangle$ is the algebra with a
divided power variable `x`. -/
theorem adjoinCycle_of_odd (h : Odd z.degree) :
    A.adjoinCycle z = A.adjoinDividedPowerVariable z h :=
  dite_eq_right (Nat.not_even_iff_odd.2 h)

/-! ### Regular classes -/

/-- The submodule $wH_{n-d}(A)$ of $H_n(A)$, for the class `w` of `z`. -/
abbrev classRange (n : ℕ) : Submodule R (A.homology n) :=
  mulClassRange A.grade A.differential z.val n

/-- The annihilator of the class `w` of `z` in $H_n(A)$. -/
def classAnnihilator (n : ℕ) : Submodule R (A.homology n) :=
  mulClassAnnihilator A.grade A.differential z.val z.mem_grade z.differential_eq_zero n

variable {A z} in
/-- A class `x` of $H_n(A)$ lies in the annihilator of the class `w` of `z` if and only if
$wx=0$. -/
theorem mem_classAnnihilator_iff {n : ℕ} {x : A.homology n} :
    x ∈ A.classAnnihilator z n ↔ gradeHomologyMulLeft A.grade A.differential z.val z.mem_grade
      z.differential_eq_zero n x = 0 :=
  LinearMap.mem_ker

/-- The class `w` of `z` is regular on $H(A)$ ([Avr98, Example 6.1.2]): the annihilator of `w` is
zero if `w` has even degree, and $wH(A)$ if `w` has odd degree. That $wH(A)\ne H(A)$ is not part of
the property. -/
def IsRegularClass : Prop :=
  ∀ n, A.classAnnihilator z n ≤ if Even z.degree then ⊥ else A.classRange z n

variable {A z}

/-- If the cycle `z` has even degree, its class is regular on $H(A)$ if and only if its annihilator
is zero in every degree. -/
theorem isRegularClass_iff_of_even (h : Even z.degree) :
    A.IsRegularClass z ↔ ∀ n, A.classAnnihilator z n = ⊥ := by
  simp [IsRegularClass, h]

/-- If the cycle `z` has odd degree, its class `w` is regular on $H(A)$ if and only if the
annihilator of `w` is contained in $wH(A)$ in every degree. -/
theorem isRegularClass_iff_of_odd (h : Odd z.degree) :
    A.IsRegularClass z ↔ ∀ n, A.classAnnihilator z n ≤ A.classRange z n := by
  simp [IsRegularClass, Nat.not_even_iff_odd.2 h]

/-- If `z` is a boundary, its class annihilates the homology. -/
theorem classRange_eq_bot_of_mem_range (h : z.val ∈ LinearMap.range A.differential) (n : ℕ) :
    A.classRange z n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hb, -, c, hc, hx⟩ := (mk_mem_mulClassRange_iff x).1 hx
  refine (gradeHomology_mk_eq_zero_iff A.grade A.differential x).2
    (mem_homogeneousBoundaries_iff.1 (mem_homogeneousBoundaries_of_mem_range
      (gradeCycles.coe_mem x) ?_))
  rw [← hx]
  exact add_mem (IsDifferentialGradedAlgebra.mul_mem_range_of_mem_range A.grade h hb) ⟨c, rfl⟩

/-! ### Homology -/

/-- For a cycle `z` of even degree, the kernel of $H_n(A) \to H_n(A\langle x\rangle)$ is
$wH_{n-d}(A)$ ([Avr98, Remark 6.1.5]). -/
theorem ker_homologyMap_adjoinCycle_of_even (h : Even z.degree) (n : ℕ) :
    LinearMap.ker ((A.adjoinCycle z).homologyMap n) = A.classRange z n := by
  rw [adjoinCycle_of_even h]
  have := A.isDifferentialGradedAlgebra_adjoinExteriorVariable z h
  rcases lt_or_ge n z.degree with hn | hn
  · rw [classRange, mulClassRange_eq_bot _ _ z.mem_grade hn, LinearMap.ker_eq_bot]
    exact OddVariableExtension.homologyMap_injective_of_lt A.grade A.differential z.degree
      (oddExtensionDifferential A.grade A.differential (z.degree + 1) z.val)
      (oddExtensionDifferential_inclusion A.grade A.differential (z.degree + 1) z.val) hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [classRange, mulClassRange_add _ _ z.mem_grade z.differential_eq_zero]
    exact (OddVariableExtension.range_gradeHomologyMulLeft_eq_ker_homologyMap A.grade
      A.differential z.degree
      (oddExtensionDifferential A.grade A.differential (z.degree + 1) z.val)
      (oddExtensionDifferential_inclusion A.grade A.differential (z.degree + 1) z.val) z.val
      z.mem_grade z.differential_eq_zero
      (oddExtensionDifferential_generator A.grade A.differential (z.degree + 1) z.val) k).symm

/-- The class of `z` is zero in $H(A\langle x\rangle)$: the submodule $wH_{n-d}(A)$ is contained in
the kernel of $H_n(A) \to H_n(A\langle x\rangle)$. -/
theorem classRange_le_ker_homologyMap_adjoinCycle (n : ℕ) :
    A.classRange z n ≤ LinearMap.ker ((A.adjoinCycle z).homologyMap n) := by
  rcases Nat.even_or_odd z.degree with h | h
  · exact (ker_homologyMap_adjoinCycle_of_even h n).ge
  · rw [adjoinCycle_of_odd h]
    exact mulClassRange_le_ker_homologyMap A.grade A.differential z.mem_grade
      z.differential_eq_zero h n

/-- For a cycle `z` of odd degree with regular class `w`, the kernel of
$H_n(A) \to H_n(A\langle x\rangle)$ is $wH_{n-d}(A)$ ([Avr98, Remark 6.1.6]). -/
theorem ker_homologyMap_adjoinCycle_of_odd (h : Odd z.degree) (hz : A.IsRegularClass z) (n : ℕ) :
    LinearMap.ker ((A.adjoinCycle z).homologyMap n) = A.classRange z n := by
  rw [adjoinCycle_of_odd h]
  exact EvenVariableAlgebra.ker_homologyMap_eq_mulClassRange A.grade A.differential z.mem_grade
    z.differential_eq_zero h (s := n) (fun m _ ↦ (isRegularClass_iff_of_odd h).1 hz m) (by lia)

/-- If the class `w` of `z` is regular, the kernel of $H_n(A) \to H_n(A\langle x\rangle)$ is
$wH_{n-d}(A)$. -/
theorem ker_homologyMap_adjoinCycle (hz : A.IsRegularClass z) (n : ℕ) :
    LinearMap.ker ((A.adjoinCycle z).homologyMap n) = A.classRange z n :=
  (Nat.even_or_odd z.degree).elim (fun h ↦ ker_homologyMap_adjoinCycle_of_even h n)
    fun h ↦ ker_homologyMap_adjoinCycle_of_odd h hz n

/-- If the class of `z` is regular, the map $H_n(A) \to H_n(A\langle x\rangle)$ is surjective. -/
theorem homologyMap_adjoinCycle_surjective (hz : A.IsRegularClass z) (n : ℕ) :
    Function.Surjective ((A.adjoinCycle z).homologyMap n) := by
  rcases Nat.even_or_odd z.degree with h | h
  · rw [adjoinCycle_of_even h]
    have := A.isDifferentialGradedAlgebra_adjoinExteriorVariable z h
    exact OddVariableExtension.homologyMap_surjective_of_gradeHomologyMulLeft_injective A.grade
      A.differential z.degree
      (oddExtensionDifferential A.grade A.differential (z.degree + 1) z.val)
      (oddExtensionDifferential_inclusion A.grade A.differential (z.degree + 1) z.val) z.val
      z.mem_grade z.differential_eq_zero
      (oddExtensionDifferential_generator A.grade A.differential (z.degree + 1) z.val)
      (fun m ↦ LinearMap.ker_eq_bot.1 ((isRegularClass_iff_of_even h).1 hz m)) n
  · rw [adjoinCycle_of_odd h]
    exact EvenVariableAlgebra.homologyMap_surjective_of_le_add A.grade A.differential z.mem_grade
      z.differential_eq_zero h (s := n) (fun m _ ↦ (isRegularClass_iff_of_odd h).1 hz m) (by lia)

/-- If $H(A) \to H(A\langle x\rangle)$ is surjective, the class of `z` is regular. -/
theorem isRegularClass_of_surjective
    (hs : ∀ n, Function.Surjective ((A.adjoinCycle z).homologyMap n)) : A.IsRegularClass z := by
  rcases Nat.even_or_odd z.degree with h | h
  · rw [adjoinCycle_of_even h] at hs
    have := A.isDifferentialGradedAlgebra_adjoinExteriorVariable z h
    refine (isRegularClass_iff_of_even h).2 fun n ↦ ?_
    rw [classAnnihilator, mulClassAnnihilator,
      ← OddVariableExtension.range_homologyCoeff_eq_ker_gradeHomologyMulLeft A.grade
        A.differential z.degree
        (oddExtensionDifferential A.grade A.differential (z.degree + 1) z.val)
        (oddExtensionDifferential_inclusion A.grade A.differential (z.degree + 1) z.val) z.val
        z.mem_grade z.differential_eq_zero
        (oddExtensionDifferential_generator A.grade A.differential (z.degree + 1) z.val) n,
      LinearMap.range_eq_bot, ← LinearMap.ker_eq_top,
      ← OddVariableExtension.range_homologyMap_eq_ker_homologyCoeff]
    exact LinearMap.range_eq_top.2 (hs _)
  · rw [adjoinCycle_of_odd h] at hs
    refine (isRegularClass_iff_of_odd h).2 fun n ↦ ?_
    induction n using Nat.strong_induction_on with
    | _ s ih =>
      have hn : z.degree + 1 + s ≤ 2 * z.degree + s := by have := h.pos; lia
      have hker := ker_homologyLeadingClass A.grade A.differential z.mem_grade
        z.differential_eq_zero h s ih hn rfl
      intro x hx
      obtain ⟨y, hy⟩ := homologyLeadingClass_surjective A.grade A.differential z.mem_grade
        z.differential_eq_zero h s ih hn rfl (Submodule.Quotient.mk ⟨x, hx⟩)
      have hy0 := LinearMap.mem_ker.1 (hker.ge (LinearMap.mem_range.2 (hs _ y)))
      exact (Submodule.Quotient.mk_eq_zero
        ((A.classRange z s).submoduleOf (A.classAnnihilator z s))).1 (hy.symm.trans hy0)

/-- Let `A` be an algebra over `B` and `z` a cycle of `B` of positive degree. If the classes of
degree less than `n` of `A` and of $A\langle x \mid \partial x = z\rangle$ come from $H(B)$, then
the kernel of $H_n(A) \to H_n(A\langle x\rangle)$ is contained in the image of $H_n(B)$. -/
theorem ker_homologyMap_adjoinCycle_le {B : StrictCommDGAlgebra.{u, v} R} (C : B.Under)
    (z : B.HomogeneousCycle) (hz : 0 < z.degree) {n : ℕ}
    (hC : ∀ m < n, Function.Surjective (C.homologyMap m))
    (hCz : ∀ m < n, Function.Surjective
      ((C.comp (C.algebra.adjoinCycle (C.mapCycle z))).homologyMap m)) :
    LinearMap.ker ((C.algebra.adjoinCycle (C.mapCycle z)).homologyMap n) ≤
      LinearMap.range (C.homologyMap n) := by
  rcases Nat.even_or_odd z.degree with h | h
  · rw [ker_homologyMap_adjoinCycle_of_even (z := C.mapCycle z) h]
    rcases lt_or_ge n z.degree with hn | hn
    · rw [classRange, mulClassRange_eq_bot _ _ (C.mapCycle z).mem_grade hn]
      exact bot_le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have := mulClassRange_add _ _ (C.mapCycle z).mem_grade (C.mapCycle z).differential_eq_zero k
      refine this.le.trans ?_
      rintro _ ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := hC k (by lia) y
      exact ⟨_, C.homologyMap_mulLeft z k b⟩
  · rw [adjoinCycle_of_odd (z := C.mapCycle z) h] at hCz ⊢
    rcases lt_or_ge n z.degree with hn | hn
    · exact (LinearMap.ker_eq_bot.2 (EvenVariableAlgebra.homologyMap_injective_of_lt
        C.algebra.grade C.algebra.differential z.degree _ (C.mapCycle z).mem_grade
        (C.mapCycle z).differential_eq_zero h hn)).le.trans bot_le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      refine (range_homologyConnecting_eq_ker_homologyMap C.algebra.grade C.algebra.differential
        z.degree _ (C.mapCycle z).mem_grade (C.mapCycle z).differential_eq_zero h k).ge.trans ?_
      rintro _ ⟨e, rfl⟩
      obtain ⟨b, rfl⟩ := hCz k (by lia) e
      rw [Under.homologyMap_comp]
      refine ⟨_, (C.homologyMap_mulLeft z k b).trans ?_⟩
      exact (homologyConnecting_homologyMap C.algebra.grade C.algebra.differential z.degree _
        (C.mapCycle z).mem_grade (C.mapCycle z).differential_eq_zero h k (C.homologyMap k b)).symm

end StrictCommDGAlgebra

end DividedPowers.TateResolution

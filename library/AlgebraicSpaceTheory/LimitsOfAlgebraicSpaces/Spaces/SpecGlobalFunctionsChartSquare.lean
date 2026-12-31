/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpecGlobalFunctionsChartSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpecOfGlobalFunctions
import SchemeTheory.MoreOnFlatness.QuotientBaseChange

/-!
# The coordinate square of an étale chart over the spectrum of the global functions

Let `X` be an algebraic space over `S` with ring of global functions `A`, let `V` be an étale chart
of `X`, and let `h₁, …, hₙ` be functions on `V` that satisfy the relations of
`C = A[x₁, …, xₙ]/(g₁, …, gₙ)`.  Then `V ⟶ X ⟶ Spec A` is the composite of the morphism
`V ⟶ Spec C`, `x_k ↦ h_k`, and `Spec C ⟶ Spec A`.

## Main definitions

* `AlgebraicGeometry.Space.presentationAlgebra`, `AlgebraicGeometry.Space.presentationStructureHom`:
  the algebra `A[x]/(g)` and the homomorphism of `A` into it.
* `AlgebraicGeometry.Space.coordinateHom`: the homomorphism out of `A[x]/(g)` given by elements that
  satisfy the relations.
* `AlgebraicGeometry.Space.globalFunctionsModel`: the ring of global functions in the universe `u`.
* `AlgebraicGeometry.Space.schemePointsMap`: a morphism of schemes on the functors of points.

## Main results

* `AlgebraicGeometry.Space.isPushout_presentationAlgebra_baseChange`: a presentation and its base
  change form a pushout of commutative rings.
* `AlgebraicGeometry.Space.commSq_chart_specOfGlobalFunctions`: the square commutes.

## References

* [Stacks Project, Tag 084U](https://stacks.math.columbia.edu/tag/084U)
* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 05Z1](https://stacks.math.columbia.edu/tag/05Z1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### A presentation over a ring -/

section Presentation

variable {A : Type u} [CommRing A] {n : ℕ}

/-- The algebra `A[x₁, …, xₙ]/(g₁, …, gₙ)` of a family of polynomials. -/
abbrev presentationAlgebra (g : Fin n → MvPolynomial (Fin n) A) : Type u :=
  MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range g)

/-- The structure homomorphism of `A` into a presentation over it. -/
def presentationStructureHom (g : Fin n → MvPolynomial (Fin n) A) :
    A →+* presentationAlgebra g :=
  (Ideal.Quotient.mk (Ideal.span (Set.range g))).comp MvPolynomial.C

/-- The ideal cut out by a finite family of polynomials is finitely generated. -/
theorem fg_span_range (g : Fin n → MvPolynomial (Fin n) A) :
    (Ideal.span (Set.range g)).FG :=
  ⟨(Set.finite_range g).toFinset, by simp⟩

/-- A presentation by finitely many polynomials in finitely many variables is of finite
presentation. -/
theorem finitePresentation_presentationStructureHom (g : Fin n → MvPolynomial (Fin n) A) :
    RingHom.FinitePresentation (presentationStructureHom g) :=
  RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.quotient (fg_span_range g))

variable {R : Type u} [CommRing R] (g : Fin n → MvPolynomial (Fin n) A) (ψ : A →+* R)
  (h : Fin n → R) (hrel : ∀ l, MvPolynomial.eval₂ ψ h (g l) = 0)

include hrel

/-- The homomorphism out of a presentation determined by a family of elements killing the
relations. -/
def coordinateHom : presentationAlgebra g →+* R :=
  Ideal.Quotient.lift (Ideal.span (Set.range g)) (MvPolynomial.eval₂Hom ψ h) (by
    have hle : Ideal.span (Set.range g) ≤ RingHom.ker (MvPolynomial.eval₂Hom ψ h) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨l, rfl⟩
      exact RingHom.mem_ker.mpr (hrel l)
    exact fun a ha ↦ RingHom.mem_ker.1 (hle ha))

/-- The homomorphism out of a presentation carries the class of the variable `x_k` to the
prescribed element `h k`. -/
theorem coordinateHom_mk_X (k : Fin n) :
    coordinateHom g ψ h hrel (Ideal.Quotient.mk (Ideal.span (Set.range g)) (MvPolynomial.X k))
      = h k := by
  change MvPolynomial.eval₂Hom ψ h (MvPolynomial.X k) = h k
  simp

/-- The homomorphism out of a presentation restricts along the structure homomorphism to the
given homomorphism. -/
theorem coordinateHom_comp_presentationStructureHom :
    (coordinateHom g ψ h hrel).comp (presentationStructureHom g) = ψ := by
  ext a
  change MvPolynomial.eval₂Hom ψ h (MvPolynomial.C a) = ψ a
  simp

end Presentation

/-! ### The presentation square and its base change -/

section PresentationPushout

variable {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A) {m : ℕ}
  (g : Fin m → MvPolynomial (Fin m) R)

/-- For a ring homomorphism `φ : R →+* A` and polynomials `g₁, …, g_m` over `R`, the square

```
R                  ⟶ R[x₁, …, x_m]/(g)
↓                           ↓
A                  ⟶ A[x₁, …, x_m]/(φ(g))
```

is a pushout of commutative rings. -/
theorem isPushout_presentationAlgebra_baseChange
    (hbc : Ideal.span (Set.range g) ≤
      Ideal.comap (MvPolynomial.map φ)
        (Ideal.span (Set.range fun k ↦ MvPolynomial.map φ (g k)))) :
    IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (presentationStructureHom g))
      (CommRingCat.ofHom (presentationStructureHom fun k ↦ MvPolynomial.map φ (g k)))
      (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range fun k ↦ MvPolynomial.map φ (g k)))
        (MvPolynomial.map φ) hbc)) := by
  have hI : Ideal.span (Set.range fun k ↦ MvPolynomial.map φ (g k)) =
      (Ideal.span (Set.range g)).map (MvPolynomial.map φ) := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun s ↦ Ideal.span (Set.range s)) (funext fun _ ↦ Function.comp_apply.symm)
  let := φ.toAlgebra
  let : Algebra (MvPolynomial (Fin m) R) (MvPolynomial (Fin m) A) :=
    MvPolynomial.algebraMvPolynomial
  have h₁ : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom MvPolynomial.C)
      (CommRingCat.ofHom MvPolynomial.C) (CommRingCat.ofHom (MvPolynomial.map φ)) :=
    CommRingCat.isPushout_of_isPushout R A (MvPolynomial (Fin m) R) (MvPolynomial (Fin m) A)
  have h₂ : ∀ (J : Ideal (MvPolynomial (Fin m) A))
      (_ : J = (Ideal.span (Set.range g)).map (MvPolynomial.map φ))
      (h : Ideal.span (Set.range g) ≤ J.comap (MvPolynomial.map φ)),
      IsPushout (CommRingCat.ofHom (MvPolynomial.map φ)) (CommRingCat.ofHom (Ideal.Quotient.mk _))
        (CommRingCat.ofHom (Ideal.Quotient.mk J))
        (CommRingCat.ofHom (Ideal.quotientMap J _ h)) := by
    rintro _ rfl _
    exact DCAG.Flatness.isPushout_quotient (CommRingCat.ofHom (MvPolynomial.map φ)) _
  exact h₁.paste_vert (h₂ _ hI hbc)

end PresentationPushout

/-! ### A `u`-model of the ring of global functions -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A `u`-model of the ring of global functions of an algebraic space over `S`: the `Shrink` of
that `u`-small ring. -/
def globalFunctionsModel (X : AlgebraicSpaces B S hS) : Type u :=
  Shrink.{u} (globalFunctions B S hS X.1)

/-- The commutative ring structure on the `u`-model of the ring of global functions. -/
noncomputable instance (X : AlgebraicSpaces B S hS) :
    CommRing (globalFunctionsModel B S hS X) :=
  inferInstanceAs (CommRing (Shrink.{u} (globalFunctions B S hS X.1)))

/-- The identification of the `u`-model with the ring of global functions. -/
def globalFunctionsModelEquiv (X : AlgebraicSpaces B S hS) :
    globalFunctionsModel B S hS X ≃+* globalFunctions B S hS X.1 :=
  Shrink.ringEquiv _

/-! ### Functors of points of a morphism of schemes -/

/-- A morphism of schemes, read on the functors of points over the big fppf site of `S`. -/
abbrev schemePointsMap {T T' : Scheme.{u}} (f : T ⟶ T') :
    schemePoints B S hS T ⟶ schemePoints B S hS T' :=
  Functor.whiskerLeft (BigFppfOver.toScheme B S hS).op (yoneda.map f)

/-- A scheme-valued point of the functor of points, pushed along a morphism of schemes, is the
composite of the point with that morphism. -/
theorem yonedaEquiv_comp_schemePointsMap {U : BigFppfOver B S hS} {T T' : Scheme.{u}}
    (x : yoneda.obj U ⟶ schemePoints B S hS T) (f : T ⟶ T') :
    yonedaEquiv (x ≫ schemePointsMap B S hS f) = yonedaEquiv x ≫ f := by
  exact yonedaEquiv_comp x _

/-! ### The chart square over the spectrum of global functions -/

/-- Let `A` be the ring of global functions of an algebraic space `X` over `S`, `V` an étale chart
of `X`, `g₁, …, gₙ` polynomials in `n` variables over `A` and `h₁, …, hₙ` functions on `V` with
`g_l(h) = 0`.  Then `V ⟶ X ⟶ Spec A` is the composite of the morphism `V ⟶ Spec A[x]/(g)` given by
`h` and the structure morphism.  By `hp`, the morphism `p` is the canonical one. -/
@[stacks 084U]
theorem commSq_chart_specOfGlobalFunctions (X : AlgebraicSpaces B S hS)
    (V : SmallEtale B S hS X.1) (A : Type u) [CommRing A]
    (e : A ≃+* globalFunctions B S hS X.1) {n : ℕ} (g : Fin n → MvPolynomial (Fin n) A)
    (h : Fin n → Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤))
    (hrel : ∀ l, MvPolynomial.eval₂
      ((globalFunctionsChartRestriction B S hS X V).comp e.toRingHom) h (g l) = 0)
    (p : X.1 ⟶ schemePoints B S hS (Spec (CommRingCat.of A)))
    (hp : yonedaEquiv (V.1.hom ≫ p) =
      specMapOfGlobalHom A ((globalFunctionsChartRestriction B S hS X V).comp e.toRingHom)) :
    V.1.hom ≫ p =
      yonedaEquiv.symm (specMapOfGlobalHom (presentationAlgebra g)
          (coordinateHom g ((globalFunctionsChartRestriction B S hS X V).comp e.toRingHom)
            h hrel)) ≫
        schemePointsMap B S hS
          (Spec.map (CommRingCat.ofHom (presentationStructureHom g))) := by
  apply yonedaEquiv.injective
  rw [hp, yonedaEquiv_comp_schemePointsMap, Equiv.apply_symm_apply, specMapOfGlobalHom,
    specMapOfGlobalHom, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    coordinateHom_comp_presentationStructureHom g _ h hrel]

end AlgebraicGeometry.Space

end

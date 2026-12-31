/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionBaseChangeTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AlgebraTransportFunctorial
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChangeCompAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleChartGlue
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionAlgebraTransport
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor

/-!
# The functor of quadruples: base change and transport

Let `g : S' ⟶ S` be a morphism of schemes and `𝒜` a graded algebra on `S`. A quadruple for `g^*𝒜`
over `T ⟶ S'` gives one for `𝒜` over the composite `T ⟶ S`. This is compatible with the transport
along homomorphisms of graded algebras and with composition of morphisms.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.algebraTransport_algebraTransport`: the transport
  along a composite.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.baseChangeUp_algebraTransport`: the compatibility
  with transport.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.baseChangeUp_baseChangeUp`: the compatibility with
  composition.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.baseChangeUp_injective`: injectivity over a fixed
  morphism `T ⟶ S'`.

## References

* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 085C](https://stacks.math.columbia.edu/tag/085C)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### Quadruples -/

namespace Quadruple

variable {S S' T W : Scheme.{u}}
  {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- Let `Φ : 𝒜 ⟶ ℬ` be a unital homomorphism. The quadruple for `𝒜` that corresponds to the
transport along `g^*Φ` of a quadruple for `g^*ℬ` is the transport along `Φ` of the corresponding
quadruple for `ℬ`. -/
theorem baseChangeUp_algebraTransport (g : S' ⟶ S) (f' : T ⟶ S')
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (h : ∀ n : ℤ, IsIso (Φ.app n))
    (P : Quadruple f' (baseAlgebra g B) d) :
    (algebraTransport (baseAlgebraMapHom g Φ) (fun n ↦ haveI := h n; inferInstance)
        P).baseChangeUp g f' A d =
      algebraTransport Φ h (P.baseChangeUp g f' B d) :=
  Quadruple.ext rfl fun i ↦ heq_of_eq (by
    change compComparison f' g (A.piece (i * d)) ≫
        ((pullbackFunctor (ringedSpaceHom f')).map
          ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app (i * d))) ≫ P.twisting.app i) =
      (pullbackFunctor (ringedSpaceHom (f' ≫ g))).map (Φ.app (i * d)) ≫
        (compComparison f' g (B.piece (i * d)) ≫ P.twisting.app i)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z ↦ z ≫ P.twisting.app i)
        (compComparison_naturality f' g (Φ.app (i * d)))).trans (Category.assoc _ _ _)))

/-- Let `g ∘ q = π`. The quadruple for `𝒜` that corresponds to a quadruple for `π^*𝒜` is the one
obtained in two steps, along `q` and along `g`, under `q^*(g^*𝒜) ≅ π^*𝒜`. -/
theorem baseChangeUp_baseChangeUp (q : S' ⟶ T) (g : T ⟶ S) (π : S' ⟶ S) (hπ : q ≫ g = π)
    (f' : W ⟶ S') (P : Quadruple f' (baseAlgebra π A) d) :
    HEq (((algebraTransport (baseAlgebraCompHomOf A q g π hπ) (fun _ ↦ inferInstance)
        P).baseChangeUp q f' (baseAlgebra g A) d).baseChangeUp g (f' ≫ q) A d)
      (P.baseChangeUp π f' A d) := by
  subst hπ
  refine heq_of_eq (Quadruple.ext rfl fun i ↦ heq_of_eq ?_)
  have hcan : (baseAlgebraCompHomOf A q g (q ≫ g) rfl).app (i * d) =
      inv (compComparison q g (A.piece (i * d))) :=
    (DCAG.AlgebraicGeometry.ModuleLimits.canHom_rfl q g (A.piece (i * d))).trans
      (pullbackComp_hom_app_eq_inv_compComparison q g (A.piece (i * d)))
  have hcancel : (pullbackFunctor (ringedSpaceHom f')).map
        (compComparison q g (A.piece (i * d))) ≫
      (pullbackFunctor (ringedSpaceHom f')).map
        ((baseAlgebraCompHomOf A q g (q ≫ g) rfl).app (i * d)) = 𝟙 _ := by
    have hhi : compComparison q g (A.piece (i * d)) ≫
        (baseAlgebraCompHomOf A q g (q ≫ g) rfl).app (i * d) = 𝟙 _ :=
      (congrArg (fun z ↦ compComparison q g (A.piece (i * d)) ≫ z) hcan).trans
        (IsIso.hom_inv_id _)
    exact ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
      (congrArg (pullbackFunctor (ringedSpaceHom f')).map hhi)).trans
        (CategoryTheory.Functor.map_id _ _)
  change compComparison (f' ≫ q) g (A.piece (i * d)) ≫
      (compComparison f' q ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece (i * d))) ≫
        ((pullbackFunctor (ringedSpaceHom f')).map
          ((baseAlgebraCompHomOf A q g (q ≫ g) rfl).app (i * d)) ≫ P.twisting.app i)) =
    compComparison f' (q ≫ g) (A.piece (i * d)) ≫ P.twisting.app i
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z ↦ z ≫ ((pullbackFunctor (ringedSpaceHom f')).map
      ((baseAlgebraCompHomOf A q g (q ≫ g) rfl).app (i * d)) ≫ P.twisting.app i))
    (compComparison_assoc f' q g (A.piece (i * d)))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (fun z ↦ compComparison f' (q ≫ g)
    (A.piece (i * d)) ≫ z) ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z ↦ z ≫ P.twisting.app i) hcancel).trans (Category.id_comp _))

end Quadruple

/-! ### Classes of quadruples -/

variable {S S' T W : Scheme.{u}}
  {A B C : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}

/-- Equal quadruples of degree `d` have the same class in `F(T)`. -/
private theorem F.mk_quot_congr {f : T ⟶ S} (d : {d : ℤ // 0 < d})
    {R R' : Quadruple f A d.1} (h : R = R') :
    (⟨f, Quot.mk (UnionRel (f := f) (A := A)) ⟨d, R⟩⟩ : F A T) = ⟨f, Quot.mk _ ⟨d, R'⟩⟩ :=
  h ▸ rfl

/-- The transports along equal homomorphisms are equal. -/
theorem F.algebraTransport_congr {Φ Ψ : SheafOfModules.GradedAlgebra.UnitalHom A B} (e : Φ = Ψ)
    (hΦ : ∀ n : ℤ, IsIso (Φ.app n)) (hΨ : ∀ n : ℤ, IsIso (Ψ.app n)) (ξ : F B T) :
    F.algebraTransport Φ hΦ ξ = F.algebraTransport Ψ hΨ ξ := by
  subst e
  rfl

/-- The transport along `Φ` after the transport along `Ψ` is the transport along the composite. -/
theorem F.algebraTransport_algebraTransport (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (Ψ : SheafOfModules.GradedAlgebra.UnitalHom B C) (hΦ : ∀ n : ℤ, IsIso (Φ.app n))
    (hΨ : ∀ n : ℤ, IsIso (Ψ.app n)) (hΦΨ : ∀ n : ℤ, IsIso ((Φ.comp Ψ).app n))
    (ξ : F C T) :
    F.algebraTransport Φ hΦ (F.algebraTransport Ψ hΨ ξ) = F.algebraTransport (Φ.comp Ψ) hΦΨ ξ := by
  obtain ⟨f, q⟩ := ξ
  induction q using Quot.ind with
  | _ P =>
      exact F.mk_quot_congr P.1 (Quadruple.algebraTransport_comp Φ Ψ hΦ hΨ hΦΨ P.2)

/-- The element of `F(T)` for `𝒜` that corresponds to the transport along `g^*Φ` of an element for
`g^*ℬ` is the transport along `Φ` of the corresponding element for `ℬ`. -/
theorem F.baseChangeUp_algebraTransport (g : S' ⟶ S)
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (h : ∀ n : ℤ, IsIso (Φ.app n))
    (ξ : F (baseAlgebra g B) T) :
    F.baseChangeUp g A (F.algebraTransport (baseAlgebraMapHom g Φ)
        (fun n ↦ haveI := h n; inferInstance) ξ) =
      F.algebraTransport Φ h (F.baseChangeUp g B ξ) := by
  obtain ⟨f', q⟩ := ξ
  induction q using Quot.ind with
  | _ P =>
      exact F.mk_quot_congr P.1 (Quadruple.baseChangeUp_algebraTransport g f' Φ h P.2)

/-- Let `g ∘ q = π`. The element for `𝒜` that corresponds to an element for `π^*𝒜` is the one
obtained in two steps, along `q` and along `g`, under `q^*(g^*𝒜) ≅ π^*𝒜`. -/
theorem F.baseChangeUp_baseChangeUp (q : S' ⟶ T) (g : T ⟶ S) (π : S' ⟶ S) (hπ : q ≫ g = π)
    (ξ : F (baseAlgebra π A) W) :
    F.baseChangeUp g A (F.baseChangeUp q (baseAlgebra g A)
        (F.algebraTransport (baseAlgebraCompHomOf A q g π hπ) (fun _ ↦ inferInstance) ξ)) =
      F.baseChangeUp π A ξ := by
  subst hπ
  obtain ⟨f', c⟩ := ξ
  induction c using Quot.ind with
  | _ P =>
      exact F.mk_quot_congr P.1
        (eq_of_heq (Quadruple.baseChangeUp_baseChangeUp q g (q ≫ g) rfl f' P.2))

/-- Classes of quadruples for `g^*𝒜` over a morphism `T ⟶ S'` are equal if the corresponding classes
for `𝒜` are equal. -/
theorem F.baseChangeUp_injective (g : S' ⟶ S) {f' : T ⟶ S'}
    {a b : Quot (UnionRel (f := f') (A := baseAlgebra g A))}
    (h : F.baseChangeUp g A ⟨f', a⟩ = F.baseChangeUp g A ⟨f', b⟩) : a = b := by
  have h2 : (F.baseChangeUp g A ⟨f', a⟩).2 = (F.baseChangeUp g A ⟨f', b⟩).2 :=
    eq_of_heq (Sigma.mk.inj h).2
  have ha := F.baseChangeDownQ_baseChangeUp g A ⟨f', a⟩
  have hb := F.baseChangeDownQ_baseChangeUp g A ⟨f', b⟩
  have hab : (⟨f', a⟩ : F (baseAlgebra g A) T) = ⟨f', b⟩ :=
    ha.symm.trans ((congrArg (F.baseChangeDownQ g A f') h2).trans hb)
  exact eq_of_heq (Sigma.mk.inj hab).2

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

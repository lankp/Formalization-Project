/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/Ring/FinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Order.DirectedInverseSystem

import Preliminaries.CommutativeAlgebra.ColimitPresentation.Canonical
import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.FinitePresentation
public import Mathlib.CategoryTheory.ObjectProperty.Ind
import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.Algebra.Category.Ring.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Algebras of finite presentation in the category of algebras

## Main results

* `CommRingCat.isFinitelyPresentable_under_tfae`: an `R`-algebra is of finite presentation if and
  only if it is a finitely presentable object of the category of `R`-algebras.
* `CommRingCat.ind_under_iff_exists_factorization`: for a family `𝓔` of `R`-algebras of finite
  presentation, an `R`-algebra `Λ` is a filtered colimit of members of `𝓔` if and only if every map
  to `Λ` from an algebra of finite presentation factors through a member of `𝓔`.

## References

* [Stacks Project, Tag 00QO](https://stacks.math.columbia.edu/tag/00QO)
* [Stacks Project, Tag 07C3](https://stacks.math.columbia.edu/tag/07C3)
* [Stacks Project, Tag 0BUF](https://stacks.math.columbia.edu/tag/0BUF)
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace DCAG.AlgebraCategory.Presentability

noncomputable section DirectedSystem

variable {R : CommRingCat.{u}} {Λ : Type u} [PartialOrder Λ] [Nonempty Λ] [IsDirectedOrder Λ]
    (G : Λ → Type u) [∀ l, CommRing (G l)] [∀ l, Algebra ↑R (G l)]
    (f : ∀ i j, i ≤ j → G i →ₐ[↑R] G j) [DirectedSystem G fun i j h ↦ ⇑(f i j h)]

/-- The diagram in `CommRingCat` of a directed system `G` of `R`-algebras. -/
@[simps]
private def directLimitDiagram : Λ ⥤ CommRingCat.{u} where
  obj l := CommRingCat.of (G l)
  map {i j} h := CommRingCat.ofHom (f i j h.le).toRingHom
  map_id i := by ext x; exact DirectedSystem.map_self (f := fun i j h ↦ ⇑(f i j h)) x
  map_comp {i j k} hij hjk := by
    ext x
    exact (DirectedSystem.map_map (f := fun i j h ↦ ⇑(f i j h)) hij.le hjk.le x).symm

/-- The structure maps `R → G l` of a directed system of `R`-algebras, as a natural
transformation from the constant diagram, which is the datum lifting `directLimitDiagram`
to a diagram in `Under R`. -/
@[simps]
private def directLimitStructure :
    (Functor.const Λ).obj R ⟶ directLimitDiagram (R := R) G f where
  app l := CommRingCat.ofHom (algebraMap ↑R (G l))
  naturality i j h := by ext x; exact ((f i j h.le).commutes x).symm

variable {A : Type u} [CommRing A] [Algebra ↑R A] (g : ∀ l, G l →ₐ[↑R] A)
    (hg : ∀ i j h x, g j (f i j h x) = g i x)

/-- The cocone on `directLimitDiagram` with vertex `A` attached to a compatible family of
`R`-algebra maps `g l : G l →ₐ[R] A`. -/
@[simps]
private def coconeOfCompatible : Cocone (directLimitDiagram (R := R) G f) where
  pt := CommRingCat.of A
  ι :=
    { app l := CommRingCat.ofHom (g l).toRingHom
      naturality := fun i j h ↦ by ext x; exact hg i j h.le x }

/-- The direct limit of `G`, as a cocone on `directLimitDiagram` whose legs are the canonical
maps `G l → colim_l G l`. -/
private def directLimitCocone : Cocone (directLimitDiagram (R := R) G f) :=
  coconeOfCompatible G f (DirectLimit.Algebra.of G f) fun _ _ h x ↦ DirectLimit.Algebra.of_f h x

/-- **The direct limit of a directed system of `R`-algebras is a colimit of the corresponding
diagram of rings**: the universal property of `DirectLimit` is the universal property of the
colimit, and `DirectLimit.induction` is the uniqueness clause. -/
private def isColimitDirectLimitCocone : IsColimit (directLimitCocone G f) where
  desc t := CommRingCat.ofHom <| DirectLimit.Ring.lift G f ↑t.pt (fun l ↦ (t.ι.app l).hom)
    fun _ _ h x ↦ congr($(t.w (homOfLE h)).hom x)
  fac t l := by ext x; rfl
  uniq t m hm := by
    ext x
    induction x using DirectLimit.induction with | _ l y
    exact congr($(hm l).hom y)

/-- If the induced map `colim_l G l → A` is bijective, then `A` together with the family `g`
is a colimit of the diagram of rings `directLimitDiagram`: it is isomorphic, as a cocone, to the
direct limit. -/
private def isColimitCoconeOfCompatible
    (hbij : Function.Bijective (DirectLimit.Algebra.lift G f A g hg)) :
    IsColimit (coconeOfCompatible G f g hg) :=
  (isColimitDirectLimitCocone G f).ofIsoColimit <| Cocone.ext
    (RingEquiv.ofBijective (DirectLimit.Algebra.lift G f A g hg).toRingHom hbij).toCommRingCatIso
    fun _ ↦ by ext x; rfl

/-- The same statement one level up: if the induced map `colim_l G l → A` is bijective, then `A`
is the colimit of the directed system `G` in the category `Under R` of `R`-algebras. -/
private def isColimitUnderCoconeOfCompatible
    (hbij : Function.Bijective (DirectLimit.Algebra.lift G f A g hg)) :
    IsColimit (Under.liftCocone (directLimitDiagram (R := R) G f) (directLimitStructure G f)
      (coconeOfCompatible G f g hg) (CommRingCat.ofHom (algebraMap ↑R A))
      fun l ↦ by ext x; exact (g l).commutes x) :=
  Under.isColimitLiftCocone _ _ _ _ _ (isColimitCoconeOfCompatible G f g hg hbij)

end DirectedSystem

/-- **A retract of an algebra of finite presentation is of finite presentation.** If `σ : A → T`
is a map of `R`-algebras admitting an `R`-algebra retraction `π : T → A`, and `T` is of finite
presentation over `R`, then so is `A`. This is Algebra, Lemma 00F4 (4) followed by (2). -/
public theorem finitePresentation_of_retract {R A T : Type*} [CommRing R] [CommRing A]
    [CommRing T] [Algebra R A] [Algebra R T] [Algebra.FinitePresentation R T]
    (σ : A →ₐ[R] T) (π : T →ₐ[R] A) (h : ∀ a, π (σ a) = a) :
    Algebra.FinitePresentation R A := by
  have hT : (Algebra.ofId R T).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr ‹_›
  have hσ : σ.FiniteType := AlgHom.FiniteType.of_comp_finiteType (f := Algebra.ofId R A) <| by
    rw [Subsingleton.elim (σ.comp (Algebra.ofId R A)) (Algebra.ofId R T)]
    exact AlgHom.FiniteType.of_finitePresentation hT
  have hπσ : π.comp σ = AlgHom.id R A := AlgHom.ext h
  have hπ : π.FinitePresentation := .of_comp_finiteType σ (hπσ ▸ .id R A) hσ
  have key : (Algebra.ofId R A).FinitePresentation :=
    Subsingleton.elim (π.comp (Algebra.ofId R T)) (Algebra.ofId R A) ▸ hπ.comp hT
  exact RingHom.finitePresentation_algebraMap.mp key

/-- **Algebras of finite presentation are the finitely presentable objects.** For an
`R`-algebra `S`, the following are equivalent: `S` is of finite presentation over `R`; `S` is a
finitely presentable object of the category `Under R` of `R`-algebras, that is
`colim_λ Homᵣ(S, A_λ) → Homᵣ(S, colim_λ A_λ)` is bijective for every filtered system of
`R`-algebras; and every `R`-algebra map from `S` to the colimit of a directed system of
`R`-algebras factors through one of its members, that is the same comparison map is
merely surjective. -/
@[ega "IV 8.14.2.2" "more general",
  ega "IV 8.8.2.3" "f.p. => bijective",
  ega "IV 8.8.2.1" "f.p. case: bijective",
  ega "IV 8.13.1" "affine case, bijective",
  ega "IV 8.14.2" "X, S affine"]
public theorem _root_.CommRingCat.isFinitelyPresentable_under_tfae {R : CommRingCat.{u}}
    (S : Under R) :
    List.TFAE
      [ S.hom.hom.FinitePresentation,
        IsFinitelyPresentable.{u} S,
        ∀ (Λ : Type u) [PartialOrder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
          (A : Λ ⥤ Under R) (c : Cocone A), IsColimit c → ∀ g : S ⟶ c.pt,
            ∃ (l : Λ) (g' : S ⟶ A.obj l), g' ≫ c.ι.app l = g ] := by
  tfae_have 1 → 2 := fun h ↦ CommRingCat.isFinitelyPresentable_under R S h
  tfae_have 2 → 3 := by
    intro _ Λ _ _ _ A c hc g
    exact IsFinitelyPresentable.exists_hom_of_isColimit hc g
  tfae_have 3 → 1 := by
    intro h3
    let _ : Algebra ↑R ↑S.right := S.hom.hom.toAlgebra
    obtain ⟨Λ, _, _, _, G, _, _, f, _, g, hg, hFP, -, hbij⟩ :=
      Algebra.exists_directedSystem_finitePresentation_lift_bijective ↑R ↑S.right
    -- item (3) applied to the system of Lemma 00QN factors the identity of `S` through `G l`
    obtain ⟨l, σ, hσ⟩ := h3 Λ _ _ (isColimitUnderCoconeOfCompatible G f g hg hbij)
      (Under.homMk (𝟙 ↑S.right) (by ext x; rfl))
    have := hFP l
    let σ' : ↑S.right →ₐ[↑R] G l := ⟨σ.right.hom, fun x ↦ congr($(Under.w σ).hom x)⟩
    exact RingHom.finitePresentation_algebraMap.mpr <|
      finitePresentation_of_retract σ' (g l) fun x ↦ congr($(hσ).right.hom x)
  tfae_finish

end DCAG.AlgebraCategory.Presentability

open CategoryTheory Limits

namespace CommRingCat

end CommRingCat

open CategoryTheory Cardinal

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace DCAG.AlgebraCategory.IndFactorization

/-- **Lemma 00QO.** An `R`-algebra is a finitely presentable object of the category of
`R`-algebras if and only if it is of finite presentation over `R`. -/
private lemma isFinitelyPresentable_under_iff {R : CommRingCat.{u}} (S : Under R) :
    IsFinitelyPresentable.{u} S ↔ S.hom.hom.FinitePresentation :=
  (CommRingCat.isFinitelyPresentable_under_tfae S).out 2 1

/-- The `R`-algebras of finite type over `R` are essentially small: such an algebra is a
quotient of some `MvPolynomial (Fin n) R`, hence isomorphic as an `R`-algebra to a member of
the small skeleton `FGAlgCatSkeleton R` of finitely generated `R`-algebras. -/
@[ega "IV 18.6.1" "partial"]
lemma essentiallySmall_finiteType (R : CommRingCat.{u}) :
    ObjectProperty.EssentiallySmall.{u} (fun B : Under R ↦ B.hom.hom.FiniteType) := by
  refine ⟨ObjectProperty.ofObj (fun T : FGAlgCatSkeleton R ↦
    Under.mk (CommRingCat.ofHom (algebraMap R (CommRingCat.of T.eval.obj)))), inferInstance, ?_⟩
  intro B hB
  obtain ⟨T, e, he⟩ := hB.exists_smallRepr
  refine ⟨_, ⟨T⟩, ⟨Under.isoMk (RingEquiv.toCommRingCatIso e.symm) ?_⟩⟩
  ext x
  simp [he]

/-- The category `Under R` of `R`-algebras is finitely accessible: it has filtered colimits,
and the `R`-algebras of finite presentation over `R` form an essentially small family of
finitely presentable objects which generates `Under R` under filtered colimits.

This is Lemma `0BUF` for the density and filteredness, Lemma `00QO` for the presentability, and
`essentiallySmall_finiteType` for the smallness. -/
private lemma isFinitelyAccessibleCategory_under (R : CommRingCat.{u}) :
    IsFinitelyAccessibleCategory.{u} (Under R) := by
  have : ObjectProperty.EssentiallySmall.{u}
      (fun B : Under R ↦ B.hom.hom.FinitePresentation) :=
    have := essentiallySmall_finiteType R
    .of_le fun _ ↦ RingHom.FiniteType.of_finitePresentation
  have hBUF :=
    CommRingCat.isFiltered_costructuredArrow_and_isDenseAt_finitePresentation (R := R)
  have : (ObjectProperty.ι fun B : Under R ↦ B.hom.hom.FinitePresentation).IsDense :=
    ⟨fun A ↦ (hBUF A).2⟩
  have (A : Under R) : IsCardinalFiltered (CostructuredArrow
      (ObjectProperty.ι fun B : Under R ↦ B.hom.hom.FinitePresentation) A) ℵ₀ :=
    (isCardinalFiltered_aleph0_iff _).2 (hBUF A).1
  have hle : (fun B : Under R ↦ B.hom.hom.FinitePresentation) ≤
      isCardinalPresentable (Under R) ℵ₀ := by
    rw [← ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
    exact fun B hB ↦ (isFinitelyPresentable_under_iff B).2 hB
  exact { toHasCardinalFilteredGenerator :=
    (IsCardinalFilteredGenerator.of_isDense_ι _ ℵ₀ hle).hasCardinalFilteredGenerator }

/-- **Criterion for being a filtered colimit of algebras of a given family.** Let `R → Λ` be a
ring map and let `E` be a family of `R`-algebras of finite presentation over `R`. Then `Λ` is a
filtered colimit of members of `E` if and only if every `R`-algebra map `A → Λ` with `A` of
finite presentation over `R` factors as `A → B → Λ` with `B` in `E`. -/
@[stacks 07C3 "The family `𝓔` is an `E : ObjectProperty (Under R)` on the category `Under R` of
`R`-algebras, and \"`Λ` is a filtered colimit of members of `𝓔`\" is Mathlib's
`ObjectProperty.ind.{u} E Λ`. `E` is not assumed small; the source's set-theoretic hypothesis is
only a smallness device."]
public theorem _root_.CommRingCat.ind_under_iff_exists_factorization {R : CommRingCat.{u}}
    (Λ : Under R)
    {E : ObjectProperty (Under R)} (hE : E ≤ fun B : Under R ↦ B.hom.hom.FinitePresentation) :
    ObjectProperty.ind.{u} E Λ ↔
      ∀ A : Under R, A.hom.hom.FinitePresentation → ∀ f : A ⟶ Λ,
        ∃ (B : Under R) (g : A ⟶ B) (h : B ⟶ Λ), g ≫ h = f ∧ E B := by
  have := isFinitelyAccessibleCategory_under R
  rw [ObjectProperty.ind_iff_exists (P := E)
    fun B hB ↦ (isFinitelyPresentable_under_iff B).2 (hE B hB)]
  exact ⟨fun h A hA f ↦ @h A f ((isFinitelyPresentable_under_iff A).2 hA),
    fun h _ g hZ ↦ h _ ((isFinitelyPresentable_under_iff _).1 hZ) g⟩

end DCAG.AlgebraCategory.IndFactorization

open CategoryTheory Limits

namespace CommRingCat

end CommRingCat

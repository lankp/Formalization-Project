/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleGaloisAction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.Topology.Irreducible
public import Preliminaries.Tags.StacksAttribute

/-!
# Galois action on geometric irreducible components

Let `X` be a scheme over a ring `R` and `S` an `R`-algebra. The group of `R`-algebra automorphisms
of `S` acts, from the other side, on the base change of `X` to `S`, and so on its irreducible
components.

## Main definitions

* `AlgebraicGeometry.SchemeOver.baseChange`: the base change of a scheme over `Spec R` to `Spec S`.
* `AlgebraicGeometry.specMapAlgAut`: the automorphism of `Spec S` given by an automorphism of `S`.
* `AlgebraicGeometry.galoisActionOnBaseChange`: the action on the base change.
* `AlgebraicGeometry.irreducibleComponentsAction`: the action on irreducible components defined by
  an action on a topological space.
* `AlgebraicGeometry.galoisActionOnGeometricIrreducibleComponents`: the action on the irreducible
  components of the base change.
* `AlgebraicGeometry.baseChangeComparison`: the morphism between the base changes to two algebras
  in a tower.

## Main results

* `AlgebraicGeometry.galoisActionOnGeometricIrreducibleComponents_ρ_apply_coe`: an automorphism
  sends a component to its image.

## References

* [Stacks Project, Tag 038A](https://stacks.math.columbia.edu/tag/038A)
* [Stacks Project, Tag 038J](https://stacks.math.columbia.edu/tag/038J)
-/

@[expose] public section

open CategoryTheory Limits
open scoped Pointwise

namespace AlgebraicGeometry

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The base change of a scheme over `Spec R` to `Spec S`. -/
noncomputable abbrev SchemeOver.baseChange
    (X : Over (Spec (.of R))) : Scheme :=
  ((Over.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj X).left

/-- The automorphism of `Spec S` defined by an `R`-algebra automorphism of `S`. -/
noncomputable def specMapAlgAut (σ : S ≃ₐ[R] S) :
    Spec (.of S) ⟶ Spec (.of S) :=
  Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)

/-- The identity automorphism induces the identity of `Spec S`. -/
@[simp]
theorem specMapAlgAut_one : specMapAlgAut R S 1 = 𝟙 (Spec (.of S)) := by
  unfold specMapAlgAut
  rw [show (1 : S ≃ₐ[R] S).toRingEquiv.toRingHom = RingHom.id S by ext; rfl]
  exact Spec.map_id _

/-- The automorphism of `Spec S` defined by `σ * τ` is that of `σ` followed by that of `τ`. -/
theorem specMapAlgAut_mul (σ τ : S ≃ₐ[R] S) :
    specMapAlgAut R S (σ * τ) = specMapAlgAut R S σ ≫ specMapAlgAut R S τ := by
  unfold specMapAlgAut
  rw [← Spec.map_comp]
  congr 1

/-- The automorphism of `Spec S` defined by an `R`-algebra automorphism of `S` is one over
`Spec R`. -/
@[reassoc (attr := simp)]
theorem specMapAlgAut_comp_structureMap (σ : S ≃ₐ[R] S) :
    specMapAlgAut R S σ ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) =
    Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  unfold specMapAlgAut
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact σ.commutes r

/-- The action on the base change of a scheme to `S` of the opposite of the group of `R`-algebra
automorphisms of `S`. -/
@[implicit_reducible, sga "7 XIII 1.1.1"]
noncomputable def galoisActionOnBaseChange
    (X : Over (Spec (.of R))) :
    Action Scheme (MulOpposite (S ≃ₐ[R] S)) where
  V := SchemeOver.baseChange R S X
  ρ :=
    { toFun := fun σ ↦ End.of <|
        pullback.map X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (𝟙 X.left) (specMapAlgAut R S σ.unop)
          (𝟙 (Spec (.of R))) (by simp)
          (by simp)
      map_one' := by
        ext1
        simp
      map_mul' := fun σ τ ↦ by
        ext1
        symm
        simpa [specMapAlgAut_mul] using
          (pullback.map_comp (f := X.hom)
            (g := Spec.map (CommRingCat.ofHom (algebraMap R S)))
            (f' := X.hom) (g' := Spec.map (CommRingCat.ofHom (algebraMap R S)))
            (f'' := X.hom) (g'' := Spec.map (CommRingCat.ofHom (algebraMap R S)))
            (𝟙 X.left) (𝟙 X.left) (specMapAlgAut R S τ.unop)
            (specMapAlgAut R S σ.unop) (𝟙 (Spec (.of R))) (𝟙 (Spec (.of R)))
            (by simp) (by simp) (by simp) (by simp)) }

add_to_stacks 038A "For a Galois extension `kbar/k` the group `kbar ≃ₐ[k] kbar` is `Gal(kbar/k)`,
  and `galoisActionOnBaseChange` is the canonical action of its opposite group on `X_kbar`,
  induced by the automorphisms `Spec σ` of `Spec kbar` through the defining fibre product.
  The opposite group appears because `Spec σ ≫ Spec τ = Spec (τ ∘ σ)`."
  AlgebraicGeometry.galoisActionOnBaseChange

/-- An action of a group on a topological space defines an action on its irreducible components. -/
@[implicit_reducible]
noncomputable def irreducibleComponentsAction {G : Type u} [Group G]
    (X : Action TopCat G) : Action (Type u) G := by
  let : MulAction G X.V := Action.instMulAction X
  let : MulAction G ↥(irreducibleComponents X.V) :=
    { smul g Z :=
        ⟨(fun x ↦ g • x) '' Z.1, by
          let e := TopCat.homeoOfIso (X.ρAut g).asIso
          exact image_mem_irreducibleComponents_of_isPreirreducible_fiber e e.continuous
            e.isOpenMap
            (fun x ↦ (Set.subsingleton_singleton.preimage e.injective).isPreirreducible)
            e.surjective Z.2⟩
      one_smul Z := by
        apply Subtype.ext
        change (fun x : X.V ↦ (1 : G) • x) '' Z.1 = Z.1
        simp
      mul_smul g h Z := by
        apply Subtype.ext
        change (fun x : X.V ↦ (g * h) • x) '' Z.1 =
          (fun x : X.V ↦ g • x) '' ((fun x : X.V ↦ h • x) '' Z.1)
        rw [Set.image_image]
        simp only [mul_smul] }
  exact Action.ofMulAction G ↥(irreducibleComponents X.V)

/-- The action on the irreducible components of the base change of a scheme to `S` of the opposite
of the group of `R`-algebra automorphisms of `S`. -/
@[stacks 038J "galois_action_on_geometric_irreducible_components", implicit_reducible]
noncomputable def galoisActionOnGeometricIrreducibleComponents
    (X : Over (Spec (.of R))) :
    Action (Type u) (MulOpposite (S ≃ₐ[R] S)) :=
  irreducibleComponentsAction
    ((Scheme.forgetToTop.mapAction (MulOpposite (S ≃ₐ[R] S))).obj
      (galoisActionOnBaseChange R S X))

/-- An `R`-algebra automorphism of `S` sends an irreducible component of the base change to its
image under the automorphism of the base change. -/
@[simp]
theorem galoisActionOnGeometricIrreducibleComponents_ρ_apply_coe
    (X : Over (Spec (.of R))) (σ : MulOpposite (S ≃ₐ[R] S))
    (Z : (galoisActionOnGeometricIrreducibleComponents R S X).V) :
    (ConcreteCategory.hom
      ((galoisActionOnGeometricIrreducibleComponents R S X).ρ σ).asHom Z).1 =
      (fun x ↦ Scheme.forget.map ((galoisActionOnBaseChange R S X).ρ σ).asHom x) '' Z.1 :=
  rfl

/-- Let `T` be an algebra over the `R`-algebra `S`. The projection from the base change of an
`R`-scheme to `T` to its base change to `S`. -/
noncomputable def baseChangeComparison
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of R)) :
    pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap R T))) ⟶
      pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  pullback.lift
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R T))))
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R T))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S T)))
    (by
      rw [pullback.condition, Category.assoc, ← Spec.map_comp]
      congr 2
      ext x
      exact IsScalarTower.algebraMap_apply R S T x)

end AlgebraicGeometry

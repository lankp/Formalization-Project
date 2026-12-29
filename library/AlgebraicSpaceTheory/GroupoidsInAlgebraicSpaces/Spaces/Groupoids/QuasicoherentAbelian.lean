/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentColimits
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.QuasicoherentModuleHomMk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IdentityMorphismProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional

/-!
# The quasi-coherent modules on a groupoid in algebraic spaces form an abelian category

Let `(U, R, s, t, c)` be a groupoid in algebraic spaces over an algebraic space `A`.  Stacks 06VZ
asserts that if `s` and `t` are flat then the quasi-coherent modules on the groupoid form an
abelian category.  The argument is the one of the source: a kernel and a cokernel are computed on
the underlying `𝒪_U`-module, flatness making `s^*` and `t^*` exact, so that the transition
morphism `α : t^*ℱ ⟶ s^*ℱ` is carried along; the cocycle and unit conditions for the induced
transition morphism hold because both sides of each are natural in the module and the kernel,
respectively the cokernel, is preserved by the inverse images the two conditions are read along.

The cokernel half needs no flatness at all: an inverse image of `𝒪`-modules is a left adjoint,
hence preserves every colimit.  Flatness enters only through the kernel half, and only through
the inverse images along `s`, along `c ≫ s` and along `e ≫ s`.

## Main definitions

* `AlgebraicGeometry.Space.QuasicoherentModule.homAddSubgroup` is the group of morphisms of
  `𝒪_U`-modules compatible with two transition morphisms.

## Main results

* `AlgebraicGeometry.Space.modulePullback_additive`: an inverse image of `𝒪`-modules along a
  morphism of algebraic spaces is additive, being a left adjoint.
* `AlgebraicGeometry.Space.QuasicoherentModule.preadditive`: the quasi-coherent modules on a
  groupoid in algebraic spaces form a preadditive category, and
  `AlgebraicGeometry.Space.QuasicoherentModule.forget_additive` and
  `AlgebraicGeometry.Space.QuasicoherentModule.forget_reflectsIsomorphisms` are the two
  properties of the forgetful functor that the abelian structure runs on.

## Implementation notes

The limit construction is stated for an arbitrary diagram, not only for a kernel, because the
finite products of the category are an instance of it as well: there the required preservation is
free, an additive functor preserving finite products.  It is the exact dual of
`AlgebraicGeometry.Space.QuasicoherentModule.colimitTransition` of
`GroupoidsInAlgebraicSpaces/Spaces/Groupoids/QuasicoherentColimits.lean`, whose shape
universes
are those of the schemes and so does not cover the two-object shape of a cokernel; the cokernel is
therefore built here directly on a cofork, which is also what makes the forgetful functor's
preservation of it immediate.

The preadditive structure is transported from the subgroup
`AlgebraicGeometry.Space.QuasicoherentModule.homAddSubgroup` of compatible morphisms, so that the
underlying morphism of a sum, of a zero and of a composite is the sum, the zero and the composite
of the underlying morphisms by `rfl`; those three equations are recorded as simp lemmas and
are what the arguments below run on.

The abelian structure is Mathlib's
`CategoryTheory.Abelian.ofCoimageImageComparisonIsIso`.  Its hypothesis is checked by pushing the
coimage-image comparison through the forgetful functor, which preserves kernels and cokernels by
the two constructions above and reflects isomorphisms, and by the comparison already being
invertible in the abelian category of all `𝒪_U`-modules.

The kernel and cokernel constructions take the closure of quasi-coherence and the left exactness
of the inverse images as instance arguments, and the proof of Stacks 06VZ supplies them.  The
kernel and cokernel clauses of Stacks 03M1(3) on the space of objects are
`AlgebraicGeometry.Space.isClosedUnderKernels_quasicoherentSheaves_schemeUniverse` and
`AlgebraicGeometry.Space.isClosedUnderCokernels_quasicoherentSheaves`.  The inverse images along
`s`, along `c ≫ s` and along `e ≫ s` preserve finite limits by
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`: `s` is flat by
assumption, `c` is a base change of `s` by the cartesian square of Stacks 043Z
(`AlgebraicGeometry.Space.isPullback_comp_source`), so `c ≫ s` is flat, and `e ≫ s` is the
identity.  Flatness of `t` is not used: in a groupoid it is equivalent to flatness of `s`.

## References

* [Stacks Project, Tag 06VZ](https://stacks.math.columbia.edu/tag/06VZ)
* [Stacks Project, Tag 0441](https://stacks.math.columbia.edu/tag/0441)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 077X](https://stacks.math.columbia.edu/tag/077X)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A : AlgebraicSpaces B S hS}

/-- The inverse image of `𝒪`-modules along a morphism of algebraic spaces is additive. -/
instance modulePullback_additive {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (modulePullback B S hS f).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (modulePullback B S hS f)
  exact Functor.additive_of_preservesBinaryBiproducts _

namespace QuasicoherentModule

variable {G : GroupoidInAlgebraicSpaces B S hS A}

/-- The morphisms of `𝒪_U`-modules compatible with the transition morphisms of two
quasi-coherent modules on a groupoid in algebraic spaces, as a subgroup of all morphisms. -/
def homAddSubgroup (M N : QuasicoherentModule B S hS G) :
    AddSubgroup (M.F.obj ⟶ N.F.obj) where
  carrier := {h | M.alpha ≫ (modulePullback B S hS G.source).map h =
    (modulePullback B S hS G.target).map h ≫ N.alpha}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Functor.map_add, Preadditive.comp_add,
      Preadditive.add_comp] at ha hb ⊢
    rw [ha, hb]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Functor.map_neg, Preadditive.comp_neg,
      Preadditive.neg_comp] at ha ⊢
    rw [ha]

/-- A morphism of quasi-coherent modules on a groupoid in algebraic spaces is the same thing as
a compatible morphism of the underlying `𝒪_U`-modules. -/
def homEquiv (M N : QuasicoherentModule B S hS G) : (M ⟶ N) ≃ homAddSubgroup M N where
  toFun f := ⟨f.hom, f.comm⟩
  invFun h := ⟨h.1, h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The quasi-coherent modules on a groupoid in algebraic spaces form a preadditive category:
the compatible morphisms form a subgroup of all morphisms of the underlying modules, and
composition there is bilinear. -/
instance preadditive : Preadditive (QuasicoherentModule B S hS G) where
  homGroup M N := (homEquiv M N).addCommGroup
  add_comp _ _ _ f f' g :=
    QuasicoherentModule.Hom.ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' :=
    QuasicoherentModule.Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

/-- The underlying morphism of a sum of morphisms is the sum of the underlying morphisms. -/
@[simp]
theorem hom_add {M N : QuasicoherentModule B S hS G} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom :=
  rfl

/-- The underlying morphism of the zero morphism is zero. -/
@[simp]
theorem hom_zero (M N : QuasicoherentModule B S hS G) :
    QuasicoherentModule.Hom.hom (0 : M ⟶ N) = 0 :=
  rfl

/-- The forgetful functor to the `𝒪_U`-modules is additive. -/
instance forget_additive (G : GroupoidInAlgebraicSpaces B S hS A) :
    (QuasicoherentModule.forget G).Additive where
  map_add := rfl

section Abelian

open GroupoidInAlgebraicSpaces

/-- A morphism of quasi-coherent modules on a groupoid in algebraic spaces whose underlying
morphism of `𝒪_U`-modules is invertible is itself invertible: the inverse of the underlying
morphism is again compatible with the transition morphisms. -/
instance forget_reflectsIsomorphisms :
    (QuasicoherentModule.forget G).ReflectsIsomorphisms where
  reflects {M N} f _ := by
    have hiso : IsIso f.hom := ‹IsIso ((QuasicoherentModule.forget G).map f)›
    have h : (modulePullback B S hS G.target).map f.hom ≫ N.alpha ≫
        (modulePullback B S hS G.source).map (inv f.hom) =
        (modulePullback B S hS G.target).map f.hom ≫
          (modulePullback B S hS G.target).map (inv f.hom) ≫ M.alpha := by
      rw [← Category.assoc, ← f.comm, Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc,
        ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have hepi : Epi ((modulePullback B S hS G.target).map f.hom) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Functor.map_isIso _ f.hom)
    refine ⟨{ hom := inv f.hom, comm := (cancel_epi _).1 h },
      QuasicoherentModule.Hom.ext ?_, QuasicoherentModule.Hom.ext ?_⟩
    · rw [comp_hom, id_hom]
      exact IsIso.hom_inv_id f.hom
    · rw [comp_hom, id_hom]
      exact IsIso.inv_hom_id f.hom

end Abelian

end QuasicoherentModule

end AlgebraicGeometry.Space

end

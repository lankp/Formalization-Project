/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/BaseChangeFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStrictUnit
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor

/-!
# Base change for the functor of quadruples

Let `𝒜` be a graded algebra on a scheme `S`, `d` an integer and `F_d` the functor of strict
equivalence classes of quadruples. Let `g : S' ⟶ S` be a morphism of schemes, `𝒜' = g^*𝒜` and `F'_d`
the functor of `(S', 𝒜')`. A quadruple `(d, f', L, ψ')` for `(S', 𝒜')` is the same as a quadruple
`(d, g ∘ f', L, ψ)` for `(S, 𝒜)`, by the canonical isomorphism of `(f')^*g^*𝒜` with `(g ∘ f')^*𝒜`.
Hence `F'_d(T)` is the set of pairs of a morphism `f' : T ⟶ S'` and an element of `F_d(T)` over
`g ∘ f'`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.baseChangeEquiv`: the bijection of the maps
  `ψ`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.baseChangeUp`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.baseChangeDown`: the two maps between
  quadruples.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.baseChangeUp`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.baseChangeDownQ`: the two maps between classes.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseMul_eq`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseOne_eq`: the multiplication and the unit of
  `g^*𝒜` are the inverse images of those of `𝒜`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_baseChangeUp_iff`: the
  bijection respects strict equivalence.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.baseChangeUp_baseChangeDownQ`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.baseChangeDownQ_baseChangeUp`: the maps between
  classes are inverse to one another.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.baseChangeUp_pullback`: the maps are natural in
  the test scheme.

## References

* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S S' T T₂ : Scheme.{u}}

/-! ### Extensionality for the map `ψ` and for a quadruple -/

/-- Two maps `ψ` with the same homogeneous components are equal. -/
theorem Twisting.ext {f : T ⟶ S}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {ψ χ : Twisting f A d L} (h : ∀ i : ℤ, ψ.app i = χ.app i) : ψ = χ := by
  have hfun : ψ.app = χ.app := funext h
  obtain ⟨a, ma, oa⟩ := ψ
  obtain ⟨b, mb, ob⟩ := χ
  subst hfun
  rfl

/-- Two quadruples with the same invertible module and the same homogeneous components of `ψ` are
equal. The type of a component depends on the module. -/
theorem Quadruple.ext {f : T ⟶ S}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    {P Q : Quadruple f A d} (hL : P.L = Q.L)
    (h : ∀ i : ℤ, HEq (P.twisting.app i) (Q.twisting.app i)) : P = Q := by
  obtain ⟨L, hiP, ψ, heP⟩ := P
  obtain ⟨L', hiQ, χ, heQ⟩ := Q
  obtain rfl : L = L' := hL
  obtain rfl : ψ = χ := Twisting.ext fun i ↦ eq_of_heq (h i)
  rfl

/-! ### The multiplication and the unit of the base-changed algebra -/

/-- The multiplication of `g^*𝒜` in degrees `i` and `j`, as a morphism from the tensor product of
the inverse images of the pieces. -/
def baseMul (g : S' ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (i j : ℤ) :
    (pullbackFunctor (ringedSpaceHom g)).obj (A.piece i) ⊗
        (pullbackFunctor (ringedSpaceHom g)).obj (A.piece j) ⟶
      (pullbackFunctor (ringedSpaceHom g)).obj (A.piece (i + j)) :=
  (baseAlgebra g A).mulSheaf i j

/-- The unit of `g^*𝒜`, as a morphism to the inverse image of the piece of degree zero. -/
def baseOne (g : S' ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) :
    𝟙_ (SheafOfModules.{u} (structureRingSheaf S'.toRingedSpace)) ⟶
      (pullbackFunctor (ringedSpaceHom g)).obj (A.piece 0) :=
  SheafOfModules.GradedAlgebra.oneHom (baseAlgebra g A)

/-- The multiplication of `g^*𝒜` is the inverse image of the multiplication of `𝒜`, up to the
comparison of the inverse image with the tensor product. -/
theorem baseMul_eq (g : S' ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (i j : ℤ) :
    pullbackTensorComparison (ringedSpaceHom g) (A.piece i) (A.piece j) ≫ baseMul g A i j =
      (pullbackFunctor (ringedSpaceHom g)).map
        (SheafOfModules.GradedAlgebra.mulSheaf A i j) := by
  refine pullback_tensor_hom_ext (ringedSpaceHom g) fun U a b ↦ ?_
  have e1 := pullbackTensorComparison_pullbackUnit (ringedSpaceHom g) (A.piece i) (A.piece j) U a b
  have e2 := mulHom_tmul (baseAlgebra g A) i j
    ((RingedSpaceModuleAdjunction.opensMap (ringedSpaceHom g)).op.obj U)
    (pullbackUnit (ringedSpaceHom g) (A.piece i) U a)
    (pullbackUnit (ringedSpaceHom g) (A.piece j) U b)
  have e3 := pullbackBilinear_pullbackUnit (ringedSpaceHom g) (A.mul i j) U a b
  have e4 := mulHom_tmul A i j U a b
  have e5 := pullbackUnit_naturality (ringedSpaceHom g) (A.mulSheaf i j) U
    (tmul S.toRingedSpace (A.piece i) (A.piece j) U a b)
  exact ((congrArg ((baseMul g A i j).val.app
        ((RingedSpaceModuleAdjunction.opensMap (ringedSpaceHom g)).op.obj U)) e1).trans
      (e2.trans e3)).trans
    ((congrArg (pullbackUnit (ringedSpaceHom g) (A.piece (i + j)) U) e4).symm.trans e5.symm)

/-- The unit of `g^*𝒜` is the inverse image of the unit of `𝒜`, up to the comparison of the inverse
image with the structure sheaf. -/
theorem baseOne_eq (g : S' ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) :
    pullbackUnitComparison (ringedSpaceHom g) ≫ baseOne g A =
      (pullbackFunctor (ringedSpaceHom g)).map
        (SheafOfModules.GradedAlgebra.oneHom A) := by
  refine pullback_hom_ext (ringedSpaceHom g) fun U r ↦ ?_
  obtain ⟨V⟩ := U
  have e1 := pullbackUnitComparison_pullbackUnit (ringedSpaceHom g) (op V) r
  have e2 := SheafOfModules.GradedAlgebra.oneHom_val_app (baseAlgebra g A)
    ((RingedSpaceModuleAdjunction.opensMap (ringedSpaceHom g)).op.obj (op V))
    (sharp (ringedSpaceHom g) (op V) r)
  have e3 := pullbackGradedAlgebra_one_eval (ringedSpaceHom g) A V
  have e4 := pullbackUnit_naturality (ringedSpaceHom g)
    (SheafOfModules.GradedAlgebra.oneHom A) (op V) r
  have e5 := SheafOfModules.GradedAlgebra.oneHom_val_app A (op V) r
  have e6 := pullbackUnit_smul (ringedSpaceHom g) (A.piece 0) (op V) r (A.one.eval (op V))
  exact ((congrArg ((baseOne g A).val.app
        ((RingedSpaceModuleAdjunction.opensMap (ringedSpaceHom g)).op.obj (op V))) e1).trans
      (e2.trans (congrArg (fun z ↦ sharp (ringedSpaceHom g) (op V) r • z) e3))).trans
    ((e6.symm.trans (congrArg (pullbackUnit (ringedSpaceHom g) (A.piece 0) (op V)) e5.symm)).trans
      e4.symm)

/-! ### Base change of the map `ψ` of a quadruple -/

/-- A functor carries `u ≫ eqToHom e` to a composite through any factorization of `F.map u`. -/
private theorem map_comp_eqToHom_of_map_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y Z : C} (u : X ⟶ Y) (e : Y = Z) {V : D} {c : F.obj X ⟶ V} {w : V ⟶ F.obj Y}
    (h : F.map u = c ≫ w) : F.map (u ≫ eqToHom e) = c ≫ w ≫ F.map (eqToHom e) := by
  rw [F.map_comp, h, Category.assoc]

section Twist

variable (g : S' ⟶ S) (f' : T ⟶ S')
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

omit [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] in
/-- The comparison of the inverse image with the tensor product followed by the multiplication of
`(g^*𝒜)^{(d)}` is the inverse image of the multiplication of `𝒜^{(d)}`. -/
private theorem pullbackTensorComparison_comp_baseMul_comp_eqToHom (i j : ℤ) :
    pullbackTensorComparison (ringedSpaceHom g) (A.piece (i * d)) (A.piece (j * d)) ≫
        baseMul g A (i * d) (j * d) ≫
          eqToHom (congrArg (baseAlgebra g A).piece
            (by ring : i * d + j * d = (i + j) * d)) =
      (pullbackFunctor (ringedSpaceHom g)).map
        (A.mulSheaf (i * d) (j * d) ≫
          eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) := by
  exact ((map_comp_eqToHom_of_map_eq _ _ _ (baseMul_eq g A (i * d) (j * d)).symm).trans
    (congrArg (fun z ↦ _ ≫ baseMul g A (i * d) (j * d) ≫ z) (eqToHom_map _ _))).symm

/-- The canonical isomorphism of `(g ∘ f')^*𝒜^{(d)}` with `(f')^*g^*𝒜^{(d)}` respects the
multiplications. The multiplication of `g^*𝒜^{(d)}` is any morphism `m` which is the inverse image
of that of `𝒜^{(d)}`. -/
theorem baseChange_key (i j : ℤ)
    (m : (pullbackFunctor (ringedSpaceHom g)).obj (A.piece (i * d)) ⊗
          (pullbackFunctor (ringedSpaceHom g)).obj (A.piece (j * d)) ⟶
        (pullbackFunctor (ringedSpaceHom g)).obj (A.piece ((i + j) * d)))
    (hm : pullbackTensorComparison (ringedSpaceHom g) (A.piece (i * d)) (A.piece (j * d)) ≫ m =
      (pullbackFunctor (ringedSpaceHom g)).map
        (A.mulSheaf (i * d) (j * d) ≫
          eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d)))) :
    pullbackTensorComparison (ringedSpaceHom (f' ≫ g)) (A.piece (i * d)) (A.piece (j * d)) ≫
        (compComparison f' g (A.piece (i * d)) ⊗ₘ compComparison f' g (A.piece (j * d))) ≫
          inv (pullbackTensorComparison (ringedSpaceHom f')
              ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece (i * d)))
              ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece (j * d)))) ≫
            (pullbackFunctor (ringedSpaceHom f')).map m =
      (pullbackFunctor (ringedSpaceHom (f' ≫ g))).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
        compComparison f' g (A.piece ((i + j) * d)) := by
  slice_lhs 1 2 => rw [← compComparison_tensor f' g (A.piece (i * d)) (A.piece (j * d))]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  slice_lhs 2 3 => rw [← CategoryTheory.Functor.map_comp]
  rw [hm]
  exact compComparison_naturality f' g _

/-- A family `b` of maps from the pieces of `(f')^*g^*𝒜^{(d)}` to the tensor powers of `L` is
multiplicative in the bidegree `(i, j)` if and only if its composite with the canonical isomorphism
is. -/
theorem baseChange_app_mul_iff (i j : ℤ)
    (m : (pullbackFunctor (ringedSpaceHom g)).obj (A.piece (i * d)) ⊗
          (pullbackFunctor (ringedSpaceHom g)).obj (A.piece (j * d)) ⟶
        (pullbackFunctor (ringedSpaceHom g)).obj (A.piece ((i + j) * d)))
    (hm : pullbackTensorComparison (ringedSpaceHom g) (A.piece (i * d)) (A.piece (j * d)) ≫ m =
      (pullbackFunctor (ringedSpaceHom g)).map
        (A.mulSheaf (i * d) (j * d) ≫
          eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))))
    (b : ∀ n : ℤ, (pullbackFunctor (ringedSpaceHom f')).obj
        ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece (n * d))) ⟶ (laurent L).piece n) :
    ((b i ⊗ₘ b j) ≫ laurentMul L i j =
        inv (pullbackTensorComparison (ringedSpaceHom f')
            ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece (i * d)))
            ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece (j * d)))) ≫
          (pullbackFunctor (ringedSpaceHom f')).map m ≫ b (i + j)) ↔
      (((compComparison f' g (A.piece (i * d)) ≫ b i) ⊗ₘ
            (compComparison f' g (A.piece (j * d)) ≫ b j)) ≫ laurentMul L i j =
        inv (pullbackTensorComparison (ringedSpaceHom (f' ≫ g)) (A.piece (i * d))
            (A.piece (j * d))) ≫
          (pullbackFunctor (ringedSpaceHom (f' ≫ g))).map
              (A.mulSheaf (i * d) (j * d) ≫
                eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
            compComparison f' g (A.piece ((i + j) * d)) ≫ b (i + j)) := by
  have hRHS : (compComparison f' g (A.piece (i * d)) ⊗ₘ compComparison f' g (A.piece (j * d))) ≫
        inv (pullbackTensorComparison (ringedSpaceHom f')
            ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece (i * d)))
            ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece (j * d)))) ≫
          (pullbackFunctor (ringedSpaceHom f')).map m =
      inv (pullbackTensorComparison (ringedSpaceHom (f' ≫ g)) (A.piece (i * d))
          (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom (f' ≫ g))).map
            (A.mulSheaf (i * d) (j * d) ≫
              eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
          compComparison f' g (A.piece ((i + j) * d)) := by
    rw [IsIso.eq_inv_comp]
    exact baseChange_key g f' A d i j m hm
  rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [← reassoc_of% hRHS]
  exact (Iso.cancel_iso_hom_left
    (tensorIso (asIso (compComparison f' g (A.piece (i * d))))
      (asIso (compComparison f' g (A.piece (j * d))))) _ _).symm

/-- The inverse image of the unit of `𝒜^{(d)}` is the comparison of the structure sheaves followed
by the unit of `(g^*𝒜)^{(d)}`. -/
theorem baseChange_oneHom_gamma :
    (pullbackFunctor (ringedSpaceHom g)).map
        (SheafOfModules.GradedAlgebra.oneHom A ≫
          eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) =
      pullbackUnitComparison (ringedSpaceHom g) ≫
        (SheafOfModules.GradedAlgebra.oneHom (baseAlgebra g A) ≫
          eqToHom (congrArg (baseAlgebra g A).piece (by ring : (0 : ℤ) = 0 * d))) := by
  exact (map_comp_eqToHom_of_map_eq _ _ _ (baseOne_eq g A).symm).trans
    (congrArg (fun z ↦ _ ≫ SheafOfModules.GradedAlgebra.oneHom (baseAlgebra g A) ≫ z)
      (eqToHom_map _ _))

/-- The canonical isomorphism of `(g ∘ f')^*𝒜^{(d)}` with `(f')^*g^*𝒜^{(d)}` respects the units. -/
theorem baseChange_pullbackOne :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom (f' ≫ g)) A ≫
        (pullbackFunctor (ringedSpaceHom (f' ≫ g))).map
            (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
          compComparison f' g (A.piece (0 * d)) =
      DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f') (baseAlgebra g A) ≫
        (pullbackFunctor (ringedSpaceHom f')).map
          (eqToHom (congrArg (baseAlgebra g A).piece (by ring : (0 : ℤ) = 0 * d))) := by
  refine (cancel_epi (pullbackUnitComparison (ringedSpaceHom (f' ≫ g)))).mp ?_
  have hone : (pullbackFunctor (ringedSpaceHom f')).map
        (SheafOfModules.GradedAlgebra.oneHom (baseAlgebra g A) ≫
          eqToHom (congrArg (baseAlgebra g A).piece (by ring : (0 : ℤ) = 0 * d))) =
      pullbackUnitComparison (ringedSpaceHom f') ≫
        (DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f') (baseAlgebra g A) ≫
          (pullbackFunctor (ringedSpaceHom f')).map
            (eqToHom (congrArg (baseAlgebra g A).piece (by ring : (0 : ℤ) = 0 * d)))) :=
    map_comp_eqToHom_of_map_eq _ _ _
      (DCAG.PullbackStrictUnit.pullbackUnitComparison_comp_pullbackOne
        (ringedSpaceHom f') (baseAlgebra g A)).symm
  calc
    _ = (pullbackFunctor (ringedSpaceHom (f' ≫ g))).map
          (SheafOfModules.GradedAlgebra.oneHom A ≫
            eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
          compComparison f' g (A.piece (0 * d)) := by
      rw [Functor.map_comp, ← DCAG.PullbackStrictUnit.pullbackUnitComparison_comp_pullbackOne]
      simp only [Category.assoc]
    _ = compComparison f' g (𝟙_ _) ≫ (pullbackFunctor (ringedSpaceHom f')).map
          ((pullbackFunctor (ringedSpaceHom g)).map (SheafOfModules.GradedAlgebra.oneHom A ≫
            eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d)))) :=
      (compComparison_naturality f' g _).symm
    _ = _ := by
      have h := (pullbackFunctor (ringedSpaceHom f')).map_comp
        (pullbackUnitComparison (ringedSpaceHom g))
        (SheafOfModules.GradedAlgebra.oneHom (baseAlgebra g A) ≫
          eqToHom (congrArg (baseAlgebra g A).piece (by ring : (0 : ℤ) = 0 * d)))
      rw [baseChange_oneHom_gamma, ← compComparison_unit f' g]
      refine (congrArg _ (h.trans (congrArg _ hone))).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

namespace Twisting

/-- The component of degree `i` of the map `ψ` for `(S, 𝒜)` over `g ∘ f'` given by a map `ψ'` for
`(S', g^*𝒜)` over `f'`. -/
def baseChangeUpApp (χ : Twisting f' (baseAlgebra g A) d L) (i : ℤ) :
    (pullbackFunctor (ringedSpaceHom (f' ≫ g))).obj (A.piece (i * d)) ⟶ (laurent L).piece i :=
  compComparison f' g (A.piece (i * d)) ≫ χ.app i

/-- The component of degree `i` of the map `ψ'` for `(S', g^*𝒜)` over `f'` given by a map `ψ` for
`(S, 𝒜)` over `g ∘ f'`. -/
def baseChangeDownApp (ψ : Twisting (f' ≫ g) A d L) (i : ℤ) :
    (pullbackFunctor (ringedSpaceHom f')).obj
        ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece (i * d))) ⟶ (laurent L).piece i :=
  inv (compComparison f' g (A.piece (i * d))) ≫ ψ.app i

/-- The map `ψ` for `(S, 𝒜)` over `g ∘ f'` given by a map `ψ'` for `(S', g^*𝒜)` over `f'`. -/
def baseChangeUp (χ : Twisting f' (baseAlgebra g A) d L) :
    Twisting (f' ≫ g) A d L where
  app i := baseChangeUpApp g f' A d χ i
  app_mul i j := by
    rw [laurent_mulSheaf_eq]
    refine (baseChange_app_mul_iff g f' A d i j
      (baseMul g A (i * d) (j * d) ≫
        eqToHom (congrArg (baseAlgebra g A).piece
          (by ring : i * d + j * d = (i + j) * d)))
      (pullbackTensorComparison_comp_baseMul_comp_eqToHom g A d i j) (fun n ↦ χ.app n)).mp ?_
    · have h := χ.app_mul i j
      rw [laurent_mulSheaf_eq] at h
      exact h
  app_one :=
    (congrArg (fun z ↦ DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom (f' ≫ g)) A ≫ z)
        (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun z ↦ z ≫ χ.app 0) (baseChange_pullbackOne g f' A d)).trans
          ((Category.assoc _ _ _).trans χ.app_one)))

/-- The components of `ψ` are those of `ψ'` composed with the canonical isomorphism. -/
@[simp] theorem baseChangeUp_app (χ : Twisting f' (baseAlgebra g A) d L) (i : ℤ) :
    (χ.baseChangeUp g f' A d).app i = compComparison f' g (A.piece (i * d)) ≫ χ.app i := rfl

/-- The map `ψ'` for `(S', g^*𝒜)` over `f'` given by a map `ψ` for `(S, 𝒜)` over `g ∘ f'`. -/
def baseChangeDown (ψ : Twisting (f' ≫ g) A d L) :
    Twisting f' (baseAlgebra g A) d L where
  app i := baseChangeDownApp g f' A d ψ i
  app_mul i j := by
    rw [laurent_mulSheaf_eq]
    refine (baseChange_app_mul_iff g f' A d i j
      (baseMul g A (i * d) (j * d) ≫
        eqToHom (congrArg (baseAlgebra g A).piece
          (by ring : i * d + j * d = (i + j) * d)))
      (pullbackTensorComparison_comp_baseMul_comp_eqToHom g A d i j)
      (fun n ↦ baseChangeDownApp g f' A d ψ n)).mpr ?_
    · have h := ψ.app_mul i j
      rw [laurent_mulSheaf_eq] at h
      simp only [baseChangeDownApp, IsIso.hom_inv_id_assoc]
      exact h
  app_one :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z ↦ z ≫ baseChangeDownApp g f' A d ψ 0)
          (baseChange_pullbackOne g f' A d).symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun z ↦ DCAG.PullbackGradedAlgebra.pullbackOne
                (ringedSpaceHom (f' ≫ g)) A ≫ z)
              ((Category.assoc _ _ _).trans
                (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom (f' ≫ g))).map
                    (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ z)
                  (IsIso.hom_inv_id_assoc (compComparison f' g (A.piece (0 * d)))
                    (ψ.app 0))))).trans
            ψ.app_one)))

/-- The components of `ψ'` are those of `ψ` composed with the inverse of the canonical
isomorphism. -/
@[simp] theorem baseChangeDown_app (ψ : Twisting (f' ≫ g) A d L) (i : ℤ) :
    (ψ.baseChangeDown g f' A d).app i =
      inv (compComparison f' g (A.piece (i * d))) ≫ ψ.app i := rfl

/-- For an invertible module `L` on `T`, the maps `ψ'` for `(S', g^*𝒜)` over `f'` correspond to the
maps `ψ` for `(S, 𝒜)` over `g ∘ f'`. -/
def baseChangeEquiv :
    Twisting f' (baseAlgebra g A) d L ≃ Twisting (f' ≫ g) A d L where
  toFun χ := χ.baseChangeUp g f' A d
  invFun ψ := ψ.baseChangeDown g f' A d
  left_inv χ := Twisting.ext fun i ↦ by
    simp only [baseChangeDown_app, baseChangeUp_app]
    exact IsIso.inv_hom_id_assoc (compComparison f' g (A.piece (i * d))) (χ.app i)
  right_inv ψ := Twisting.ext fun i ↦ by
    simp only [baseChangeUp_app, baseChangeDown_app]
    exact IsIso.hom_inv_id_assoc (compComparison f' g (A.piece (i * d))) (ψ.app i)

end Twisting

/-! ### Base change of a quadruple -/

namespace Quadruple

/-- The quadruple for `(S, 𝒜)` over `g ∘ f'` given by a quadruple for `(S', g^*𝒜)` over `f'`. -/
def baseChangeUp (P : Quadruple f' (baseAlgebra g A) d) :
    Quadruple (f' ≫ g) A d where
  L := P.L
  isInvertible := P.isInvertible
  twisting := P.twisting.baseChangeUp g f' A d
  epi_app_one :=
    epi_comp' (f := compComparison f' g (A.piece (1 * d))) inferInstance P.epi_app_one

/-- The invertible module does not change. -/
@[simp] theorem baseChangeUp_L (P : Quadruple f' (baseAlgebra g A) d) :
    (P.baseChangeUp g f' A d).L = P.L := rfl

/-- The components of the map `ψ` of the quadruple given by base change. -/
@[simp] theorem baseChangeUp_twisting_app (P : Quadruple f' (baseAlgebra g A) d) (i : ℤ) :
    (P.baseChangeUp g f' A d).twisting.app i =
      compComparison f' g (A.piece (i * d)) ≫ P.twisting.app i := rfl

/-- The quadruple for `(S', g^*𝒜)` over `f'` given by a quadruple for `(S, 𝒜)` over `g ∘ f'`. -/
def baseChangeDown (P : Quadruple (f' ≫ g) A d) :
    Quadruple f' (baseAlgebra g A) d where
  L := P.L
  isInvertible := P.isInvertible
  twisting := P.twisting.baseChangeDown g f' A d
  epi_app_one :=
    epi_comp' (f := inv (compComparison f' g (A.piece (1 * d)))) inferInstance P.epi_app_one

/-- The invertible module does not change. -/
@[simp] theorem baseChangeDown_L (P : Quadruple (f' ≫ g) A d) :
    (P.baseChangeDown g f' A d).L = P.L := rfl

/-- The components of the map `ψ'` of the quadruple given by base change. -/
@[simp] theorem baseChangeDown_twisting_app (P : Quadruple (f' ≫ g) A d) (i : ℤ) :
    (P.baseChangeDown g f' A d).twisting.app i =
      inv (compComparison f' g (A.piece (i * d))) ≫ P.twisting.app i := rfl

/-- The two maps between quadruples are inverse to one another, first identity. -/
theorem baseChangeDown_baseChangeUp (P : Quadruple f' (baseAlgebra g A) d) :
    (P.baseChangeUp g f' A d).baseChangeDown g f' A d = P :=
  Quadruple.ext rfl fun i ↦ heq_of_eq (by
    simp only [baseChangeDown_twisting_app, baseChangeUp_twisting_app]
    exact IsIso.inv_hom_id_assoc (compComparison f' g (A.piece (i * d))) (P.twisting.app i))

/-- The two maps between quadruples are inverse to one another, second identity. -/
theorem baseChangeUp_baseChangeDown (P : Quadruple (f' ≫ g) A d) :
    (P.baseChangeDown g f' A d).baseChangeUp g f' A d = P :=
  Quadruple.ext rfl fun i ↦ heq_of_eq (by
    simp only [baseChangeDown_twisting_app, baseChangeUp_twisting_app]
    exact IsIso.hom_inv_id_assoc (compComparison f' g (A.piece (i * d))) (P.twisting.app i))

/-- Two quadruples are strictly equivalent if and only if their images under base change are. -/
theorem strictlyEquivalent_baseChangeUp_iff {P Q : Quadruple f' (baseAlgebra g A) d} :
    StrictlyEquivalent (P.baseChangeUp g f' A d) (Q.baseChangeUp g f' A d) ↔
      StrictlyEquivalent P Q := by
  rw [strictlyEquivalent_iff_exists_hom, strictlyEquivalent_iff_exists_hom]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n ↦ ?_⟩
    refine (cancel_epi (compComparison f' g (A.piece (n * d)))).mp ?_
    exact (Category.assoc _ _ _).symm.trans (hc n)
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n ↦ ?_⟩
    exact (Category.assoc _ _ _).trans
      (congrArg (fun z ↦ compComparison f' g (A.piece (n * d)) ≫ z) (hc n))

/-- Base change in the other direction preserves strict equivalence. -/
theorem strictlyEquivalent_baseChangeDown {P Q : Quadruple (f' ≫ g) A d}
    (h : StrictlyEquivalent P Q) :
    StrictlyEquivalent (P.baseChangeDown g f' A d) (Q.baseChangeDown g f' A d) := by
  refine (strictlyEquivalent_baseChangeUp_iff g f' A d).mp ?_
  rw [baseChangeUp_baseChangeDown, baseChangeUp_baseChangeDown]
  exact h

/-- Base change of quadruples commutes with the pullback along a morphism of test schemes. -/
theorem baseChangeUp_pullback (P : Quadruple f' (baseAlgebra g A) d) (k : T₂ ⟶ T) :
    (P.baseChangeUp g f' A d).pullback k = (P.pullback k).baseChangeUp g (k ≫ f') A d :=
  Quadruple.ext rfl fun i ↦ heq_of_eq (by
    simp only [Quadruple.pullback_twisting_app, Twisting.pullbackApp,
      Quadruple.baseChangeUp_twisting_app]
    refine Eq.trans (congrArg (fun z ↦ compComparison k (f' ≫ g) (A.piece (i * d)) ≫
      z ≫ laurentPullback k P.L i)
      (CategoryTheory.Functor.map_comp (pullbackFunctor (ringedSpaceHom k))
        (compComparison f' g (A.piece (i * d))) (P.twisting.app i))) ?_
    refine Eq.trans (congrArg (fun z ↦ compComparison k (f' ≫ g) (A.piece (i * d)) ≫ z)
      (Category.assoc _ _ _)) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun z ↦ z ≫ ((pullbackFunctor (ringedSpaceHom k)).map
        (P.twisting.app i) ≫ laurentPullback k P.L i))
      (compComparison_assoc k f' g (A.piece (i * d))).symm) ?_
    exact Category.assoc _ _ _)

end Quadruple

end Twist

/-! ### The base-change map on `F_d`, and the fibre product -/

section FdLevel

open CategoryTheory.Limits

variable (g : S' ⟶ S)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)

/-- The map `F'_d(T) ⟶ F_d(T)`. It sends the class of a quadruple over `f'` to the class of the
corresponding quadruple over `g ∘ f'`. -/
def Fd.baseChangeUp {T : Scheme.{u}} (ξ : Fd (baseAlgebra g A) d T) : Fd A d T :=
  ⟨ξ.1 ≫ g,
    Quotient.map (fun P : Quadruple ξ.1 (baseAlgebra g A) d ↦ P.baseChangeUp g ξ.1 A d)
      (fun _ _ h ↦ (Quadruple.strictlyEquivalent_baseChangeUp_iff g ξ.1 A d).mpr h) ξ.2⟩

/-- The morphism to `S` of the image is the composite with `g`. -/
@[simp] theorem Fd.baseChangeUp_fst {T : Scheme.{u}} (ξ : Fd (baseAlgebra g A) d T) :
    (Fd.baseChangeUp g A d ξ).1 = ξ.1 ≫ g := rfl

/-- The value of the map on the class of a quadruple. -/
@[simp] theorem Fd.baseChangeUp_mk {T : Scheme.{u}} (f' : T ⟶ S')
    (P : Quadruple f' (baseAlgebra g A) d) :
    Fd.baseChangeUp g A d (Fd.mk f' P) = Fd.mk (f' ≫ g) (P.baseChangeUp g f' A d) := rfl

/-- The element of `F'_d(T)` over `f'` given by a class of quadruples for `(S, 𝒜)` over `g ∘ f'`. -/
def Fd.baseChangeDownQ {T : Scheme.{u}} (f' : T ⟶ S')
    (q : Quotient (Quadruple.setoid (f' ≫ g) A d)) : Fd (baseAlgebra g A) d T :=
  ⟨f', Quotient.map (fun P : Quadruple (f' ≫ g) A d ↦ P.baseChangeDown g f' A d)
      (fun _ _ h ↦ Quadruple.strictlyEquivalent_baseChangeDown g f' A d h) q⟩

/-- The morphism to `S'` of this element is `f'`. -/
@[simp] theorem Fd.baseChangeDownQ_fst {T : Scheme.{u}} (f' : T ⟶ S')
    (q : Quotient (Quadruple.setoid (f' ≫ g) A d)) :
    (Fd.baseChangeDownQ g A d f' q).1 = f' := rfl

/-- The two maps between classes are inverse to one another, first identity. -/
theorem Fd.baseChangeUp_baseChangeDownQ {T : Scheme.{u}} (f' : T ⟶ S')
    (q : Quotient (Quadruple.setoid (f' ≫ g) A d)) :
    Fd.baseChangeUp g A d (Fd.baseChangeDownQ g A d f' q) = ⟨f' ≫ g, q⟩ := by
  induction q using Quotient.ind with
  | _ P => exact congrArg (Fd.mk (f' ≫ g)) (Quadruple.baseChangeUp_baseChangeDown g f' A d P)

/-- The two maps between classes are inverse to one another, second identity. -/
theorem Fd.baseChangeDownQ_baseChangeUp {T : Scheme.{u}} (ξ : Fd (baseAlgebra g A) d T) :
    Fd.baseChangeDownQ g A d ξ.1 (Fd.baseChangeUp g A d ξ).2 = ξ := by
  obtain ⟨f', q⟩ := ξ
  induction q using Quotient.ind with
  | _ P => exact congrArg (Fd.mk f') (Quadruple.baseChangeDown_baseChangeUp g f' A d P)

/-- The map `F'_d(T) ⟶ F_d(T)` is natural in `T`. -/
theorem Fd.baseChangeUp_pullback {T T₃ : Scheme.{u}} (k : T₃ ⟶ T)
    (ξ : Fd (baseAlgebra g A) d T) :
    Fd.baseChangeUp g A d (Fd.pullback k ξ) = Fd.pullback k (Fd.baseChangeUp g A d ξ) := by
  obtain ⟨f', q⟩ := ξ
  induction q using Quotient.ind with
  | _ P => exact (congrArg (Fd.mk ((k ≫ f') ≫ g))
      (Quadruple.baseChangeUp_pullback g f' A d P k)).symm

end FdLevel

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineCechSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.IsTensorProduct
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelDescent

public import SchemeTheory.Descent.BigSiteColimits.AffineLocallySpannedDischarge

/-!
# The degree-zero data of the Amitsur complex of a covering family

The sheaf condition for a covering family `{Yᵢ ⟶ T}` with values in a presheaf of modules whose
sections are computed by base change is degree-zero exactness of the Amitsur complex of the
*product* of the coefficient rings of the members:
`PresheafOfModules.isSheafFor_ofArrows_of_amitsurDiff₀` asks for a faithfully flat algebra `Sa`
over the ring `A` acting on the sections over `T`, an identification of `Sa ⊗[A] N(T)` with the
product of the sections over the members, an injection of `Sa ⊗[A] (Sa ⊗[A] N(T))` into the
product of the sections over a family of objects mapping to pairs of members, and the equation
identifying the degree-zero Amitsur differential with the difference of the two restrictions.

This file produces all four from the member-wise base-change comparisons, with `Sa` the product
`∀ i, Bᵢ` of the coefficient rings.  Two observations make it mechanical.

*The product splits off.*  A finite product of rings base changes a module into the product of its
base changes (`TensorProduct.piRight` conjugated by `TensorProduct.comm`), so
`Sa ⊗[A] N(T) ≃ ∀ i, Bᵢ ⊗[A] N(T)` and, applying the same identification twice and reassociating,
`Sa ⊗[A] (Sa ⊗[A] N(T)) ≃ ∀ i j, (Bᵢ ⊗[A] Bⱼ) ⊗[A] N(T)`.  Both identifications take a pure tensor
to the expected coordinate expression definitionally, so the degree-zero Amitsur differential,
whose value on a pure tensor is a difference of two pure tensors, is read off coordinatewise.

*The comparison at a pair is determined, not chosen.*  A base-change comparison `Bᵢ ⊗[A] N(T) ≃
N(Yᵢ)` which is `Bᵢ`-linear and takes `1 ⊗ₜ n` to the restriction of `n` takes `b ⊗ₜ n` to
`b • (restriction of n)`, because `b ⊗ₜ n = b • (1 ⊗ₜ n)`.  So restricting it further along a
morphism into `Yᵢ` is forced: restriction is semilinear along the induced map of coefficient
rings, and the composite restriction is the restriction along the composite.  Nothing therefore
has to be assumed of the comparisons beyond their linearity and their value on `1 ⊗ₜ n`, and the
two "slot" equations `hnat₁` and `hnat₂` below — which is where the index order and the signs of
the Amitsur differential could go wrong — are theorems rather than hypotheses.

The coefficient ring of a pair is not assumed to be `Bᵢ ⊗[A] Bⱼ` on the nose: it is a ring `D`
with `Algebra.IsPushout A Bᵢ Bⱼ D`, which is what the ring of global functions on a fibre product
of affine objects satisfies.  The statement is for one pair at a time, so that the two algebra
structures `Algebra Bᵢ D` and `Algebra Bⱼ D` are on two different type variables; stated for a
whole family at once they would collide on the diagonal and leave instance search with a diamond.

The second half of the file supplies that data on the slices of the fppf site associated with a
category fibred in groupoids over a big fppf category of schemes, for the cokernel of a presenting
morphism computed in presheaves of modules.  Over an affine object covered by a finite family of
affine objects whose image in schemes is an fppf covering family, the coefficient rings are the
rings of global functions on the underlying schemes, the base change of the sections over the
object covered along a member is its sections over that member, the ring of global functions on a
fibre product of two members is the tensor product of their rings, and the product of the rings of
the members is faithfully flat.  So the sheaf condition for such a family holds; and a covering
family of affine objects which is not assumed flat is reduced to that case by refinement.  Both of
the hypotheses of
`AlgebraicGeometry.FibredSite.surjective_val_app_of_isSheafFor_affine_of_isColimit` are then
discharged, and a presenting morphism of a presentation is surjective on the sections over an
affine object.

## Main results

* `PresheafOfModules.restrictₛₗ_baseChange_tmul`: **restricting a base-change comparison along a
  morphism is the comparison over the target read through the induced map of coefficient rings**,
  which is where every slot equation of this file comes from.
* `PresheafOfModules.exists_pairBaseChange`: **the sections over an object mapping to two members
  of a family receive the base change of the sections over the base along the tensor product of
  the two coefficient rings**, injectively and compatibly with the two restrictions, as soon as
  the coefficient ring of that object is a pushout of the two.
* `PresheafOfModules.exists_amitsurDiff₀_data`: **the four pieces of degree-zero Amitsur data for
  a finite covering family**, from the member-wise base-change comparisons and the pairwise
  comparisons of the preceding result: an additive equivalence onto the product of the sections
  over the members carrying `1 ⊗ₜ n` to the restrictions of `n`, an injection of the next term of
  the complex into the product of the sections over the pairwise objects, and the identification
  of the degree-zero Amitsur differential with the difference of the two restrictions.

## Implementation notes

The comparisons are `Module`-linear equivalences where linearity is used and additive maps where
it is not: `PresheafOfModules.exists_amitsurDiff₀_data` consumes the member-wise comparisons as
additive equivalences and the pairwise ones as injective additive maps, since the base change
along the product is a module over the product while each factor's base change is a module over
that factor, and no single ring is available over which one linear comparison could be stated.

The module structures over the rings of global functions on the slices are introduced as
`let`-bound local definitions rather than through an auxiliary statement taking them as instance
arguments: an instance argument for the action of the ring of global functions on a module of
sections is opaque, and the sections of a presheaf of modules carry their own action over the ring
of sections of the coefficient sheaf of rings, which the two being definitionally the same ring
does not reconcile once one of them is a variable.  For the same reason the underlying schemes are
written out rather than abbreviated: a `let`-bound scheme is lifted into an auxiliary definition
together with the module structures mentioning it, and the lifting does not survive the kernel.

No instance is created.  Every ring acting on a module of sections is an instance argument, and
the equations identifying the `algebraMap` of an algebra structure with a map of coefficient
rings are hypotheses, so that a caller supplies the structures its own consumers are stated for.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 06WV](https://stacks.math.columbia.edu/tag/06WV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe y z v w u t

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{z}}

/-- **Restricting a base-change comparison along a morphism is the comparison over the target
read through the induced map of coefficient rings.**

If the sections over `U` are the base change of the sections over `T` along `A → BU` by a
comparison taking `1 ⊗ₜ n` to the restriction of `n`, then that comparison takes `b ⊗ₜ n` to
`b • (restriction of n)`, because `b ⊗ₜ n = b • (1 ⊗ₜ n)`.  So its restriction along `h : W ⟶ U`
is determined by how restriction along `h` moves the action: if restriction along `h` is
semilinear along a map `φ : BU → BW`, as it is whenever `φ` is the induced map of coefficient
rings, then restricting the comparison over `U` along `h` is the comparison over `W` precomposed
with `φ` in the ring slot.

Nothing is asked of `φ` beyond the semilinearity `hφ`: the computation never multiplies two of
its values.  This is the step at which every "slot" equation of this file is proved rather than
assumed, for the two projections of a double overlap and for the three projections of a triple
overlap onto the double ones alike. -/
theorem restrictₛₗ_baseChange_tmul {N : PresheafOfModules.{y} R} {T U W : C} (gU : U ⟶ T)
    (h : W ⟶ U) (A BU BW : Type*) [CommRing A] [CommRing BU] [CommRing BW]
    [Module A (N.obj (op T))] [Module BU (N.obj (op U))] [Module BW (N.obj (op W))]
    [Algebra A BU] [Algebra A BW]
    (eU : BU ⊗[A] N.obj (op T) ≃ₗ[BU] N.obj (op U))
    (heU : ∀ n, eU ((1 : BU) ⊗ₜ[A] n) = N.restrictₛₗ gU.op n)
    (eW : BW ⊗[A] N.obj (op T) ≃ₗ[BW] N.obj (op W))
    (heW : ∀ n, eW ((1 : BW) ⊗ₜ[A] n) = N.restrictₛₗ (h ≫ gU).op n)
    (φ : BU → BW)
    (hφ : ∀ (b : BU) (x : N.obj (op U)),
      N.restrictₛₗ h.op (b • x) = φ b • N.restrictₛₗ h.op x)
    (b : BU) (n : N.obj (op T)) :
    N.restrictₛₗ h.op (eU (b ⊗ₜ[A] n)) = eW (φ b ⊗ₜ[A] n) := by
  have h1 : eU (b ⊗ₜ[A] n) = b • N.restrictₛₗ gU.op n := by
    rw [← heU n, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, hφ, N.restrictₛₗ_restrictₛₗ_op, ← heW n, ← map_smul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

/-- **The sections over an object mapping to two members of a family receive the base change of
the sections over the base along the tensor product of the two coefficient rings**, injectively,
and compatibly with the restrictions along the two morphisms.

Let `g₁ : Y₁ ⟶ T` and `g₂ : Y₂ ⟶ T`, let `q₁ : Pb ⟶ Y₁` and `q₂ : Pb ⟶ Y₂` have equal composites
with them, and let the sections over `T`, `Y₁`, `Y₂` and `Pb` be modules over `A`, `B₁`, `B₂` and
`D`, where `D` is a pushout of `B₁` and `B₂` over `A`.  Given base-change comparisons over the
three objects, the comparison over `Pb` composed with the identification `B₁ ⊗[A] B₂ ≃ D` is the
required injection, and the two restrictions are its values on the two kinds of pure tensor.

This is the step at which the two "slot" equations are proved rather than assumed.  A
`B₁`-linear comparison taking `1 ⊗ₜ n` to the restriction of `n` takes `b ⊗ₜ n` to
`b • (restriction of n)`, restriction along `q₁` is semilinear along `algebraMap B₁ D`, and the
composite restriction is the restriction along the composite; so restricting the comparison over
`Y₁` along `q₁` is the comparison over `Pb` precomposed with `b ⊗ₜ c ↦ algebraMap B₁ D b`, and
symmetrically for `q₂`.  The equality of the two composites is what makes the second computation
land in the same module as the first. -/
theorem exists_pairBaseChange {N : PresheafOfModules.{y} R} {T Y₁ Y₂ Pb : C} (g₁ : Y₁ ⟶ T)
    (g₂ : Y₂ ⟶ T) (q₁ : Pb ⟶ Y₁) (q₂ : Pb ⟶ Y₂) (hq : q₁ ≫ g₁ = q₂ ≫ g₂)
    (A B₁ B₂ D : Type*) [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing D]
    [Algebra A B₁] [Algebra A B₂] [Algebra A D] [Algebra B₁ D] [Algebra B₂ D]
    [IsScalarTower A B₁ D] [IsScalarTower A B₂ D] [Algebra.IsPushout A B₁ B₂ D]
    [Module A (N.obj (op T))] [Module B₁ (N.obj (op Y₁))] [Module B₂ (N.obj (op Y₂))]
    [Module D (N.obj (op Pb))]
    (e₁ : B₁ ⊗[A] N.obj (op T) ≃ₗ[B₁] N.obj (op Y₁))
    (he₁ : ∀ n, e₁ ((1 : B₁) ⊗ₜ[A] n) = N.restrictₛₗ g₁.op n)
    (e₂ : B₂ ⊗[A] N.obj (op T) ≃ₗ[B₂] N.obj (op Y₂))
    (he₂ : ∀ n, e₂ ((1 : B₂) ⊗ₜ[A] n) = N.restrictₛₗ g₂.op n)
    (eP : D ⊗[A] N.obj (op T) ≃ₗ[D] N.obj (op Pb))
    (heP : ∀ n, eP ((1 : D) ⊗ₜ[A] n) = N.restrictₛₗ (q₁ ≫ g₁).op n)
    (hsm₁ : ∀ (b : B₁) (u : N.obj (op Y₁)),
      N.restrictₛₗ q₁.op (b • u) = algebraMap B₁ D b • N.restrictₛₗ q₁.op u)
    (hsm₂ : ∀ (b : B₂) (u : N.obj (op Y₂)),
      N.restrictₛₗ q₂.op (b • u) = algebraMap B₂ D b • N.restrictₛₗ q₂.op u) :
    ∃ f : (B₁ ⊗[A] B₂) ⊗[A] N.obj (op T) →+ N.obj (op Pb),
      Function.Injective f ∧
        (∀ (b : B₁) (n), N.restrictₛₗ q₁.op (e₁ (b ⊗ₜ[A] n)) = f ((b ⊗ₜ[A] (1 : B₂)) ⊗ₜ[A] n)) ∧
          ∀ (b : B₂) (n), N.restrictₛₗ q₂.op (e₂ (b ⊗ₜ[A] n)) = f (((1 : B₁) ⊗ₜ[A] b) ⊗ₜ[A] n) := by
  let ψ : B₁ ⊗[A] B₂ ≃ₗ[A] D :=
    ((Algebra.IsPushout.equiv A B₁ B₂ D).restrictScalars A).toLinearEquiv
  have hψ : ∀ (b : B₁) (c : B₂), ψ (b ⊗ₜ[A] c) = algebraMap B₁ D b * algebraMap B₂ D c :=
    fun b c => Algebra.IsPushout.equiv_tmul A B₁ B₂ D b c
  let F : (B₁ ⊗[A] B₂) ⊗[A] N.obj (op T) ≃+ N.obj (op Pb) :=
    (TensorProduct.congr ψ (LinearEquiv.refl A (N.obj (op T)))).toAddEquiv.trans eP.toAddEquiv
  have hF : ∀ (x : B₁ ⊗[A] B₂) (n : N.obj (op T)), F (x ⊗ₜ[A] n) = eP (ψ x ⊗ₜ[A] n) :=
    fun _ _ => rfl
  refine ⟨F.toAddMonoidHom, F.bijective.1, fun b n => ?_, fun b n => ?_⟩
  · rw [restrictₛₗ_baseChange_tmul g₁ q₁ A B₁ D e₁ he₁ eP heP (algebraMap B₁ D) hsm₁ b n]
    change _ = F ((b ⊗ₜ[A] (1 : B₂)) ⊗ₜ[A] n)
    rw [hF, hψ, map_one, mul_one]
  · rw [restrictₛₗ_baseChange_tmul g₂ q₂ A B₂ D e₂ he₂ eP
      (fun n => (heP n).trans (by rw [hq])) (algebraMap B₂ D) hsm₂ b n]
    change _ = F (((1 : B₁) ⊗ₜ[A] b) ⊗ₜ[A] n)
    rw [hF, hψ, map_one, one_mul]

/-- A finite product of rings base changes a module into the product of its base changes. -/
private noncomputable def piTensorEquiv (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Bi : ι → Type*) [∀ i, CommRing (Bi i)]
    [∀ i, Algebra A (Bi i)] : (∀ i, Bi i) ⊗[A] M ≃ₗ[A] ∀ i, Bi i ⊗[A] M :=
  (TensorProduct.comm A (∀ i, Bi i) M).trans
    ((TensorProduct.piRight A A M Bi).trans
      (LinearEquiv.piCongrRight fun i => TensorProduct.comm A M (Bi i)))

/-- Applying `piTensorEquiv` twice and reassociating splits the second base change of a module
over a finite product of rings coordinatewise over pairs. -/
private noncomputable def pairTensorEquiv (A M : Type*) [CommRing A] [AddCommGroup M]
    [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι] (Bi : ι → Type*)
    [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)] :
    (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] M) ≃ₗ[A] ∀ i j, (Bi i ⊗[A] Bi j) ⊗[A] M :=
  (piTensorEquiv A _ Bi).trans (LinearEquiv.piCongrRight fun i =>
    (TensorProduct.congr (LinearEquiv.refl A (Bi i)) (piTensorEquiv A M Bi)).trans
      ((TensorProduct.piRight A A (Bi i) fun j => Bi j ⊗[A] M).trans
        (LinearEquiv.piCongrRight fun j => (TensorProduct.assoc A (Bi i) (Bi j) M).symm)))

/-- The degree-zero Amitsur differential of the product of the coefficient rings is the difference
of the two restrictions, from the coordinate descriptions of the two assembled comparisons alone.

Only additivity of the assembled comparisons `eW` and `eV` is used, and nothing is asked of the
member-wise comparison `e` and the pairwise comparison `f` beyond the two "slot" equations, so
neither has to be a map of modules.  The assembled comparisons of the degree-zero data of
`PresheafOfModules.exists_amitsurDiff₀_data` and of the degree-one data of
`PresheafOfModules.exists_amitsurDiff₁_data` agree in these two degrees and differ only above
them, so both get this computation from here. -/
private theorem amitsurDiff₀_eq_sub_restrictₛₗ {N : PresheafOfModules.{y} R} {T : C}
    {ιi : Type*} {Y : ιi → C} {Pb : ιi → ιi → C} (pr₁ : ∀ i j, Pb i j ⟶ Y i)
    (pr₂ : ∀ i j, Pb i j ⟶ Y j) (A : Type*) [CommRing A] [Module A (N.obj (op T))]
    (Bi : ιi → Type*) [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]
    (e : ∀ i, Bi i ⊗[A] N.obj (op T) → N.obj (op (Y i)))
    (f : ∀ i j, (Bi i ⊗[A] Bi j) ⊗[A] N.obj (op T) → N.obj (op (Pb i j)))
    (eW : (∀ i, Bi i) ⊗[A] N.obj (op T) →+ (∀ i, N.obj (op (Y i))))
    (eV : (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] N.obj (op T)) →+ (∀ i j, N.obj (op (Pb i j))))
    (heW : ∀ (u : ∀ i, Bi i) (m : N.obj (op T)) (i), eW (u ⊗ₜ[A] m) i = e i (u i ⊗ₜ[A] m))
    (heV : ∀ (u v : ∀ i, Bi i) (m : N.obj (op T)) (i j),
      eV (u ⊗ₜ[A] (v ⊗ₜ[A] m)) i j = f i j ((u i ⊗ₜ[A] v j) ⊗ₜ[A] m))
    (hnat₁ : ∀ (i j) (b : Bi i) (n : N.obj (op T)),
      N.restrictₛₗ (pr₁ i j).op (e i (b ⊗ₜ[A] n)) = f i j ((b ⊗ₜ[A] (1 : Bi j)) ⊗ₜ[A] n))
    (hnat₂ : ∀ (i j) (b : Bi j) (n : N.obj (op T)),
      N.restrictₛₗ (pr₂ i j).op (e j (b ⊗ₜ[A] n)) = f i j (((1 : Bi i) ⊗ₜ[A] b) ⊗ₜ[A] n))
    (c : (∀ i, Bi i) ⊗[A] N.obj (op T)) (i j : ιi) :
    eV (Module.Descent.amitsurDiff₀ A (∀ i, Bi i) (N.obj (op T)) c) i j =
      N.restrictₛₗ (pr₁ i j).op (eW c i) - N.restrictₛₗ (pr₂ i j).op (eW c j) := by
  induction c with
  | add c c' hc hc' =>
    rw [map_add, map_add]
    change eV (Module.Descent.amitsurDiff₀ A (∀ i, Bi i) (N.obj (op T)) c) i j +
        eV (Module.Descent.amitsurDiff₀ A (∀ i, Bi i) (N.obj (op T)) c') i j = _
    rw [hc, hc', show eW (c + c') i = eW c i + eW c' i from congrFun (map_add eW c c') i,
      show eW (c + c') j = eW c j + eW c' j from congrFun (map_add eW c c') j, map_add, map_add]
    abel
  | tmul u m =>
    rw [Module.Descent.amitsurDiff₀_tmul, map_sub]
    change eV (u ⊗ₜ[A] ((1 : ∀ i, Bi i) ⊗ₜ[A] m)) i j -
        eV ((1 : ∀ i, Bi i) ⊗ₜ[A] (u ⊗ₜ[A] m)) i j = _
    rw [heV, heV, heW, heW]
    change f i j ((u i ⊗ₜ[A] (1 : Bi j)) ⊗ₜ[A] m) - f i j (((1 : Bi i) ⊗ₜ[A] u j) ⊗ₜ[A] m) =
      N.restrictₛₗ (pr₁ i j).op (e i (u i ⊗ₜ[A] m)) -
        N.restrictₛₗ (pr₂ i j).op (e j (u j ⊗ₜ[A] m))
    rw [hnat₁ i j (u i) m, hnat₂ i j (u j) m]

/-- **The four pieces of degree-zero Amitsur data for a finite covering family**, from the
member-wise base-change comparisons of the sections of a presheaf of modules and the pairwise
comparisons of `PresheafOfModules.exists_pairBaseChange`.

For a finite family `g i : Y i ⟶ T` and objects `Pb i j` mapping to `Y i` and `Y j`, with the
sections over `T` a module over `A` and the sections over `Y i` identified with the base change
along `A → Bᵢ`, the product `∀ i, Bᵢ` is the algebra whose Amitsur complex computes the sheaf
condition for the family.  Its degree-one term is the product of the sections over the members
and its degree-two term injects into the product of the sections over the `Pb i j`, both because
a finite product of rings base changes a module into the product of its base changes; and the
degree-zero differential becomes the difference of the two restrictions.

The conclusion is exactly the four hypotheses `heW`, `heWone`, `heV` and `hd₀` of
`PresheafOfModules.isSheafFor_ofArrows_of_amitsurDiff₀`, so that with faithful flatness of the
product this is the sheaf condition for the family.  Nothing here is a sheaf, nothing is a
scheme, and no topology occurs. -/
theorem exists_amitsurDiff₀_data {N : PresheafOfModules.{y} R} {T : C} {ιi : Type*} [Finite ιi]
    {Y : ιi → C} (g : ∀ i, Y i ⟶ T) {Pb : ιi → ιi → C} (pr₁ : ∀ i j, Pb i j ⟶ Y i)
    (pr₂ : ∀ i j, Pb i j ⟶ Y j) (A : Type*) [CommRing A] [Module A (N.obj (op T))]
    (Bi : ιi → Type*) [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]
    (e : ∀ i, Bi i ⊗[A] N.obj (op T) ≃+ N.obj (op (Y i)))
    (he : ∀ (i) (n : N.obj (op T)), e i ((1 : Bi i) ⊗ₜ[A] n) = N.map (g i).op n)
    (f : ∀ i j, (Bi i ⊗[A] Bi j) ⊗[A] N.obj (op T) →+ N.obj (op (Pb i j)))
    (hf : ∀ i j, Function.Injective (f i j))
    (hnat₁ : ∀ (i j) (b : Bi i) (n : N.obj (op T)),
      N.restrictₛₗ (pr₁ i j).op (e i (b ⊗ₜ[A] n)) = f i j ((b ⊗ₜ[A] (1 : Bi j)) ⊗ₜ[A] n))
    (hnat₂ : ∀ (i j) (b : Bi j) (n : N.obj (op T)),
      N.restrictₛₗ (pr₂ i j).op (e j (b ⊗ₜ[A] n)) = f i j (((1 : Bi i) ⊗ₜ[A] b) ⊗ₜ[A] n)) :
    ∃ (eW : (∀ i, Bi i) ⊗[A] N.obj (op T) →+ (∀ i, N.obj (op (Y i))))
      (eV : (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] N.obj (op T)) →+ (∀ i j, N.obj (op (Pb i j)))),
      Function.Bijective eW ∧
        (∀ (n : N.obj (op T)) (i), eW ((1 : ∀ i, Bi i) ⊗ₜ[A] n) i = N.map (g i).op n) ∧
        Function.Injective eV ∧
          ∀ (c : (∀ i, Bi i) ⊗[A] N.obj (op T)) (i j),
            eV (Module.Descent.amitsurDiff₀ A (∀ i, Bi i) (N.obj (op T)) c) i j =
              N.restrictₛₗ (pr₁ i j).op (eW c i) - N.restrictₛₗ (pr₂ i j).op (eW c j) := by
  classical
  have _ := Fintype.ofFinite ιi
  let Xi := pairTensorEquiv A (N.obj (op T)) Bi
  let eW : (∀ i, Bi i) ⊗[A] N.obj (op T) ≃+ ∀ i, N.obj (op (Y i)) :=
    (piTensorEquiv A (N.obj (op T)) Bi).toAddEquiv.trans (AddEquiv.piCongrRight e)
  have hXi : ∀ (s t : ∀ i, Bi i) (m : N.obj (op T)) (i j : ιi),
      Xi (s ⊗ₜ[A] (t ⊗ₜ[A] m)) i j = (s i ⊗ₜ[A] t j) ⊗ₜ[A] m := fun _ _ _ _ _ => rfl
  have heW : ∀ (s : ∀ i, Bi i) (m : N.obj (op T)) (i : ιi),
      eW (s ⊗ₜ[A] m) i = e i (s i ⊗ₜ[A] m) := fun _ _ _ => rfl
  let eV : (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] N.obj (op T)) →+
      ∀ i j, N.obj (op (Pb i j)) :=
    AddMonoidHom.mk' (fun d i j => f i j (Xi d i j)) fun d d' =>
      funext fun i => funext fun j => by simp only [map_add, Pi.add_apply]
  have heV : ∀ (d : (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] N.obj (op T))) (i j : ιi),
      eV d i j = f i j (Xi d i j) := fun _ _ _ => rfl
  refine ⟨eW.toAddMonoidHom, eV, eW.bijective, fun n i => (heW 1 n i).trans (he i n),
    fun d d' hdd' => ?_,
    fun c i j => amitsurDiff₀_eq_sub_restrictₛₗ pr₁ pr₂ A Bi (fun i => (e i : _ → _))
      (fun i j => (f i j : _ → _)) eW.toAddMonoidHom eV heW
      (fun u v m i j => (heV _ i j).trans (congrArg (f i j) (hXi u v m i j))) hnat₁ hnat₂ c i j⟩
  refine Xi.injective (funext fun i => funext fun j => hf i j ?_)
  rw [← heV, ← heV, hdd']

end PresheafOfModules

end

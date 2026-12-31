/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Varieties/ClosedPointResidue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.JacobsonSpace
public import Preliminaries.CommutativeAlgebra.Jacobson.Nullstellensatz
public import Preliminaries.SetTheory.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Residue fields of closed points after a large field extension

Let `X` be a scheme over a field `k`. After base change to an extension field `K` of sufficiently
large cardinality, the residue field of every closed point of `X_K` is algebraic over `K`. It is
enough that the cardinality of `K` exceeds the size of `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.ClosedPointResidue.residueAlgebraMap`: the canonical map from `K` to the
  residue field at a point of a scheme over `Spec K`.
* `DCAG.AlgebraicGeometry.ClosedPointResidue.IsAlgebraicResidue`: the residue field at a point is
  algebraic over `K`.

## Main results

* `DCAG.AlgebraicGeometry.ClosedPointResidue.isAlgebraicResidue_pullback_fst`: the affine case,
  which follows from [Stacks, Tag 046V].
* `DCAG.AlgebraicGeometry.ClosedPointResidue.isAlgebraicResidue_pullback_opens`: the case of an
  affine open of `X`.
* `DCAG.AlgebraicGeometry.ClosedPointResidue.isAlgebraicResidue_of_mem_closedPoints_of_size_lt`: the
  statement for `K` of cardinality greater than the size of `X`.
* `DCAG.AlgebraicGeometry.ClosedPointResidue.exists_isAlgebraicResidue_of_mem_closedPoints`: there
  is a cardinal such that the statement holds for all `K` of at least this cardinality.
* The theorem
  `exists_cardinal_isAlgebraic_residueField_of_mem_closedPoints_baseChange` in the same namespace:
  [Stacks, Tag 0479], with the algebra structure on the residue field written out.

## References

* [Stacks Project, Tag 0479](https://stacks.math.columbia.edu/tag/0479)
* [Stacks Project, Tag 046V](https://stacks.math.columbia.edu/tag/046V)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry CommRingCat

universe u

namespace DCAG.AlgebraicGeometry.ClosedPointResidue

/-- The canonical homomorphism `K ⟶ κ(y)` to the residue field of a point `y` of a scheme over a
field `K`: the identification of `K` with the residue field of `Spec K` followed by the map of
residue fields. -/
noncomputable def residueAlgebraMap {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) (y : Y) : CommRingCat.of K ⟶ Y.residueField y :=
  letI : (g y).asIdeal.IsPrime := (g y).isPrime
  CommRingCat.ofHom (algebraMap K (g y).asIdeal.ResidueField) ≫
    (Scheme.Spec.residueFieldIso (.of K) (g y)).inv ≫ g.residueFieldMap y

/-- The residue field `κ(y)` of a point `y` of a scheme over a field `K` is algebraic over `K`. -/
def IsAlgebraicResidue {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) (y : Y) : Prop :=
  letI := (residueAlgebraMap g y).hom.toAlgebra
  Algebra.IsAlgebraic K (Y.residueField y)

/-- Let `e : Z ⟶ Y` be a morphism of schemes over a field `K` and `z` a point of `Z`. The canonical
homomorphism `K ⟶ κ(z)` is `K ⟶ κ(e z)` followed by the map of residue fields induced by `e`. -/
lemma residueAlgebraMap_comp {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) (e : Z ⟶ Y) (z : Z) :
    residueAlgebraMap (e ≫ g) z =
      residueAlgebraMap g (e z) ≫ e.residueFieldMap z := by
  let _ : (g (e z)).asIdeal.IsPrime := (g (e z)).isPrime
  change CommRingCat.ofHom (algebraMap K (g (e z)).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (.of K) (g (e z))).inv ≫
        (e ≫ g).residueFieldMap z =
    CommRingCat.ofHom (algebraMap K (g (e z)).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (.of K) (g (e z))).inv ≫
        g.residueFieldMap (e z) ≫ e.residueFieldMap z
  rw [Scheme.residueFieldMap_comp]

/-- Algebraicity over `K` transfers along an isomorphism of rings under `K`. -/
private lemma isAlgebraic_iff_of_comp_eq {K : Type u} [Field K] {A B : CommRingCat.{u}}
    [Algebra K A] (g : CommRingCat.of K ⟶ B) (e : A ≅ B)
    (h : CommRingCat.ofHom (algebraMap K A) ≫ e.hom = g) :
    letI := g.hom.toAlgebra
    Algebra.IsAlgebraic K A ↔ Algebra.IsAlgebraic K B := by
  let _ := g.hom.toAlgebra
  have hcomm : ∀ x : K, e.commRingCatIsoToRingEquiv (algebraMap K A x) = algebraMap K B x :=
    fun x ↦ congrArg (fun ψ : CommRingCat.of K ⟶ B ↦ ψ.hom x) h
  exact (AlgEquiv.ofRingEquiv hcomm).isAlgebraic_iff

/-- The image of a closed point under an isomorphism of schemes is closed. -/
private lemma isClosed_singleton_hom_apply {X Y : Scheme.{u}} (e : X ≅ Y) {x : X}
    (hx : IsClosed ({x} : Set X)) : IsClosed ({e.hom x} : Set Y) := by
  simpa using (e.hom.homeomorph.isClosedEmbedding.isClosed_iff_image_isClosed
    (s := ({x} : Set _))).mp hx

/-- Let `e : Z ⟶ Y` be a morphism of schemes over a field `K` which induces an isomorphism of
residue fields at a point `z` of `Z`. The residue field at `z` is algebraic over `K` if and only if
the one at `e z` is. -/
lemma isAlgebraicResidue_comp_iff {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) (e : Z ⟶ Y) (z : Z) [IsIso (e.residueFieldMap z)] :
    IsAlgebraicResidue (e ≫ g) z ↔ IsAlgebraicResidue g (e z) := by
  let _ := (residueAlgebraMap g (e z)).hom.toAlgebra
  exact (isAlgebraic_iff_of_comp_eq _ (asIso (e.residueFieldMap z))
    (residueAlgebraMap_comp g e z).symm).symm

/-- Let `Y` and `Z` be schemes over a field `K` and `e : Z ⟶ Y` a morphism over `K` which induces an
isomorphism of residue fields at a point `z` of `Z`. The residue field at `z` is algebraic over `K`
if and only if the one at `e z` is. -/
lemma isAlgebraicResidue_iff_of_comp_eq {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (gY : Y ⟶ Spec (.of K)) (gZ : Z ⟶ Spec (.of K)) (e : Z ⟶ Y)
    (he : e ≫ gY = gZ) (z : Z) [IsIso (e.residueFieldMap z)] :
    IsAlgebraicResidue gZ z ↔ IsAlgebraicResidue gY (e z) := by
  subst he
  exact isAlgebraicResidue_comp_iff gY e z

/-- Let `T` be an algebra over a field `K` and `q` a prime of `T`. The canonical homomorphism from
`K` to the residue field of the scheme `Spec T` at `q` is the structure map of the residue field of
the prime `q`, up to the identification of the two residue fields. -/
lemma residueAlgebraMap_specMap (K T : Type u) [Field K] [CommRing T] [Algebra K T]
    (q : Spec (CommRingCat.of T)) [q.asIdeal.IsPrime] :
    residueAlgebraMap (Spec.map (CommRingCat.ofHom (algebraMap K T))) q =
      CommRingCat.ofHom (algebraMap K q.asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso (CommRingCat.of T) q).inv := by
  let φ : CommRingCat.of K ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap K T)
  let b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of K) := Spec.map φ
  let _ : (b q).asIdeal.IsPrime := (b q).isPrime
  calc residueAlgebraMap b q
      = (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          (Spec (CommRingCat.of K)).presheaf.germ ⊤ (b q) (by simp) ≫
          (Spec (CommRingCat.of K)).residue (b q) ≫ b.residueFieldMap q :=
        congrArg (· ≫ b.residueFieldMap q)
          (Scheme.Spec.algebraMap_residueFieldIso_inv (CommRingCat.of K) (b q))
    _ = (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ b.appTop ≫
          (Spec (CommRingCat.of T)).presheaf.germ ⊤ q (by simp) ≫
          (Spec (CommRingCat.of T)).residue q := by
        rw [Scheme.residue_residueFieldMap, Scheme.Hom.germ_stalkMap_assoc]
        simp
    _ = φ ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫
          (Spec (CommRingCat.of T)).presheaf.germ ⊤ q (by simp) ≫
          (Spec (CommRingCat.of T)).residue q :=
        congrArg (· ≫ (Spec (CommRingCat.of T)).presheaf.germ ⊤ q (by simp) ≫
            (Spec (CommRingCat.of T)).residue q)
          (Scheme.ΓSpecIso_inv_naturality φ).symm
    _ = φ ≫ (CommRingCat.ofHom (algebraMap T q.asIdeal.ResidueField) ≫
          (Scheme.Spec.residueFieldIso (CommRingCat.of T) q).inv) :=
        congrArg (φ ≫ ·) (Scheme.Spec.algebraMap_residueFieldIso_inv (CommRingCat.of T) q).symm
    _ = _ := by
        rw [IsScalarTower.algebraMap_eq K T q.asIdeal.ResidueField, CommRingCat.ofHom_comp]
        exact (Category.assoc φ _ _).symm

/-- Let `T` be an algebra over a field `K` and `q` a prime of `T`. If the residue field of the prime
`q` is algebraic over `K`, then so is the residue field of the scheme `Spec T` at `q`. -/
lemma isAlgebraicResidue_specMap (K T : Type u) [Field K] [CommRing T] [Algebra K T]
    (q : Spec (CommRingCat.of T)) [q.asIdeal.IsPrime]
    (h : Algebra.IsAlgebraic K q.asIdeal.ResidueField) :
    IsAlgebraicResidue (Spec.map (CommRingCat.ofHom (algebraMap K T))) q := by
  let b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K T))
  let ρ := Scheme.Spec.residueFieldIso (CommRingCat.of T) q
  exact (isAlgebraic_iff_of_comp_eq _ ρ.symm (residueAlgebraMap_specMap K T q).symm).mp h

/-- Let `R` be an algebra over a field `k` and `K / k` an extension of fields with `#R < #K`. The
residue field of every closed point of `Spec K ×_{Spec k} Spec R` is algebraic over `K`. This is
[Stacks, Tag 046V] for schemes. -/
lemma isAlgebraicResidue_pullback_fst (k K R : Type u) [Field k] [Field K] [Algebra k K]
    [CommRing R] [Algebra k R] (hcard : Cardinal.mk R < Cardinal.mk K)
    (x : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) : Scheme.{u}))
    (hx : IsClosed ({x} : Set _)) :
    IsAlgebraicResidue
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        (Spec.map (CommRingCat.ofHom (algebraMap k R)))) x := by
  let T : Type u := TensorProduct k K R
  let ε : pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) ≅ Spec (CommRingCat.of T) :=
    pullbackSpecIso k K R
  let q : Spec (CommRingCat.of T) := ε.hom x
  have hqmax : q.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp (isClosed_singleton_hom_apply ε hx)
  have _ : q.asIdeal.IsPrime := q.isPrime
  have hres : Algebra.IsAlgebraic K (T ⧸ q.asIdeal) :=
    Algebra.isAlgebraic_tensorProduct_quotient_of_card_lt k R K (Cardinal.lift_lt.2 hcard)
      q.asIdeal
  have halg : Algebra.IsAlgebraic K q.asIdeal.ResidueField :=
    Algebra.isAlgebraic_iff_isIntegral.mpr <|
      Algebra.IsIntegral.of_surjective
        (IsScalarTower.toAlgHom K (T ⧸ q.asIdeal) q.asIdeal.ResidueField)
        (Ideal.bijective_algebraMap_quotient_residueField q.asIdeal).2
  exact (isAlgebraicResidue_iff_of_comp_eq _ _ ε.hom
    (pullbackSpecIso_hom_fst' k K R) x).mpr (isAlgebraicResidue_specMap K T q halg)

/-- The canonical isomorphism `V ≅ Spec Γ(X, V)` of an affine open of a `k`-scheme `X` is a
morphism of schemes over `Spec k`. -/
lemma isoSpec_hom_comp_specMap {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) {V : X.Opens} (hV : IsAffineOpen V)
    (hle : V ≤ f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens)) :
    hV.isoSpec.hom ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ V hle) =
      V.ι ≫ f := by
  have hcomp : Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ V hle) =
      Spec.map (f.appLE ⊤ V hle) ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv :=
    Scheme.Spec.map_comp _ _
  have hnat := Scheme.Opens.toSpecΓ_SpecMap_appLE (f := f) (U := ⊤) (V := V) hle
  have htop : (⊤ : (Spec (CommRingCat.of k)).Opens).toSpecΓ ≫
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv =
      (⊤ : (Spec (CommRingCat.of k)).Opens).ι := by
    rw [← Scheme.isoSpec_Spec_inv, Scheme.Opens.toSpecΓ_top, Category.assoc,
      Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
  rw [hV.isoSpec_hom, hcomp]
  calc V.toSpecΓ ≫ Spec.map (f.appLE ⊤ V hle) ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv
      = Scheme.Hom.resLE f ⊤ V hle ≫ (⊤ : (Spec (CommRingCat.of k)).Opens).toSpecΓ ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv :=
        congrArg (fun q ↦ q ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv) hnat
    _ = Scheme.Hom.resLE f ⊤ V hle ≫ (⊤ : (Spec (CommRingCat.of k)).Opens).ι :=
        congrArg (fun q ↦ Scheme.Hom.resLE f ⊤ V hle ≫ q) htop
    _ = V.ι ≫ f := by simp

/-- Let `V` be an affine open of a scheme `X` over a field `k` and `K / k` an extension of fields
with `#Γ(X, V) < #K`. The residue field of every closed point of the base change of `V` to `K` is
algebraic over `K`. -/
lemma isAlgebraicResidue_pullback_opens {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) {V : X.Opens} (hV : IsAffineOpen V)
    (hcard : Cardinal.mk Γ(X, V) < Cardinal.mk K)
    (y : (pullback (V.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : IsClosed ({y} : Set _)) :
    IsAlgebraicResidue
      (pullback.snd (V.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y := by
  have hle : V ≤ f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens) := by simp
  let _ : Algebra k Γ(X, V) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ V hle).hom.toAlgebra
  let σ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let fR : Spec (CommRingCat.of Γ(X, V)) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, V)))
  have hfV : hV.isoSpec.hom ≫ fR = V.ι ≫ f := isoSpec_hom_comp_specMap f hV hle
  have hY : IsPullback (pullback.fst (V.ι ≫ f) σ ≫ hV.isoSpec.hom)
      (pullback.snd (V.ι ≫ f) σ) fR σ :=
    (IsPullback.of_hasPullback (V.ι ≫ f) σ).of_iso (Iso.refl _) hV.isoSpec (Iso.refl _)
      (Iso.refl _) rfl rfl hfV.symm rfl
  let e₀ := hY.isoIsPullback _ _ (IsPullback.of_hasPullback fR σ)
  let e₁ := e₀ ≪≫ pullbackSymmetry fR σ
  have hsnd : e₁.hom ≫ pullback.fst σ fR = pullback.snd (V.ι ≫ f) σ := by
    calc e₁.hom ≫ pullback.fst σ fR
        = e₀.hom ≫ pullback.snd fR σ := by
          dsimp only [e₁, Iso.trans_hom]
          rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
      _ = pullback.snd (V.ι ≫ f) σ :=
          IsPullback.isoIsPullback_hom_snd _ _ hY (IsPullback.of_hasPullback fR σ)
  exact (isAlgebraicResidue_iff_of_comp_eq _ _ e₁.hom hsnd y).mpr
    (isAlgebraicResidue_pullback_fst k K Γ(X, V) hcard _ (isClosed_singleton_hom_apply e₁ hy))

/-- Let `X` be a scheme over a field `k` and `K / k` an extension of fields whose cardinality is
greater than the size of `X`. The residue field of every closed point of `X_K` is algebraic over
`K`. -/
theorem isAlgebraicResidue_of_mem_closedPoints_of_size_lt
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] (hK : X.size < Cardinal.mk K)
    (x : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hx : x ∈ closedPoints
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})) :
    IsAlgebraicResidue (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) x := by
  let σ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover (fun V : X.affineOpens ↦ (V : X.Opens))
    (iSup_affineOpens_eq_top X)
  let 𝒱 : (pullback f σ).OpenCover := Scheme.Pullback.openCoverOfLeft 𝒰 f σ
  obtain ⟨V, y₀, hy₀⟩ := 𝒱.exists_eq x
  let W : X.affineOpens := V
  let j : (pullback ((W : X.Opens).ι ≫ f) σ : Scheme.{u}) ⟶ pullback f σ :=
    pullback.map ((W : X.Opens).ι ≫ f) σ f σ (W : X.Opens).ι (𝟙 _) (𝟙 _) (by simp) (by simp)
  let y : (pullback ((W : X.Opens).ι ≫ f) σ : Scheme.{u}) := y₀
  have hjy : j y = x := hy₀
  have _ : IsOpenImmersion j := by
    dsimp only [j]
    infer_instance
  have hj : j ≫ pullback.snd f σ = pullback.snd ((W : X.Opens).ι ≫ f) σ := by
    dsimp only [j]
    rw [pullback.lift_snd, Category.comp_id]
  have hyclosed : IsClosed ({y} : Set (pullback ((W : X.Opens).ι ≫ f) σ : Scheme.{u})) :=
    preimage_closedPoints_subset (f := j.base) j.isOpenEmbedding.injective
      j.base.hom.continuous (by simpa [hjy] using hx)
  have hcard : Cardinal.mk Γ(X, (W : X.Opens)) < Cardinal.mk K :=
    (X.mk_sections_le_size W).trans_lt hK
  have h := (isAlgebraicResidue_iff_of_comp_eq _ _ j hj y).mp
    (isAlgebraicResidue_pullback_opens f W.2 hcard y hyclosed)
  rwa [hjy] at h

/-- For every scheme `X` over a field `k` there is a cardinal `κ` such that, for every extension
field `K` of `k` with `#K ≥ κ`, the residue field of every closed point of `X_K` is algebraic over
`K`. -/
theorem exists_isAlgebraicResidue_of_mem_closedPoints
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) :
    ∃ κ : Cardinal.{u}, ∀ (K : Type u) [Field K] [Algebra k K], κ ≤ Cardinal.mk K →
      ∀ x : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}),
        x ∈ closedPoints
            (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) →
          IsAlgebraicResidue
            (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) x :=
  ⟨Order.succ X.size, fun K _ _ hK ↦
    isAlgebraicResidue_of_mem_closedPoints_of_size_lt k X f K
      (lt_of_lt_of_le (Order.lt_succ X.size) hK)⟩

/-- **[Stacks, Tag 0479]** For every scheme `X` over a field `k` there is a cardinal `κ` such that,
for every extension field `K` of `k` with `#K ≥ κ`, the residue field of every closed point of `X_K`
is algebraic over `K`, for the canonical homomorphism from `K` to the residue field. -/
@[stacks 0479 "closed_point_residue_algebraic"]
theorem exists_cardinal_isAlgebraic_residueField_of_mem_closedPoints_baseChange
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    ∃ κ : Cardinal.{u}, ∀ (K : Type u) [Field K] [Algebra k K], κ ≤ Cardinal.mk K →
      ∀ x : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}),
        x ∈ closedPoints
            (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) →
          let p := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
          letI : (p x).asIdeal.IsPrime := (p x).isPrime
          letI := ((CommRingCat.ofHom (algebraMap K (p x).asIdeal.ResidueField)) ≫
            (Scheme.Spec.residueFieldIso (.of K) (p x)).inv ≫
            p.residueFieldMap x).hom.toAlgebra
          Algebra.IsAlgebraic K
            ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) :
              Scheme.{u}).residueField x) :=
  exists_isAlgebraicResidue_of_mem_closedPoints k X f

end DCAG.AlgebraicGeometry.ClosedPointResidue

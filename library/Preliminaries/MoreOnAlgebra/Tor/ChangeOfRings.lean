/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/ChangeOfRingsSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Preliminaries.CommutativeAlgebra.CategoryOfModules.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Descent
import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Change of rings for Tor

Let `A` and `B` be algebras over a commutative ring `R`.  Then `Torᵢ(A, B)` is a module over `A ⊗[R]
B`.  Homomorphisms `R → R'`, `A → A'` and `B → B'` that form commutative squares induce a map
`Torᵢ(A, B) → Torᵢ(A', B')` that is semilinear over `A ⊗[R] B → A' ⊗[R'] B'`.  If the homomorphisms
are flat, then this map is a base change.

## Main definitions

* `TorChangeOfRings.moduleStructure`: the `A ⊗[R] B`-module `Torᵢ(A, B)`.
* `TorChangeOfRings.map`: the map on Tor that homomorphisms of the rings induce.
* `TorChangeOfRings.extensionMap`: its linear extension to `A' ⊗[R'] B'`.

## Main results

* `TorChangeOfRings.isIso_extensionMap_of_flat`: Tor commutes with flat changes of the rings.
* `TorChangeOfRings.isIso_extensionMap_of_flat_algebra`: the case of a fixed base ring.

## Implementation notes

The map on Tor is given on the cycles of `M ⊗ P`, where `P` is a projective resolution of `N`, by a
lift of `N → N'` to resolutions.  Flatness in the first variable is used on cycles and boundaries;
the second variable follows from the symmetry of Tor.

## References

* [Stacks Project, Tag 00M7](https://stacks.math.columbia.edu/tag/00M7)
* [Stacks Project, Tag 00M3](https://stacks.math.columbia.edu/tag/00M3)
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped ChangeOfRings TensorProduct

universe u

/-- The map on homology that a morphism of short complexes of modules induces, on the class of an
element of the kernel. -/
private lemma homologyMap_moduleCatHomologyIso_inv {R : Type u} [CommRing R]
    {S T : ShortComplex (ModuleCat.{u} R)} (φ : S ⟶ T) (z : LinearMap.ker S.g.hom)
    (w : LinearMap.ker T.g.hom) (h : φ.τ₂ z = (w : T.X₂)) :
    ShortComplex.homologyMap φ (S.moduleCatHomologyIso.inv (Submodule.Quotient.mk z)) =
      T.moduleCatHomologyIso.inv (Submodule.Quotient.mk w) := by
  have e (S : ShortComplex (ModuleCat.{u} R)) (z : LinearMap.ker S.g.hom) :
      S.moduleCatHomologyIso.inv (Submodule.Quotient.mk z) =
        S.homologyπ (S.moduleCatCyclesIso.inv z) :=
    (ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π z).symm
  rw [e, e, ← ModuleCat.comp_apply, ShortComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
  rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply]
  have hi (S : ShortComplex (ModuleCat.{u} R)) (z : LinearMap.ker S.g.hom) :
      S.iCycles (S.moduleCatCyclesIso.inv z) = z :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles z
  exact (congrArg φ.τ₂ (hi S z)).trans (h.trans (hi T w).symm)

namespace TorChangeOfRings

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The cycles of degree `i` in `M ⊗ K`. -/
private abbrev cycles (M : ModuleCat.{u} R) (K : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ) :
    Submodule R (M ⊗[R] K.X i) :=
  LinearMap.ker ((K.d i ((ComplexShape.down ℕ).next i)).hom.lTensor M)

/-- The complex `M ⊗ K`. -/
private abbrev tensorComplex (M : ModuleCat.{u} R) (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  (((tensoringLeft _).obj M).mapHomologicalComplex _).obj K

/-- `Torᵢ(M, N)` as the quotient of the cycles in `M ⊗ P` by the boundaries. -/
private def torEquiv {M N : ModuleCat.{u} R} (P : ProjectiveResolution N) (i : ℕ) :
    ((tensorComplex M P.complex).sc i).moduleCatLeftHomologyData.H ≃ₗ[R]
      ((Tor (ModuleCat.{u} R) i).obj M).obj N :=
  (((tensorComplex M P.complex).sc i).moduleCatHomologyIso.symm ≪≫
    (P.isoLeftDerivedObj ((tensoringLeft _).obj M) i).symm).toLinearEquiv

/-- The class of a cycle in `Torᵢ(M, N)`. -/
private def torClass {M N : ModuleCat.{u} R} (P : ProjectiveResolution N) (i : ℕ) :
    cycles M P.complex i →ₗ[R] ((Tor (ModuleCat.{u} R) i).obj M).obj N :=
  (torEquiv P i).toLinearMap ∘ₗ Submodule.mkQ _

private lemma torClass_surjective {M N : ModuleCat.{u} R} (P : ProjectiveResolution N) (i : ℕ) :
    Function.Surjective (torClass (M := M) P i) :=
  (torEquiv P i).surjective.comp (Submodule.mkQ_surjective _)

private lemma torClass_eq_zero_iff {M N : ModuleCat.{u} R} (P : ProjectiveResolution N) (i : ℕ)
    (z : cycles M P.complex i) : torClass P i z = 0 ↔
      ∃ w, (P.complex.d ((ComplexShape.down ℕ).prev i) i).hom.lTensor M w = (z : _) := by
  refine ((torEquiv P i).map_eq_zero_iff).trans ((Submodule.Quotient.mk_eq_zero _).trans ?_)
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩

/-- The maps of `Torᵢ` in both variables on the class of a cycle. -/
private lemma map_torClass {M M' N N' : ModuleCat.{u} R} (P : ProjectiveResolution N)
    (Q : ProjectiveResolution N') (f : M ⟶ M') (g : N ⟶ N') (φ : P.complex ⟶ Q.complex)
    (hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ g) (i : ℕ) (z : cycles M P.complex i)
    (w : cycles M' Q.complex i) (h : TensorProduct.map f.hom (φ.f i).hom z = (w : _)) :
    (((Tor (ModuleCat.{u} R) i).map f).app N ≫ ((Tor (ModuleCat.{u} R) i).obj M').map g)
      (torClass P i z) = torClass Q i w := by
  let F := (tensoringLeft (ModuleCat.{u} R)).obj M'
  let α := (tensoringLeft (ModuleCat.{u} R)).map f
  let χ := (NatTrans.mapHomologicalComplex α _).app P.complex ≫ (F.mapHomologicalComplex _).map φ
  have hχ : TensorProduct.map LinearMap.id (φ.f i).hom ∘ₗ TensorProduct.map f.hom LinearMap.id =
      TensorProduct.map f.hom (φ.f i).hom := by
    rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
  have h₃ := homologyMap_moduleCatHomologyIso_inv
    ((HomologicalComplex.shortComplexFunctor _ _ i).map χ) z w ((LinearMap.congr_fun hχ _).trans h)
  have key : (P.isoLeftDerivedObj ((tensoringLeft _).obj M) i).inv ≫
      (NatTrans.leftDerived α i).app N ≫ (F.leftDerived i).map g =
        (HomologicalComplex.homologyFunctor _ _ i).map χ ≫ (Q.isoLeftDerivedObj F i).inv := by
    rw [P.leftDerived_app_eq α i]
    simp only [χ, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) (ProjectiveResolution.isoLeftDerivedObj_inv_naturality g P Q φ hφ F i)
  exact (ConcreteCategory.congr_hom key _).trans
    (congrArg (Q.isoLeftDerivedObj F i).inv h₃)

variable {ρ : R →+* S}

/-- A lift of a semilinear map to projective resolutions. -/
private structure Lift {N : ModuleCat.{u} R} {N' : ModuleCat.{u} S} (P : ProjectiveResolution N)
    (Q : ProjectiveResolution N') (g : N →ₛₗ[ρ] N') where
  /-- the terms of the lift -/
  app (n : ℕ) : P.complex.X n →ₛₗ[ρ] Q.complex.X n
  /-- the lift commutes with the differentials -/
  comm (i j : ℕ) (x : P.complex.X i) :
    (Q.complex.d i j).hom (app i x) = app j ((P.complex.d i j).hom x)
  /-- the lift commutes with the augmentations -/
  aug (x : P.complex.X 0) : (Q.π.f 0).hom (app 0 x) = g ((P.π.f 0).hom x)

private lemma exists_chainMap_lift {C : Type*} [Category* C] [Abelian C]
    (P Q : ChainComplex C ℕ) [∀ n, Projective (P.X n)] {Y : C}
    (q : Q.X 0 ⟶ Y) [Epi q] (hq : Q.d 1 0 ≫ q = 0)
    (h₀ : (ShortComplex.mk (Q.d 1 0) q hq).Exact)
    (hQ : ∀ n, (ShortComplex.mk (Q.d (n + 2) (n + 1)) (Q.d (n + 1) n)
      (Q.d_comp_d _ _ _)).Exact)
    (f : P.X 0 ⟶ Y) (hf : P.d 1 0 ≫ f = 0) :
    ∃ ψ : P ⟶ Q, ψ.f 0 ≫ q = f := by
  let ψ₀ := Projective.factorThru f q
  have hψ₀ : ψ₀ ≫ q = f := Projective.factorThru_comp _ _
  let ψ₁ := h₀.liftFromProjective (P.d 1 0 ≫ ψ₀) (by simp [hψ₀, hf])
  have hψ₁ : ψ₁ ≫ Q.d 1 0 = P.d 1 0 ≫ ψ₀ := h₀.liftFromProjective_comp _ _
  exact ⟨ChainComplex.mkHom P Q ψ₀ ψ₁ hψ₁ fun n ⟨g, g', w⟩ ↦
    ⟨(hQ n).liftFromProjective (P.d (n + 2) (n + 1) ≫ g') (by simp [w]),
      (hQ n).liftFromProjective_comp _ _⟩, hψ₀⟩

private lemma nonempty_homotopy_zero_of_augmentation {C : Type*} [Category* C] [Abelian C]
    {P Q : ChainComplex C ℕ} [∀ n, Projective (P.X n)] {Y : C}
    (q : Q.X 0 ⟶ Y) (hq : Q.d 1 0 ≫ q = 0)
    (h₀ : (ShortComplex.mk (Q.d 1 0) q hq).Exact)
    (hQ : ∀ n, (ShortComplex.mk (Q.d (n + 2) (n + 1)) (Q.d (n + 1) n)
      (Q.d_comp_d _ _ _)).Exact)
    (f : P ⟶ Q) (hf : f.f 0 ≫ q = 0) : Nonempty (Homotopy f 0) := by
  let s₀ := h₀.liftFromProjective (f.f 0) hf
  have hs₀ : s₀ ≫ Q.d 1 0 = f.f 0 := h₀.liftFromProjective_comp _ _
  let s₁ := (hQ 0).liftFromProjective (f.f 1 - P.d 1 0 ≫ s₀)
    (by simp [Preadditive.sub_comp, hs₀])
  have hs₁ : s₁ ≫ Q.d 2 1 = f.f 1 - P.d 1 0 ≫ s₀ :=
    (hQ 0).liftFromProjective_comp _ _
  refine ⟨Homotopy.mkInductive f s₀ hs₀.symm s₁ (by rw [hs₁]; abel) ?_⟩
  rintro n ⟨g, g', w⟩
  have hz : (f.f (n + 2) - P.d (n + 2) (n + 1) ≫ g') ≫ Q.d (n + 2) (n + 1) = 0 := by
    simp [Preadditive.sub_comp, w]
  refine ⟨(hQ (n + 1)).liftFromProjective _ hz, ?_⟩
  rw [(hQ (n + 1)).liftFromProjective_comp]
  abel

section Lift

variable {M N : ModuleCat.{u} R} {M' N' : ModuleCat.{u} S} {P : ProjectiveResolution N}
  {Q : ProjectiveResolution N'}

private lemma restrict_augmentation (Q : ProjectiveResolution N') (ρ : R →+* S) :
    (ModuleCat.restrictScalars ρ).map (Q.complex.d 1 0) ≫
      (ModuleCat.restrictScalars ρ).map (Q.π.f 0) = 0 := by
  rw [← Functor.map_comp, Q.complex_d_comp_π_f_zero, Functor.map_zero]

private lemma nonempty_lift (P : ProjectiveResolution N) (Q : ProjectiveResolution N')
    (g : N →ₛₗ[ρ] N') : Nonempty (Lift P Q g) := by
  let F := ModuleCat.restrictScalars.{u} ρ
  obtain ⟨ψ, hψ⟩ := exists_chainMap_lift P.complex ((F.mapHomologicalComplex _).obj Q.complex)
    (F.map (Q.π.f 0)) (restrict_augmentation Q ρ) (Q.exact₀.map F)
    (fun n ↦ (Q.exact_succ n).map F) (P.π.f 0 ≫ ModuleCat.semilinearMapAddEquiv ρ N N' g)
    (by exact (P.complex_d_comp_π_f_zero_assoc _).trans Limits.zero_comp)
  exact ⟨fun n ↦ (ModuleCat.semilinearMapAddEquiv ρ _ _).symm (ψ.f n),
    fun i j x ↦ ConcreteCategory.congr_hom (ψ.comm i j) x, fun x ↦ ConcreteCategory.congr_hom hψ x⟩

private lemma Lift.exists_homotopy {g : N →ₛₗ[ρ] N'} (ψ ψ' : Lift P Q g) (i : ℕ) :
    ∃ (s : P.complex.X i →ₛₗ[ρ] Q.complex.X ((ComplexShape.down ℕ).prev i))
      (t : P.complex.X ((ComplexShape.down ℕ).next i) →ₛₗ[ρ] Q.complex.X i),
      ∀ x, ψ.app i x =
        ψ'.app i x + (t ((P.complex.d i _).hom x) + (Q.complex.d _ i).hom (s x)) := by
  let F := ModuleCat.restrictScalars.{u} ρ
  let φ : P.complex ⟶ (F.mapHomologicalComplex _).obj Q.complex :=
    { f n := ModuleCat.semilinearMapAddEquiv ρ _ _ (ψ.app n - ψ'.app n)
      comm' i j _ := by
        ext x
        exact ((map_sub _ _ _).trans (congrArg₂ _ (ψ.comm i j x) (ψ'.comm i j x)) :
          (Q.complex.d i j).hom (ψ.app i x - ψ'.app i x) = _) }
  obtain ⟨h⟩ := nonempty_homotopy_zero_of_augmentation (F.map (Q.π.f 0))
    (restrict_augmentation Q ρ) (Q.exact₀.map F) (fun n ↦ (Q.exact_succ n).map F) φ <| by
      ext x
      exact (map_sub (Q.π.f 0).hom _ _).trans (sub_eq_zero.mpr ((ψ.aug x).trans (ψ'.aug x).symm))
  refine ⟨(ModuleCat.semilinearMapAddEquiv ρ _ _).symm (h.hom i _),
    (ModuleCat.semilinearMapAddEquiv ρ _ _).symm (h.hom _ i), fun x ↦ ?_⟩
  have := ConcreteCategory.congr_hom (h.comm i) x
  rw [← sub_eq_iff_eq_add']
  exact this.trans (add_zero _)

private lemma Lift.map_comm (f : M →ₛₗ[ρ] M') {g : N →ₛₗ[ρ] N'} (ψ : Lift P Q g) (i j : ℕ)
    (x : M ⊗[R] P.complex.X i) :
    (Q.complex.d i j).hom.lTensor M' (TensorProduct.map f (ψ.app i) x) =
      TensorProduct.map f (ψ.app j) ((P.complex.d i j).hom.lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m p => exact congrArg (f m ⊗ₜ[S] ·) (ψ.comm i j p)

/-- The map on cycles that a lift induces. -/
private def Lift.cyclesMap (f : M →ₛₗ[ρ] M') {g : N →ₛₗ[ρ] N'} (ψ : Lift P Q g) (i : ℕ) :
    cycles M P.complex i →ₛₗ[ρ] cycles M' Q.complex i :=
  ((TensorProduct.map f (ψ.app i)).domRestrict _).codRestrict _ fun x ↦ by
    simp [LinearMap.mem_ker, Lift.map_comm, LinearMap.mem_ker.mp x.2]

private lemma Lift.torClass_cyclesMap_eq (f : M →ₛₗ[ρ] M') {g : N →ₛₗ[ρ] N'} (ψ ψ' : Lift P Q g)
    (i : ℕ) (z : cycles M P.complex i) :
    torClass Q i (ψ.cyclesMap f i z) = torClass Q i (ψ'.cyclesMap f i z) := by
  obtain ⟨s, t, h⟩ := ψ.exists_homotopy ψ' i
  rw [← sub_eq_zero, ← map_sub, torClass_eq_zero_iff]
  refine ⟨TensorProduct.map f s z.1, ?_⟩
  have key (x : M ⊗[R] P.complex.X i) : TensorProduct.map f (ψ.app i) x =
      TensorProduct.map f (ψ'.app i) x +
        (TensorProduct.map f t ((P.complex.d i _).hom.lTensor M x) +
          (Q.complex.d _ i).hom.lTensor M' (TensorProduct.map f s x)) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul m p => simp [h, TensorProduct.tmul_add]
  have := key z.1
  rw [LinearMap.mem_ker.mp z.2, map_zero, zero_add] at this
  exact (sub_eq_iff_eq_add'.mpr this).symm

/-- The morphism of resolutions underlying a lift of a linear map. -/
private def Lift.toHom {M' : ModuleCat.{u} R} {Q : ProjectiveResolution M'} {g : N →ₗ[R] M'}
    (ψ : Lift P Q g) : P.complex ⟶ Q.complex where
  f n := ModuleCat.ofHom (ψ.app n)
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ ψ.comm i j x)

private lemma Lift.map_torClass {M₁ N₁ : ModuleCat.{u} R} {Q : ProjectiveResolution N₁}
    (f : M →ₗ[R] M₁) {g : N →ₗ[R] N₁} (ψ : Lift P Q g) (i : ℕ) (z : cycles M P.complex i) :
    (((Tor (ModuleCat.{u} R) i).map (ModuleCat.ofHom f)).app N ≫
      ((Tor (ModuleCat.{u} R) i).obj M₁).map (ModuleCat.ofHom g)) (torClass P i z) =
        torClass Q i (ψ.cyclesMap f i z) :=
  TorChangeOfRings.map_torClass P Q (ModuleCat.ofHom f) (ModuleCat.ofHom g) ψ.toHom
    (ModuleCat.hom_ext (LinearMap.ext ψ.aug)) i z _ rfl

private lemma Lift.torClass_id {Q : ProjectiveResolution N}
    (ψ : Lift P Q (LinearMap.id : N →ₗ[R] N)) (i : ℕ) (z : cycles M P.complex i) :
    torClass Q i (ψ.cyclesMap (LinearMap.id : M →ₗ[R] M) i z) = torClass P i z := by
  rw [← ψ.map_torClass]
  change (((Tor (ModuleCat.{u} R) i).map (𝟙 M)).app N ≫
    ((Tor (ModuleCat.{u} R) i).obj M).map (𝟙 N)) _ = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id, ModuleCat.id_apply]

section Comp

variable {T : Type u} [CommRing T] {σ : S →+* T} {τ : R →+* T} [RingHomCompTriple ρ σ τ]
  {M'' N'' : ModuleCat.{u} T} {L : ProjectiveResolution N''}

/-- The composite of two lifts. -/
private def Lift.comp {g' : N' →ₛₗ[σ] N''} {g : N →ₛₗ[ρ] N'} (ψ' : Lift Q L g')
    (ψ : Lift P Q g) : Lift P L (g'.comp g : N →ₛₗ[τ] N'') where
  app n := (ψ'.app n).comp (ψ.app n)
  comm i j x := by simp [ψ.comm, ψ'.comm]
  aug x := (ψ'.aug _).trans (congrArg g' (ψ.aug x))

private lemma Lift.comp_cyclesMap {g' : N' →ₛₗ[σ] N''} {g : N →ₛₗ[ρ] N'} (ψ' : Lift Q L g')
    (ψ : Lift P Q g) (f' : M' →ₛₗ[σ] M'') (f : M →ₛₗ[ρ] M') (i : ℕ) (z : cycles M P.complex i) :
    (ψ'.comp ψ).cyclesMap (f'.comp f : M →ₛₗ[τ] M'') i z =
      ψ'.cyclesMap f' i (ψ.cyclesMap f i z) := by
  have (x : M ⊗[R] P.complex.X i) :
      TensorProduct.map (f'.comp f : M →ₛₗ[τ] M'') ((ψ'.comp ψ).app i) x =
        TensorProduct.map f' (ψ'.app i) (TensorProduct.map f (ψ.app i) x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m p => rfl
  exact Subtype.ext (this z.1)

end Comp

private lemma exists_torMap (f : M →ₛₗ[ρ] M') (g : N →ₛₗ[ρ] N') (i : ℕ) :
    ∃ t : ((Tor (ModuleCat.{u} R) i).obj M).obj N →ₛₗ[ρ] ((Tor (ModuleCat.{u} S) i).obj M').obj N',
      ∀ (P : ProjectiveResolution N) (Q : ProjectiveResolution N') (ψ : Lift P Q g)
        (z : cycles M P.complex i), t (torClass P i z) = torClass Q i (ψ.cyclesMap f i z) := by
  let P₀ := projectiveResolution N
  let Q₀ := projectiveResolution N'
  obtain ⟨ψ₀⟩ := nonempty_lift P₀ Q₀ g
  let e := (torClass (M := M) P₀ i).quotKerEquivOfSurjective (torClass_surjective P₀ i)
  have h₀ : LinearMap.ker (torClass P₀ i) ≤
      LinearMap.ker ((torClass Q₀ i).comp (ψ₀.cyclesMap f i)) := fun z hz ↦ by
    obtain ⟨w, hw⟩ := (torClass_eq_zero_iff P₀ i z).mp hz
    exact (torClass_eq_zero_iff Q₀ i _).mpr ⟨TensorProduct.map f (ψ₀.app _) w,
      (ψ₀.map_comm _ _ _ _).trans (congrArg (TensorProduct.map f (ψ₀.app i)) hw)⟩
  let t := ((LinearMap.ker (torClass (M := M) P₀ i)).liftQ _ h₀).comp e.symm.toLinearMap
  have ht (z) : t (torClass P₀ i z) = torClass Q₀ i (ψ₀.cyclesMap f i z) :=
    congrArg (Submodule.liftQ _ _ h₀) (e.symm_apply_eq.mpr rfl : _ = Submodule.Quotient.mk z)
  refine ⟨t, fun P Q ψ z ↦ ?_⟩
  obtain ⟨α⟩ := nonempty_lift P P₀ (LinearMap.id : N →ₗ[R] N)
  obtain ⟨β⟩ := nonempty_lift Q₀ Q (LinearMap.id : N' →ₗ[S] N')
  rw [← α.torClass_id, ht, ← β.torClass_id, ← ψ₀.comp_cyclesMap, ← β.comp_cyclesMap]
  exact Lift.torClass_cyclesMap_eq f (β.comp (ψ₀.comp α)) ψ i z

/-- The map `Torᵢ(M, N) → Torᵢ(M', N')` that semilinear maps `M → M'` and `N → N'` induce. -/
private def torMap (f : M →ₛₗ[ρ] M') (g : N →ₛₗ[ρ] N') (i : ℕ) :
    ((Tor (ModuleCat.{u} R) i).obj M).obj N →ₛₗ[ρ] ((Tor (ModuleCat.{u} S) i).obj M').obj N' :=
  (exists_torMap f g i).choose

private lemma torMap_torClass (f : M →ₛₗ[ρ] M') {g : N →ₛₗ[ρ] N'} (ψ : Lift P Q g) (i : ℕ)
    (z : cycles M P.complex i) :
    torMap f g i (torClass P i z) = torClass Q i (ψ.cyclesMap f i z) :=
  (exists_torMap f g i).choose_spec P Q ψ z

private lemma torMap_eq_map {M₁ N₁ : ModuleCat.{u} R} (f : M →ₗ[R] M₁) (g : N →ₗ[R] N₁) (i : ℕ)
    (x : ((Tor (ModuleCat.{u} R) i).obj M).obj N) :
    torMap f g i x = (((Tor (ModuleCat.{u} R) i).map (ModuleCat.ofHom f)).app N ≫
      ((Tor (ModuleCat.{u} R) i).obj M₁).map (ModuleCat.ofHom g)) x := by
  let P := projectiveResolution N
  let Q := projectiveResolution N₁
  obtain ⟨ψ⟩ := nonempty_lift P Q g
  obtain ⟨z, rfl⟩ := torClass_surjective P i x
  rw [torMap_torClass f ψ, ψ.map_torClass]

private lemma torMap_comp {T : Type u} [CommRing T] {σ : S →+* T} {τ : R →+* T}
    [RingHomCompTriple ρ σ τ] {M'' N'' : ModuleCat.{u} T} (f' : M' →ₛₗ[σ] M'')
    (g' : N' →ₛₗ[σ] N'') (f : M →ₛₗ[ρ] M') (g : N →ₛₗ[ρ] N') (i : ℕ)
    (x : ((Tor (ModuleCat.{u} R) i).obj M).obj N) :
    torMap (f'.comp f : M →ₛₗ[τ] M'') (g'.comp g : N →ₛₗ[τ] N'') i x =
      torMap f' g' i (torMap f g i x) := by
  let P := projectiveResolution N
  let Q := projectiveResolution N'
  let L := projectiveResolution N''
  obtain ⟨ψ⟩ := nonempty_lift P Q g
  obtain ⟨ψ'⟩ := nonempty_lift Q L g'
  obtain ⟨z, rfl⟩ := torClass_surjective P i x
  rw [torMap_torClass f ψ, torMap_torClass f' ψ', torMap_torClass _ (ψ'.comp ψ),
    ψ'.comp_cyclesMap]

private lemma torMap_id (i : ℕ) (x : ((Tor (ModuleCat.{u} R) i).obj M).obj N) :
    torMap (LinearMap.id : M →ₗ[R] M) (LinearMap.id : N →ₗ[R] N) i x = x := by
  obtain ⟨ψ⟩ := nonempty_lift (projectiveResolution N) (projectiveResolution N)
    (LinearMap.id : N →ₗ[R] N)
  obtain ⟨z, rfl⟩ := torClass_surjective (projectiveResolution N) i x
  rw [torMap_torClass _ ψ, ψ.torClass_id]

private lemma torMap_add_left (f f' : M →ₛₗ[ρ] M') (g : N →ₛₗ[ρ] N') (i : ℕ) :
    torMap (f + f') g i = torMap f g i + torMap f' g i := by
  obtain ⟨ψ⟩ := nonempty_lift (projectiveResolution N) (projectiveResolution N') g
  ext x
  obtain ⟨z, rfl⟩ := torClass_surjective (projectiveResolution N) i x
  simp only [LinearMap.add_apply, torMap_torClass _ ψ, ← map_add]
  exact congrArg _ (Subtype.ext congr($(TensorProduct.map_add_left f f' (ψ.app i)) z.1))

private lemma torMap_add_right (f : M →ₛₗ[ρ] M') (g g' : N →ₛₗ[ρ] N') (i : ℕ) :
    torMap f (g + g') i = torMap f g i + torMap f g' i := by
  obtain ⟨ψ⟩ := nonempty_lift (projectiveResolution N) (projectiveResolution N') g
  obtain ⟨ψ'⟩ := nonempty_lift (projectiveResolution N) (projectiveResolution N') g'
  let χ : Lift (projectiveResolution N) (projectiveResolution N') (g + g') :=
    { app n := ψ.app n + ψ'.app n
      comm i j x := by simp [ψ.comm, ψ'.comm]
      aug x := (map_add _ _ _).trans (congrArg₂ _ (ψ.aug x) (ψ'.aug x)) }
  ext x
  obtain ⟨z, rfl⟩ := torClass_surjective (projectiveResolution N) i x
  simp only [LinearMap.add_apply, torMap_torClass _ ψ, torMap_torClass _ ψ',
    torMap_torClass _ χ, ← map_add]
  exact congrArg _ (Subtype.ext congr($(TensorProduct.map_add_right f (ψ.app i) (ψ'.app i)) z.1))

private lemma torMap_smul_left {M₁ N₁ : ModuleCat.{u} R} (r : R) (f : M →ₗ[R] M₁)
    (g : N →ₗ[R] N₁) (i : ℕ) : torMap (r • f) g i = r • torMap f g i := by
  obtain ⟨ψ⟩ := nonempty_lift (projectiveResolution N) (projectiveResolution N₁) g
  ext x
  obtain ⟨z, rfl⟩ := torClass_surjective (projectiveResolution N) i x
  rw [LinearMap.smul_apply, torMap_torClass _ ψ, torMap_torClass _ ψ, ← LinearMap.map_smul]
  exact congrArg _ (Subtype.ext congr($(TensorProduct.map_smul_left r f (ψ.app i)) z.1))

private lemma torMap_smul_right {M₁ N₁ : ModuleCat.{u} R} (r : R) (f : M →ₗ[R] M₁)
    (g : N →ₗ[R] N₁) (i : ℕ) : torMap f (r • g) i = r • torMap f g i := by
  obtain ⟨ψ⟩ := nonempty_lift (projectiveResolution N) (projectiveResolution N₁) g
  let χ : Lift (projectiveResolution N) (projectiveResolution N₁) (r • g) :=
    { app n := r • ψ.app n
      comm i j x := by simp [ψ.comm]
      aug x := (map_smul _ _ _).trans (congrArg (r • ·) (ψ.aug x)) }
  ext x
  obtain ⟨z, rfl⟩ := torClass_surjective (projectiveResolution N) i x
  rw [LinearMap.smul_apply, torMap_torClass _ ψ, torMap_torClass _ χ, ← LinearMap.map_smul]
  exact congrArg _ (Subtype.ext congr($(TensorProduct.map_smul_right r f (ψ.app i)) z.1))

end Lift

/-! ### The module structure and the change of rings -/

/-- The `i`-th Tor module of two `R`-modules. -/
abbrev torObj (R : Type u) [CommRing R] (i : ℕ) (M N : Type u)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Type u :=
  ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M)).obj (ModuleCat.of R N)

section Action

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The multiplications by `a` and `b` on `Torᵢ(A, B)`. -/
private def mulTor (i : ℕ) (a : A) (b : B) : Module.End R (torObj R i A B) :=
  torMap (M := .of R A) (N := .of R B) (M' := .of R A) (N' := .of R B)
    (LinearMap.mul R A a) (LinearMap.mul R B b) i

private lemma mulTor_mul (i : ℕ) (a a' : A) (b b' : B) :
    mulTor R A B i (a * a') (b * b') = mulTor R A B i a b * mulTor R A B i a' b' := by
  ext x
  have h (C : Type u) [CommRing C] [Algebra R C] (c c' : C) :
      LinearMap.mul R C (c * c') = (LinearMap.mul R C c).comp (LinearMap.mul R C c') :=
    LinearMap.ext fun _ ↦ mul_assoc _ _ _
  rw [mulTor, h, h]
  exact torMap_comp (M := .of R A) (N := .of R B) (M' := .of R A) (N' := .of R B)
    (M'' := .of R A) (N'' := .of R B) _ _ _ _ i x

private lemma mulTor_one (i : ℕ) : mulTor R A B i 1 1 = 1 := by
  ext x
  have h (C : Type u) [CommRing C] [Algebra R C] : LinearMap.mul R C 1 = LinearMap.id :=
    LinearMap.ext one_mul
  rw [mulTor, h, h]
  exact torMap_id (M := .of R A) (N := .of R B) i x

private lemma mulTor_right_one (i : ℕ) (a : A) (x : torObj R i A B) :
    mulTor R A B i a 1 x = torMap (M := .of R A) (N := .of R B) (M' := .of R A) (N' := .of R B)
      (LinearMap.mul R A a) .id i x := by
  rw [mulTor, show LinearMap.mul R B 1 = .id from LinearMap.ext one_mul]

/-- The action of `A ⊗[R] B` on `Torᵢ(A, B)`. -/
private def torAction (i : ℕ) : A ⊗[R] B →ₐ[R] Module.End R (torObj R i A B) :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (TensorProduct.lift (LinearMap.mk₂ R (mulTor R A B i)
      (fun a a' b ↦ by simp only [mulTor, map_add]; exact torMap_add_left ..)
      (fun r a b ↦ by simp only [mulTor, map_smul]; exact torMap_smul_left ..)
      (fun a b b' ↦ by simp only [mulTor, map_add]; exact torMap_add_right ..)
      (fun r a b ↦ by simp only [mulTor, map_smul]; exact torMap_smul_right ..)))
    (mulTor_mul R A B i) (mulTor_one R A B i)

/-- The structure of an `A ⊗[R] B`-module on `Torᵢ(A, B)`: the element `a ⊗ b` acts by the
multiplications by `a` and by `b`. -/
@[instance_reducible]
def moduleStructure (i : ℕ) : Module (A ⊗[R] B) (torObj R i A B) :=
  Module.compHom _ (torAction R A B i).toRingHom

attribute [local instance] moduleStructure

private lemma tmul_smul_tor (i : ℕ) (a : A) (b : B) (x : torObj R i A B) :
    (a ⊗ₜ[R] b) • x = mulTor R A B i a b x := rfl

/-- On `Torᵢ(A, B)` the element `a ⊗ b` acts by the maps that the multiplications by `a` and by `b`
induce. -/
lemma tmul_smul (i : ℕ) (a : A) (b : B) (x : torObj R i A B) :
    (a ⊗ₜ[R] b) • x =
      (((Tor (ModuleCat.{u} R) i).map (ModuleCat.ofHom (LinearMap.mul R A a))).app _ ≫
        ((Tor (ModuleCat.{u} R) i).obj _).map (ModuleCat.ofHom (LinearMap.mul R B b))) x :=
  torMap_eq_map (M := .of R A) (N := .of R B) (M₁ := .of R A) (N₁ := .of R B) _ _ i x

end Action

section Map

attribute [local instance] moduleStructure

variable (R R' A B A' B' : Type u)
  [CommRing R] [CommRing R'] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra R R'] [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']
  [Algebra R' A'] [Algebra R' B'] [IsScalarTower R R' A'] [IsScalarTower R R' B']

/-- The homomorphism `A ⊗[R] B → A' ⊗[R'] B'` that homomorphisms `A → A'` and `B → B'` induce. -/
@[expose]
def tensorProductMap (fA : A →ₐ[R] A') (fB : B →ₐ[R] B') : A ⊗[R] B →+* A' ⊗[R'] B' :=
  (Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : A' →ₐ[R'] A' ⊗[R'] B').restrictScalars R |>.comp fA)
    ((Algebra.TensorProduct.includeRight : B' →ₐ[R'] A' ⊗[R'] B').restrictScalars R |>.comp fB)
    fun _ _ ↦ Commute.all _ _).toRingHom

variable {A A'} in
/-- A homomorphism of `R`-algebras to an `R'`-algebra as a semilinear map. -/
private def semilinear (f : A →ₐ[R] A') : A →ₛₗ[algebraMap R R'] A' where
  toFun := f
  map_add' := map_add f
  map_smul' r a := by rw [map_smul, algebraMap_smul]

/-- The map on Tor that homomorphisms of algebras induce, over `R → R'`. -/
private def torMapAlg (i : ℕ) (fA : A →ₐ[R] A') (fB : B →ₐ[R] B') :
    torObj R i A B →ₛₗ[algebraMap R R'] torObj R' i A' B' :=
  torMap (M := .of R A) (N := .of R B) (M' := .of R' A') (N' := .of R' B')
    (semilinear R R' fA) (semilinear R R' fB) i

private lemma torMapAlg_mulTor (i : ℕ) (fA : A →ₐ[R] A') (fB : B →ₐ[R] B') (a : A) (b : B)
    (x : torObj R i A B) : torMapAlg R R' A B A' B' i fA fB (mulTor R A B i a b x) =
      mulTor R' A' B' i (fA a) (fB b) (torMapAlg R R' A B A' B' i fA fB x) := by
  refine ((torMap_comp (M := .of R A) (N := .of R B) (M' := .of R A) (N' := .of R B)
    (M'' := .of R' A') (N'' := .of R' B') (σ := algebraMap R R') (τ := algebraMap R R')
    (semilinear R R' fA) (semilinear R R' fB) (LinearMap.mul R A a) (LinearMap.mul R B b)
      i x).symm.trans ?_).trans
    (torMap_comp (M := .of R A) (N := .of R B) (M' := .of R' A') (N' := .of R' B')
    (M'' := .of R' A') (N'' := .of R' B') (ρ := algebraMap R R') (τ := algebraMap R R')
      (LinearMap.mul R' A' (fA a)) (LinearMap.mul R' B' (fB b)) (semilinear R R' fA)
      (semilinear R R' fB) i x)
  congr 2
  · exact LinearMap.ext fun y ↦ map_mul fA a y
  · exact LinearMap.ext fun y ↦ map_mul fB b y

/-- The map `Torᵢ(A, B) → Torᵢ(A', B')` over `R → R'` that homomorphisms `A → A'` and `B → B'`
induce. It is semilinear over `A ⊗[R] B → A' ⊗[R'] B'`. -/
@[ega "IV 11.2.1" "special case"]
def map (i : ℕ) (fA : A →ₐ[R] A') (fB : B →ₐ[R] B') :
    torObj R i A B →ₛₗ[tensorProductMap R R' A B A' B' fA fB] torObj R' i A' B' where
  toFun := torMapAlg R R' A B A' B' i fA fB
  map_add' := map_add _
  map_smul' t x := by
    induction t using TensorProduct.inductionOn with
    | add t t' h h' => simp only [add_smul, map_add, h, h']
    | tmul a b =>
      have : tensorProductMap R R' A B A' B' fA fB (a ⊗ₜ b) = fA a ⊗ₜ fB b := by
        simp [tensorProductMap]
      rw [this]
      exact torMapAlg_mulTor R R' A B A' B' i fA fB a b x

/-- Identities induce the identity on Tor. -/
lemma map_id (i : ℕ) (x : torObj R i A B) :
    map R R A B A B i (AlgHom.id R A) (AlgHom.id R B) x = x :=
  torMap_id (M := .of R A) (N := .of R B) i x

variable {R R' A B A' B'} in
/-- The maps on Tor are compatible with composition. -/
lemma map_comp {R'' A'' B'' : Type u} [CommRing R''] [CommRing A''] [CommRing B'']
    [Algebra R' R''] [Algebra R R''] [IsScalarTower R R' R''] [Algebra R A''] [Algebra R B'']
    [Algebra R' A''] [Algebra R' B''] [Algebra R'' A''] [Algebra R'' B''] [IsScalarTower R R' A'']
    [IsScalarTower R R' B''] [IsScalarTower R R'' A''] [IsScalarTower R R'' B'']
    [IsScalarTower R' R'' A''] [IsScalarTower R' R'' B''] (i : ℕ) (fA : A →ₐ[R] A')
    (fB : B →ₐ[R] B') (gA : A' →ₐ[R'] A'') (gB : B' →ₐ[R'] B'') (x : torObj R i A B) :
    map R R'' A B A'' B'' i ((gA.restrictScalars R).comp fA) ((gB.restrictScalars R).comp fB) x =
      map R' R'' A' B' A'' B'' i gA gB (map R R' A B A' B' i fA fB x) := by
  have : RingHomCompTriple (algebraMap R R') (algebraMap R' R'') (algebraMap R R'') :=
    ⟨(IsScalarTower.algebraMap_eq R R' R'').symm⟩
  exact torMap_comp (M := .of R A) (N := .of R B) (M' := .of R' A') (N' := .of R' B')
    (M'' := .of R'' A'') (N'' := .of R'' B'') (ρ := algebraMap R R') (τ := algebraMap R R'')
    (semilinear R' R'' gA) (semilinear R' R'' gB) (semilinear R R' fA) (semilinear R R' fB) i x

/-- The map from the base change of `Torᵢ(A, B)` to `Torᵢ(A', B')`. -/
def extensionMap (i : ℕ) (fA : A →ₐ[R] A') (fB : B →ₐ[R] B') :
    (ModuleCat.extendScalars (tensorProductMap R R' A B A' B' fA fB)).obj
        (ModuleCat.of (A ⊗[R] B) (torObj R i A B)) ⟶
      ModuleCat.of (A' ⊗[R'] B') (torObj R' i A' B') :=
  ((ModuleCat.extendRestrictScalarsAdj (tensorProductMap R R' A B A' B' fA fB)).homEquiv
    (.of (A ⊗[R] B) (torObj R i A B)) (.of (A' ⊗[R'] B') (torObj R' i A' B'))).symm
      (ModuleCat.semilinearMapAddEquiv _ (.of (A ⊗[R] B) (torObj R i A B))
        (.of (A' ⊗[R'] B') (torObj R' i A' B')) (map R R' A B A' B' i fA fB))

/-- The map from the base change is given by `s ⊗ x ↦ s • map x`. -/
lemma extensionMap_tmul (i : ℕ) (fA : A →ₐ[R] A') (fB : B →ₐ[R] B') (s : A' ⊗[R'] B')
    (x : torObj R i A B) :
    extensionMap R R' A B A' B' i fA fB (s ⊗ₜ[A ⊗[R] B] x) =
      s • map R R' A B A' B' i fA fB x := by
  rfl

end Map

/-! ### Flat base change -/

section Flat

/-- A flat base change of the terms of a complex is a base change of its homology. -/
private lemma isBaseChange_homology {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']
    [Module.Flat A A'] {K₁ K₂ K₃ T L₁ L₂ L₃ U : Type u}
    [AddCommGroup K₁] [AddCommGroup K₂] [AddCommGroup K₃] [AddCommGroup T]
    [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup L₃] [AddCommGroup U]
    [Module A K₁] [Module A K₂] [Module A K₃] [Module A T]
    [Module A L₁] [Module A L₂] [Module A L₃] [Module A U]
    [Module A' L₁] [Module A' L₂] [Module A' L₃] [Module A' U] [IsScalarTower A A' L₁]
    [IsScalarTower A A' L₂] [IsScalarTower A A' L₃] [IsScalarTower A A' U]
    {d : K₁ →ₗ[A] K₂} {e : K₂ →ₗ[A] K₃} {d' : L₁ →ₗ[A'] L₂} {e' : L₂ →ₗ[A'] L₃}
    {h₁ : K₁ →ₗ[A] L₁} {h₂ : K₂ →ₗ[A] L₂} {h₃ : K₃ →ₗ[A] L₃} (H₁ : IsBaseChange A' h₁)
    (H₂ : IsBaseChange A' h₂) (H₃ : IsBaseChange A' h₃) (hd : ∀ x, h₂ (d x) = d' (h₁ x))
    (he : ∀ x, h₃ (e x) = e' (h₂ x)) (hed : ∀ x, e (d x) = 0) (hed' : ∀ x, e' (d' x) = 0)
    {c : LinearMap.ker e →ₗ[A] T} {c' : LinearMap.ker e' →ₗ[A'] U}
    (hc : Function.Surjective c) (hc' : Function.Surjective c')
    (hc₀ : ∀ z, c z = 0 ↔ ∃ w, d w = z) (hc₀' : ∀ z, c' z = 0 ↔ ∃ w, d' w = z)
    (t : T →ₗ[A] U)
    (ht : ∀ (z : LinearMap.ker e) (w : LinearMap.ker e'), h₂ z = w → t (c z) = c' w) :
    IsBaseChange A' t := by
  let h : LinearMap.ker e →ₗ[A] LinearMap.ker e' :=
    { toFun z := ⟨h₂ z, by simp [LinearMap.mem_ker, ← he]⟩
      map_add' _ _ := Subtype.ext (map_add h₂ _ _)
      map_smul' _ _ := Subtype.ext (map_smul h₂ _ _) }
  have H : IsBaseChange A' h := IsBaseChange.of_left_exact A' h h₂ h₃
    (f := (LinearMap.ker e).subtype) (g := e) (f' := (LinearMap.ker e').subtype) (g' := e')
    rfl (LinearMap.ext he) H₂ H₃ (LinearMap.exact_subtype_ker_map e) Subtype.val_injective
    (LinearMap.exact_subtype_ker_map e') Subtype.val_injective
  exact IsBaseChange.of_right_exact A' h₁ h t (f := d.codRestrict _ hed) (g := c)
    (f' := d'.codRestrict _ hed') (g' := c') (LinearMap.ext fun x ↦ Subtype.ext (hd x))
    (LinearMap.ext fun z ↦ ht z _ rfl) H₁ H
    (fun z ↦ (hc₀ z).trans ⟨fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, congr($hw.1)⟩⟩) hc
    (fun z ↦ (hc₀' z).trans
      ⟨fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, congr($hw.1)⟩⟩) hc'

variable {R S A A' : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing A'] [Algebra R S]
  [Algebra R A] [Algebra S A'] [Algebra A A'] [Algebra R A'] [IsScalarTower R S A']
  [IsScalarTower R A A']

/-- If `Q` is the base change of `P` to `S`, then `A' ⊗ Q` is the base change of `A ⊗ P` to `A'`. -/
private lemma isBaseChange_tensor {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module S Q] [Module R Q] [IsScalarTower R S Q] {ψ : P →ₗ[R] Q} (hψ : IsBaseChange S ψ)
    (h : A ⊗[R] P →ₗ[A] A' ⊗[S] Q) (hh : ∀ p, h (1 ⊗ₜ p) = 1 ⊗ₜ ψ p) : IsBaseChange A' h := by
  refine (TensorProduct.isBaseChange R P A).of_comp ?_
  convert hψ.comp (TensorProduct.isBaseChange S Q A')
  exact LinearMap.ext hh

/-- A semilinear map that is a base change. -/
private def IsBaseChangeₛₗ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module S N] (f : M →ₛₗ[algebraMap R S] N) : Prop :=
  ∃ (_ : Module R N) (_ : IsScalarTower R S N) (f' : M →ₗ[R] N),
    (∀ x, f' x = f x) ∧ IsBaseChange S f'

private lemma isBaseChangeₛₗ_unit (M : ModuleCat.{u} R) :
    IsBaseChangeₛₗ (((ModuleCat.semilinearMapAddEquiv (algebraMap R S) M _).symm
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app M))) := by
  let N := (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).obj M
  let : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  let e : S ≃ₗ[R] (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S) :=
    { AddEquiv.refl S with map_smul' r s := Algebra.smul_def r s }
  let e' := TensorProduct.congr e (LinearEquiv.refl R M)
  let E : S ⊗[R] M ≃ₗ[S] N :=
    { e'.toAddEquiv with
      map_smul' s x := by
        change e' (s • x) = s • (show N from e' x)
        induction x using TensorProduct.inductionOn with
        | add x y hx hy =>
          rw [smul_add, map_add, map_add, hx, hy]
          exact (smul_add (A := N) s _ _).symm
        | tmul a m => rfl }
  exact ⟨_, this, (E.toLinearMap.restrictScalars R).comp (TensorProduct.mk R S M 1), fun _ ↦ rfl,
    IsBaseChange.of_equiv E fun _ ↦ rfl⟩

/-- A base change of a module along a flat homomorphism lifts to a base change of projective
resolutions. -/
private lemma exists_lift_isBaseChange [Module.Flat R S] {N : ModuleCat.{u} R}
    {N' : ModuleCat.{u} S} (P : ProjectiveResolution N) (g : N →ₛₗ[algebraMap R S] N')
    (hg : IsBaseChangeₛₗ g) :
    ∃ (Q : ProjectiveResolution N') (ψ : Lift P Q g), ∀ n, IsBaseChangeₛₗ (ψ.app n) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  have : Limits.PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  obtain ⟨_, _, g', hg', H⟩ := hg
  obtain ⟨_, _, u, hu, U⟩ := isBaseChangeₛₗ_unit (S := S) N
  let e : F.obj N ≅ N' := (U.equiv.symm ≪≫ₗ H.equiv).toModuleIso
  have he (x : N) : e.hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) = g x := by
    have : U.equiv.symm ((1 : S) ⊗ₜ[R, algebraMap R S] x : F.obj N) = 1 ⊗ₜ x :=
      U.equiv.symm_apply_eq.mpr <| ((U.equiv_tmul 1 x).trans ((one_smul S _).trans (hu x))).symm
    change H.equiv (U.equiv.symm _) = _
    rw [this, H.equiv_tmul, one_smul, hg']
  let Q₀ := F.mapProjectiveResolution P
  let Q : ProjectiveResolution N' :=
    { complex := Q₀.complex
      projective := Q₀.projective
      hasHomology := Q₀.hasHomology
      π := Q₀.π ≫ (ChainComplex.single₀ _).map e.hom
      quasiIso := inferInstance }
  exact ⟨Q,
    { app n := (ModuleCat.semilinearMapAddEquiv (algebraMap R S) _ _).symm
        ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app (P.complex.X n))
      comm i j x := rfl
      aug x := he ((P.π.f 0).hom x) }, fun n ↦ isBaseChangeₛₗ_unit _⟩

private lemma torMap_mul_torClass {N : ModuleCat.{u} R} (P : ProjectiveResolution N) (i : ℕ) (a : A)
    (z w : cycles (.of R A) P.complex i)
    (hw : (show A ⊗[R] P.complex.X i from w.1) = a • (show A ⊗[R] P.complex.X i from z.1)) :
    torMap (M := .of R A) (M' := .of R A) (LinearMap.mul R A a) (.id : N →ₗ[R] N) i
      (torClass P i z) = torClass P i w := by
  let ψ : Lift P P (.id : N →ₗ[R] N) := ⟨fun _ ↦ .id, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  rw [torMap_torClass _ ψ]
  refine congrArg _ (Subtype.ext (Eq.trans ?_ hw.symm))
  change TensorProduct.map (LinearMap.mul R A a) LinearMap.id (z.1 : A ⊗[R] P.complex.X i) = _
  induction (z.1 : A ⊗[R] P.complex.X i) using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy]; exact (smul_add a x y).symm
  | tmul m p => rfl

private lemma tensor_d_d (K : ChainComplex (ModuleCat.{u} R) ℕ) (i j k : ℕ) (x : A ⊗[R] K.X i) :
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (K.d j k).hom
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (K.d i j).hom x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul a p =>
    have h : (K.d j k).hom ((K.d i j).hom p) = 0 := ConcreteCategory.congr_hom (K.d_comp_d i j k) p
    exact (congrArg (a ⊗ₜ[R] ·) h).trans (TensorProduct.tmul_zero _ _)

/-- The cycles of `A ⊗ P` to Tor, as a homomorphism of `A`-modules. -/
private def torClassₗ {N : ModuleCat.{u} R} (P : ProjectiveResolution N) (i : ℕ)
    [Module A (((Tor (ModuleCat.{u} R) i).obj (.of R A)).obj N)]
    (h : ∀ (a : A) (x : ((Tor (ModuleCat.{u} R) i).obj (.of R A)).obj N),
      a • x = torMap (M := .of R A) (M' := .of R A) (LinearMap.mul R A a) (.id : N →ₗ[R] N) i x) :
    LinearMap.ker (TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A)
      (P.complex.d i ((ComplexShape.down ℕ).next i)).hom) →ₗ[A]
        ((Tor (ModuleCat.{u} R) i).obj (.of R A)).obj N where
  toFun z := torClass (M := .of R A) P i ⟨z.1, z.2⟩
  map_add' z w := (congrArg (torClass (M := .of R A) P i) (Subtype.ext rfl)).trans
    ((torClass (M := .of R A) P i).map_add ⟨z.1, z.2⟩ ⟨w.1, w.2⟩)
  map_smul' a z := by
    have e := torMap_mul_torClass P i a ⟨z.1, z.2⟩ ⟨(a • z).1, (a • z).2⟩ rfl
    rw [← h] at e
    exact e.symm

/-- The extension of scalars of Tor, in the first variable along `A → A'` and in the second one
along `R → S`. -/
private lemma isBaseChange_torMap [Module.Flat R S] [Module.Flat A A'] {N : ModuleCat.{u} R}
    {N' : ModuleCat.{u} S} (f : A →ₛₗ[algebraMap R S] A') (hf : ∀ a, f a = algebraMap A A' a)
    (g : N →ₛₗ[algebraMap R S] N') (hg : IsBaseChangeₛₗ g) (i : ℕ)
    [Module A (((Tor (ModuleCat.{u} R) i).obj (.of R A)).obj N)]
    [Module A (((Tor (ModuleCat.{u} S) i).obj (.of S A')).obj N')]
    [Module A' (((Tor (ModuleCat.{u} S) i).obj (.of S A')).obj N')]
    [IsScalarTower A A' (((Tor (ModuleCat.{u} S) i).obj (.of S A')).obj N')]
    (h : ∀ (a : A) (x : ((Tor (ModuleCat.{u} R) i).obj (.of R A)).obj N),
      a • x = torMap (M := .of R A) (M' := .of R A) (LinearMap.mul R A a) (.id : N →ₗ[R] N) i x)
    (h' : ∀ (a : A') (x : ((Tor (ModuleCat.{u} S) i).obj (.of S A')).obj N'),
      a • x =
        torMap (M := .of S A') (M' := .of S A') (LinearMap.mul S A' a) (.id : N' →ₗ[S] N') i x)
    (t : ((Tor (ModuleCat.{u} R) i).obj (.of R A)).obj N →ₗ[A]
      ((Tor (ModuleCat.{u} S) i).obj (.of S A')).obj N')
    (ht : ∀ x, t x = torMap (M := .of R A) (M' := .of S A') f g i x) : IsBaseChange A' t := by
  let P := projectiveResolution N
  obtain ⟨Q, ψ, hψ⟩ := exists_lift_isBaseChange P g hg
  let k (n : ℕ) : A ⊗[R] P.complex.X n →ₗ[A] A' ⊗[S] Q.complex.X n :=
    { (TensorProduct.map f (ψ.app n)).toAddHom with
      map_smul' a x := by
        change TensorProduct.map f (ψ.app n) (a • x) = a • TensorProduct.map f (ψ.app n) x
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
        | tmul b p =>
          change f (a * b) ⊗ₜ[S] ψ.app n p = (a • f b) ⊗ₜ[S] ψ.app n p
          rw [hf, hf, map_mul, Algebra.smul_def] }
  have hk (n : ℕ) : IsBaseChange A' (k n) := by
    obtain ⟨_, _, ψ', h, H⟩ := hψ n
    exact isBaseChange_tensor H _ fun p ↦ by
      change f 1 ⊗ₜ ψ.app n p = _
      rw [h, hf, map_one]
  have hP (n m : ℕ) (x : A ⊗[R] P.complex.X n) :
      k m (TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (P.complex.d n m).hom x)
        = TensorProduct.AlgebraTensorModule.map (LinearMap.id : A' →ₗ[A'] A')
          (Q.complex.d n m).hom (k n x) :=
    (ψ.map_comm (M := .of R A) (M' := .of S A') f n m x).symm
  refine isBaseChange_homology (hk ((ComplexShape.down ℕ).prev i)) (hk i)
    (hk ((ComplexShape.down ℕ).next i)) (hP _ _) (hP _ _) ?_ ?_ (c := torClassₗ P i h)
    (c' := torClassₗ Q i h') (torClass_surjective P i) (torClass_surjective Q i)
    (fun z ↦ torClass_eq_zero_iff (M := .of R A) P i ⟨z.1, z.2⟩)
    (fun z ↦ torClass_eq_zero_iff (M := .of S A') Q i ⟨z.1, z.2⟩) t fun z w hw ↦ ?_
  · exact fun x ↦ tensor_d_d P.complex _ _ _ x
  · exact fun x ↦ tensor_d_d Q.complex _ _ _ x
  · exact (ht _).trans ((torMap_torClass (M := .of R A) (M' := .of S A') f ψ i ⟨z.1, z.2⟩).trans
      (congrArg _ (Subtype.ext hw)))

/-- A base change along `A → A'` is one along `C → D` if `D` is the pushout of `A'` and `C`. -/
private lemma isBaseChange_of_isPushout {C D T T' : Type u} [CommRing C] [CommRing D]
    [Algebra A C] [Algebra A D] [Algebra A' D] [Algebra C D] [IsScalarTower A A' D]
    [IsScalarTower A C D] [Algebra.IsPushout A A' C D] [AddCommGroup T] [Module A T] [Module C T]
    [IsScalarTower A C T] [AddCommGroup T'] [Module A T'] [Module A' T'] [Module C T']
    [Module D T'] [IsScalarTower A A' T'] [IsScalarTower A C T'] [IsScalarTower A' D T']
    [IsScalarTower C D T'] (t : T →ₗ[C] T') (ht : IsBaseChange A' (t.restrictScalars A)) :
    IsBaseChange D t := by
  let c := Algebra.IsPushout.cancelBaseChange A A' C D T
  have h (x : A' ⊗[A] T) : t.liftBaseChange D (c.symm x) = ht.equiv x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s m =>
      rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, LinearMap.liftBaseChange_tmul,
        algebraMap_smul, ht.equiv_tmul, LinearMap.restrictScalars_apply]
  have hb : Function.Bijective (t.liftBaseChange D) :=
    (Function.Bijective.of_comp_iff _ c.symm.bijective).mp
      ((funext h : t.liftBaseChange D ∘ c.symm = ht.equiv) ▸ ht.equiv.bijective)
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective _ hb) fun x ↦ by simp

/-- A map that is semilinear over `θ` and a base change along `θ`. -/
private def IsBaseChangeAlong {C D T T' : Type u} [CommRing C] [CommRing D] [AddCommGroup T]
    [Module C T] [AddCommGroup T'] [Module D T'] {θ : C →+* D} (t : T →ₛₗ[θ] T') : Prop :=
  letI := θ.toAlgebra
  IsBaseChangeₛₗ (R := C) (S := D) t

private lemma IsBaseChangeAlong.comp {C D E T T' T'' : Type u} [CommRing C] [CommRing D]
    [CommRing E] [AddCommGroup T] [Module C T] [AddCommGroup T'] [Module D T'] [AddCommGroup T'']
    [Module E T''] {θ : C →+* D} {θ' : D →+* E} {η : C →+* E} {t : T →ₛₗ[θ] T'}
    {t' : T' →ₛₗ[θ'] T''} {u : T →ₛₗ[η] T''} (ht' : IsBaseChangeAlong t') (ht : IsBaseChangeAlong t)
    (hη : ∀ c, η c = θ' (θ c)) (hu : ∀ x, u x = t' (t x)) : IsBaseChangeAlong u := by
  let := θ.toAlgebra
  let := θ'.toAlgebra
  let := η.toAlgebra
  have : IsScalarTower C D E := .of_algebraMap_eq hη
  obtain ⟨_, _, v, hv, H⟩ := ht
  obtain ⟨_, _, v', hv', H'⟩ := ht'
  let : Module C T'' := Module.compHom T'' η
  have hE : IsScalarTower C E T'' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower C D T'' := .of_algebraMap_smul fun c x ↦ by
    rw [← algebraMap_smul E (algebraMap C D c) x]
    exact congrArg (· • x) (hη c).symm
  exact ⟨_, hE, _, fun x ↦ by simp [hv, hv', hu], H.comp H'⟩

private lemma isBaseChangeAlong_of_bijective {C D T T' : Type u} [CommRing C] [CommRing D]
    [AddCommGroup T] [Module C T] [AddCommGroup T'] [Module D T'] (θ : C ≃+* D)
    (t : T →ₛₗ[(θ : C →+* D)] T') (ht : Function.Bijective t) : IsBaseChangeAlong t := by
  let := (θ : C →+* D).toAlgebra
  let : Module C T' := Module.compHom T' (θ : C →+* D)
  have : IsScalarTower C D T' := .of_algebraMap_smul fun _ _ ↦ rfl
  let t' : T →ₗ[C] T' := { t with map_smul' := t.map_smulₛₗ }
  refine ⟨_, this, t', fun _ ↦ rfl, IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g ↦ ?_⟩
  let e := LinearEquiv.ofBijective t' ht
  have he (x : T) : e.symm (t' x) = x := e.symm_apply_apply x
  let h : T' →ₗ[D] Q :=
    { (g.comp e.symm.toLinearMap).toAddHom with
      map_smul' d x := by
        obtain ⟨c, rfl⟩ := θ.surjective d
        change g (e.symm (c • x)) = algebraMap C D c • g (e.symm x)
        rw [map_smul, map_smul, algebraMap_smul] }
  refine ⟨h, LinearMap.ext fun x ↦ congrArg g (he x), fun h' hh ↦ LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := ht.2 x
  exact congr($hh x).trans (congrArg g (he x)).symm

private lemma exists_inverse {C D T T' : Type u} [CommRing C] [CommRing D]
    [AddCommGroup T] [Module C T] [AddCommGroup T'] [Module D T'] (θ : C ≃+* D)
    (t : T →ₛₗ[(θ : C →+* D)] T') (ht : Function.Bijective t) :
    ∃ s : T' →ₛₗ[(θ.symm : D →+* C)] T, Function.Bijective s ∧ ∀ x, t (s x) = x := by
  let e := AddEquiv.ofBijective t.toAddMonoidHom ht
  refine ⟨{ e.symm.toAddHom with
    map_smul' d x := e.injective ((e.apply_symm_apply _).trans ?_) }, e.symm.bijective,
      e.apply_symm_apply⟩
  refine Eq.trans ?_ (t.map_smulₛₗ (θ.symm d) (e.symm x)).symm
  exact congrArg₂ (· • ·) (θ.apply_symm_apply d).symm (e.apply_symm_apply x).symm

end Flat

section FlatAlgebras

attribute [local instance] moduleStructure

variable (R S A B A' B' : Type u)
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']
  [Algebra S A'] [Algebra S B'] [IsScalarTower R S A'] [IsScalarTower R S B']
  (fA : A →ₐ[R] A') (fB : B →ₐ[R] B')

private lemma isBaseChangeAlong_map_left [Module.Flat R S] (hA : fA.toRingHom.Flat)
    (hB : IsBaseChange S fB.toLinearMap) (i : ℕ) :
    IsBaseChangeAlong (map R S A B A' B' i fA fB) := by
  let : Algebra A A' := fA.toRingHom.toAlgebra
  have : Module.Flat A A' := hA
  have : IsScalarTower R A A' := .of_algebraMap_eq fun r ↦ (fA.commutes r).symm
  let θ := tensorProductMap R S A B A' B' fA fB
  let : Algebra (A ⊗[R] B) (A' ⊗[S] B') := θ.toAlgebra
  have hθ (a : A) (b : B) : θ (a ⊗ₜ b) = fA a ⊗ₜ fB b := by simp [θ, tensorProductMap]
  have : IsScalarTower A (A ⊗[R] B) (A' ⊗[S] B') := .of_algebraMap_eq fun a ↦
    ((hθ a 1).trans (by rw [map_one]; rfl)).symm
  have : Algebra.IsPushout A A' (A ⊗[R] B) (A' ⊗[S] B') :=
    ⟨isBaseChange_tensor hB _ fun b ↦ (hθ 1 b).trans (by rw [map_one]; rfl)⟩
  let : Module A (torObj R i A B) := Module.compHom _ (algebraMap A (A ⊗[R] B))
  let : Module A' (torObj S i A' B') := Module.compHom _ (algebraMap A' (A' ⊗[S] B'))
  let : Module A (torObj S i A' B') := Module.compHom _ (algebraMap A A')
  let : Module (A ⊗[R] B) (torObj S i A' B') := Module.compHom _ θ
  have : IsScalarTower A (A ⊗[R] B) (torObj R i A B) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A' (A' ⊗[S] B') (torObj S i A' B') := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A A' (torObj S i A' B') := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower (A ⊗[R] B) (A' ⊗[S] B') (torObj S i A' B') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A (A ⊗[R] B) (torObj S i A' B') := .of_algebraMap_smul fun a x ↦ by
    change θ (a ⊗ₜ 1) • x = (fA a ⊗ₜ[S] (1 : B')) • x
    rw [hθ, map_one]
  let t : torObj R i A B →ₗ[A ⊗[R] B] torObj S i A' B' :=
    { map R S A B A' B' i fA fB with map_smul' := (map R S A B A' B' i fA fB).map_smulₛₗ }
  refine ⟨_, inferInstance, t, fun _ ↦ rfl, isBaseChange_of_isPushout (A := A) (A' := A') t ?_⟩
  exact isBaseChange_torMap (N := .of R B) (N' := .of S B') (semilinear R S fA) (fun _ ↦ rfl)
    (semilinear R S fB) ⟨inferInstance, inferInstance, fB.toLinearMap, fun _ ↦ rfl, hB⟩ i
    (fun a x ↦ mulTor_right_one R A B i a x) (fun a x ↦ mulTor_right_one S A' B' i a x) _
    fun _ ↦ rfl

/-- An isomorphism of the bifunctor Tor with its flip is compatible with the maps `torMap`. -/
private lemma app_torMap (i : ℕ) (e : Tor (ModuleCat.{u} R) i ≅ (Tor (ModuleCat.{u} R) i).flip)
    {M N M' N' : ModuleCat.{u} R} (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (x : ((Tor (ModuleCat.{u} R) i).obj M).obj N) :
    (show ((Tor (ModuleCat.{u} R) i).obj N').obj M' from (e.hom.app M').app N' (torMap f g i x)) =
      torMap g f i ((e.hom.app M).app N x) := by
  let E (M N : ModuleCat.{u} R) : ((Tor (ModuleCat.{u} R) i).obj M).obj N ⟶
    ((Tor (ModuleCat.{u} R) i).obj N).obj M := (e.hom.app M).app N
  let f' := ModuleCat.ofHom f
  let g' := ModuleCat.ofHom g
  have h₁ : ((Tor (ModuleCat.{u} R) i).obj M').map g' ≫ E M' N' =
      E M' N ≫ ((Tor (ModuleCat.{u} R) i).map g').app M' := (e.hom.app M').naturality g'
  have h₂ : ((Tor (ModuleCat.{u} R) i).map f').app N ≫ E M' N =
      E M N ≫ ((Tor (ModuleCat.{u} R) i).obj N).map f' := congr($(e.hom.naturality f').app N)
  have h₃ : (((Tor (ModuleCat.{u} R) i).map f').app N ≫
      ((Tor (ModuleCat.{u} R) i).obj M').map g') ≫ E M' N' =
        E M N ≫ ((Tor (ModuleCat.{u} R) i).map g').app M ≫
          ((Tor (ModuleCat.{u} R) i).obj N').map f' := by
    rw [Category.assoc, h₁, reassoc_of% h₂, NatTrans.naturality]
  rw [torMap_eq_map, torMap_eq_map]
  exact ConcreteCategory.congr_hom h₃ x

/-- The symmetry `Torᵢ(A, B) ≃ Torᵢ(B, A)`, compatible with homomorphisms of the algebras. -/
private lemma exists_swap (i : ℕ) : ∃ e : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B], torObj R i A B →ₛₗ[(Algebra.TensorProduct.comm R A B : A ⊗[R] B →+* B ⊗[R] A)]
      torObj R i B A,
    (∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      Function.Bijective (e A B)) ∧
    ∀ (A B A' B' : Type u) [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] [Algebra R A]
      [Algebra R B] [Algebra R A'] [Algebra R B'] (fA : A →ₐ[R] A') (fB : B →ₐ[R] B') (x),
      e A' B' (map R R A B A' B' i fA fB x) = map R R B A B' A' i fB fA (e A B x) := by
  obtain ⟨e⟩ := nonempty_tor_iso_flip R i
  let E (M N : ModuleCat.{u} R) : ((Tor (ModuleCat.{u} R) i).obj M).obj N ⟶
    ((Tor (ModuleCat.{u} R) i).obj N).obj M := (e.hom.app M).app N
  have he (M N M' N' : ModuleCat.{u} R) (f : M →ₗ[R] M') (g : N →ₗ[R] N')
      (x : ((Tor (ModuleCat.{u} R) i).obj M).obj N) :
      E M' N' (torMap f g i x) = torMap g f i (E M N x) := app_torMap R i e f g x
  refine ⟨fun A B _ _ _ _ ↦
    { (E (.of R A) (.of R B)).hom.toAddHom with
      map_smul' t x := ?_ }, fun A B _ _ _ _ ↦ ?_, fun A B A' B' _ _ _ _ _ _ _ _ fA fB x ↦
        he (.of R A) (.of R B) (.of R A') (.of R B') _ _ x⟩
  · change E (.of R A) (.of R B) (t • x) =
      Algebra.TensorProduct.comm R A B t • (show torObj R i B A from E (.of R A) (.of R B) x)
    induction t using TensorProduct.inductionOn with
    | add t t' h h' => rw [add_smul, map_add, h, h', map_add, add_smul]
    | tmul a b => exact he (.of R A) (.of R B) (.of R A) (.of R B) _ _ x
  · exact (ConcreteCategory.isIso_iff_bijective (E (.of R A) (.of R B))).mp
      (inferInstanceAs (IsIso ((e.hom.app (.of R A)).app (.of R B))))

omit [Algebra R A'] [Algebra R B'] in
private lemma isBaseChangeAlong_map_right [Algebra R B'] (fB : B →ₐ[R] B') (hB : fB.toRingHom.Flat)
    (i : ℕ) : IsBaseChangeAlong (map R R A B A B' i (AlgHom.id R A) fB) := by
  obtain ⟨e, he, hm⟩ := exists_swap R i
  obtain ⟨e', he', h'⟩ := exists_inverse (Algebra.TensorProduct.comm R B A).toRingEquiv (e B A)
    (he B A)
  have h := isBaseChangeAlong_map_left R R B A B' A fB (AlgHom.id R A) hB
    (IsBaseChange.ofEquiv (LinearEquiv.refl R A)) i
  let γ : A ⊗[R] B →+* B ⊗[R] A := (Algebra.TensorProduct.comm R B A).toRingEquiv.symm
  let θ := tensorProductMap R R B A B' A fB (AlgHom.id R A)
  have : RingHomCompTriple γ θ (θ.comp γ) := ⟨rfl⟩
  refine (isBaseChangeAlong_of_bijective (Algebra.TensorProduct.comm R B' A).toRingEquiv
    (e B' A) (he B' A)).comp (h.comp (isBaseChangeAlong_of_bijective _ e' he')
      (u := (map R R B A B' A i fB (AlgHom.id R A)).comp e') (fun _ ↦ rfl) fun _ ↦ rfl)
      (fun c ↦ ?_) fun x ↦ ?_
  · induction c using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b => simp [γ, θ, tensorProductMap]
  · exact (congrArg _ (h' x).symm).trans (hm B A B' A fB (AlgHom.id R A) (e' x)).symm

private lemma isIso_extensionMap_of_isBaseChangeAlong (i : ℕ)
    (h : IsBaseChangeAlong (map R S A B A' B' i fA fB)) :
    IsIso (extensionMap R S A B A' B' i fA fB) := by
  let := (tensorProductMap R S A B A' B' fA fB).toAlgebra
  obtain ⟨_, _, t, ht, H⟩ := h
  have h (x) : extensionMap R S A B A' B' i fA fB x = H.equiv x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact ((extensionMap R S A B A' B' i fA fB).hom.map_add x y).trans
        ((congrArg₂ _ hx hy).trans (H.equiv.map_add x y).symm)
    | tmul s x =>
      exact (congrArg (fun y : torObj S i A' B' ↦ (show A' ⊗[S] B' from s) • y) (ht x).symm).trans
        (H.equiv_tmul s x).symm
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ((funext h : _ = ⇑H.equiv) ▸ H.equiv.bijective)

private lemma isIso_extensionMap_of_comp [Module.Flat R S] (hA : fA.toRingHom.Flat) {C : Type u}
    [CommRing C] [Algebra R C] [Algebra S C] [IsScalarTower R S C] (j : B →ₐ[R] C)
    (hj : IsBaseChange S j.toLinearMap) (b : C →ₐ[S] B') (hb : b.toRingHom.Flat)
    (h : ∀ x, b (j x) = fB x) (i : ℕ) : IsIso (extensionMap R S A B A' B' i fA fB) := by
  refine isIso_extensionMap_of_isBaseChangeAlong R S A B A' B' fA fB i
    ((isBaseChangeAlong_map_right S A' C B' b hb i).comp
      (isBaseChangeAlong_map_left R S A B A' C fA j hA hj i) (fun c ↦ ?_) fun x ↦ ?_)
  · induction c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [tensorProductMap, h]
  · have hb : (b.restrictScalars R).comp j = fB := AlgHom.ext h
    subst hb
    exact map_comp i fA j (AlgHom.id S A') b x

/-- Let `A → A'` and `B → B'` be flat homomorphisms of `R`-algebras. Then `Torᵢ(A', B')` is the
base change of `Torᵢ(A, B)`. -/
theorem isIso_extensionMap_of_flat_algebra (hA : fA.toRingHom.Flat) (hB : fB.toRingHom.Flat)
    (i : ℕ) : IsIso (extensionMap R R A B A' B' i fA fB) :=
  isIso_extensionMap_of_comp R R A B A' B' fA fB hA (AlgHom.id R B)
    (IsBaseChange.ofEquiv (LinearEquiv.refl R B)) fB hB (fun _ ↦ rfl) i

/-- Let `R → S`, `A ⊗[R] S → A'` and `S ⊗[R] B → B'` be flat. Then `Torᵢ(A', B')` over `S` is the
base change of `Torᵢ(A, B)` over `R`. -/
theorem isIso_extensionMap_of_flat (hS : (algebraMap R S).Flat)
    (hA : (Algebra.TensorProduct.lift fA (IsScalarTower.toAlgHom R S A')
      (fun _ _ ↦ Commute.all _ _)).toRingHom.Flat)
    (hB : (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R S B') fB
      (fun _ _ ↦ Commute.all _ _)).toRingHom.Flat) (i : ℕ) :
    IsIso (extensionMap R S A B A' B' i fA fB) := by
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp hS
  have hA' : fA.toRingHom.Flat := by
    have : (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] S).toRingHom.Flat :=
      RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat A (A ⊗[R] S)))
    convert this.comp hA
    ext x
    simp
  exact isIso_extensionMap_of_comp R S A B A' B' fA fB hA'
    (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B) (TensorProduct.isBaseChange R B S)
    { Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R S B') fB fun _ _ ↦ Commute.all _ _ with
      commutes' r := by simp } hB (fun x ↦ by simp) i

end FlatAlgebras

end TorChangeOfRings

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/CoordinateContractionTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs
public import Preliminaries.ModulesOnSites.Sheaf.KoszulSheafDifferential
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalk
public import Preliminaries.SheavesOfModules.Anticommutation
public import Preliminaries.SheavesOfModules.CoordinateContraction
public import Preliminaries.SheavesOnSpaces.RingedSpace.PrecedingIdealSections

/-!
# Contractions on an exterior algebra of a sheaf of modules

## Main definitions

* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.koszulD`: the contraction by a linear form `φ`,
  from degree `p` to degree `q` for `q + 1 = p`.
* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.coordKoszulD`: the contraction by the coordinate
  `j` of a finite free module.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.koszulD`: the contraction by a linear form `φ`,
  from degree `p` to degree `q` for `q + 1 = p`.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.coordKoszulD`: the contraction by the coordinate
  `j` of a finite free module.
* `DCAG.RegularSequence.KoszulChainData.koszulD`: the contraction by a linear form `φ`, from degree
  `p` to degree `q` for `q + 1 = p`.
* `DCAG.RegularSequence.KoszulChainData.coordKoszulD`: the contraction by the coordinate `j` of a
  finite free module.

## Main results

* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.koszulD_comp_koszulD`: the square of a contraction
  is zero.
* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.koszulD_comp_koszulD_comm`: two contractions
  anticommute.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.koszulD_comp_koszulD`: the square of a contraction
  is zero.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.koszulD_comp_koszulD_comm`: two contractions
  anticommute.
* `DCAG.RegularSequence.KoszulChainData.koszulD_comp_koszulD`: the square of a contraction is zero.
* `DCAG.RegularSequence.KoszulChainData.koszulD_comp_koszulD_comm`: two contractions anticommute.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 062L](https://stacks.math.columbia.edu/tag/062L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite

universe v u w

namespace DCAG

/-! ### Conjugating a morphism by isomorphisms of its source and target -/

section Conjugation

variable {V : Type u} [Category.{v} V]

/-- Conjugation by isomorphisms is compatible with composition. -/
theorem iso_conj_comp {X Y Z X' Y' Z' : V} (e : X ≅ X') (e' : Y ≅ Y') (e'' : Z ≅ Z')
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (e.inv ≫ f ≫ e'.hom) ≫ e'.inv ≫ g ≫ e''.hom = e.inv ≫ (f ≫ g) ≫ e''.hom := by
  simp

variable [Preadditive V]

/-- Conjugation by isomorphisms preserves compositions that are zero. -/
private theorem iso_conj_comp_eq_zero {X Y Z X' Y' Z' : V} (e : X ≅ X') (e' : Y ≅ Y')
    (e'' : Z ≅ Z') {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) :
    (e.inv ≫ f ≫ e'.hom) ≫ e'.inv ≫ g ≫ e''.hom = 0 := by
  simp [reassoc_of% h]

/-- Conjugation by isomorphisms preserves anticommuting squares. -/
private theorem iso_conj_comp_comm {X Y Z X' Y' Z' : V} (e : X ≅ X') (e' : Y ≅ Y')
    (e'' : Z ≅ Z') {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z} (h : f₁ ≫ g₂ = -(f₂ ≫ g₁)) :
    (e.inv ≫ f₁ ≫ e'.hom) ≫ e'.inv ≫ g₂ ≫ e''.hom =
      -((e.inv ≫ f₂ ≫ e'.hom) ≫ e'.inv ≫ g₁ ≫ e''.hom) := by
  simp [reassoc_of% h]

end Conjugation

end DCAG

namespace SheafOfModules.GradedAlgebra.IsExteriorAlgebra

/-! ### The comparison with the realized exterior algebra -/

section Comparison

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {F : SheafOfModules.{w} (toRingCat J Osharp)}
  {A : GradedAlgebra.{w, w} (toRingCat J Osharp)} {gen : F ⟶ A.piece 1}

/-- The part of degree `n` of an exterior algebra of `F` as the sheafification of the exterior power
of the sections. -/
def sheafifiedPieceIso (hA : IsExteriorAlgebra A gen) (n : ℤ) :
    (sheafifiedExteriorAlgebra J F).piece n ≅ A.piece n :=
  (isExteriorAlgebra_sheafifiedExteriorAlgebra J F).pieceIso hA n

/-- The isomorphism `sheafifiedPieceIso` is compatible with the inclusions of `F`. -/
theorem sheafifiedPieceIso_generator (hA : IsExteriorAlgebra A gen) :
    sheafifiedExteriorGenerator J F ≫ (hA.sheafifiedPieceIso 1).hom = gen :=
  pieceIso_generator (isExteriorAlgebra_sheafifiedExteriorAlgebra J F) hA

/-- The isomorphism `sheafifiedPieceIso` is multiplicative. -/
theorem sheafifiedPieceIso_mul (hA : IsExteriorAlgebra A gen) (i j : ℤ) (U : Cᵒᵖ)
    (x : ((sheafifiedExteriorAlgebra J F).piece i).val.obj U)
    (y : ((sheafifiedExteriorAlgebra J F).piece j).val.obj U) :
    ((hA.sheafifiedPieceIso (i + j)).hom).val.app U
        (((sheafifiedExteriorAlgebra J F).mul i j).app U x y) =
      (A.mul i j).app U (((hA.sheafifiedPieceIso i).hom).val.app U x)
        (((hA.sheafifiedPieceIso j).hom).val.app U y) :=
  IsUniversal.pieceIso_mul (isExteriorAlgebra_sheafifiedExteriorAlgebra J F).isUniversal
    hA.isUniversal i j U x y

/-- The isomorphism `sheafifiedPieceIso` sends `1` to `1`. -/
theorem sheafifiedPieceIso_one (hA : IsExteriorAlgebra A gen) (U : Cᵒᵖ) :
    ((hA.sheafifiedPieceIso 0).hom).val.app U ((sheafifiedExteriorAlgebra J F).one.eval U) =
      A.one.eval U :=
  IsUniversal.pieceIso_one (isExteriorAlgebra_sheafifiedExteriorAlgebra J F).isUniversal
    hA.isUniversal U

/-! ### The Koszul differential of a functional, transported -/

/-- The contraction by a linear form `φ`, from degree `p` to degree `q` for `q + 1 = p`. -/
def koszulD (hA : IsExteriorAlgebra A gen)
    (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) {p q : ℤ} (h : q + 1 = p) :
    A.piece p ⟶ A.piece q :=
  (hA.sheafifiedPieceIso p).inv ≫ _root_.SheafOfModules.koszulD J F φ h ≫
    (hA.sheafifiedPieceIso q).hom

/-- The isomorphism `sheafifiedPieceIso` commutes with the contractions. -/
theorem sheafifiedPieceIso_hom_comp_koszulD (hA : IsExteriorAlgebra A gen)
    (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) {p q : ℤ} (h : q + 1 = p) :
    (hA.sheafifiedPieceIso p).hom ≫ hA.koszulD φ h =
      _root_.SheafOfModules.koszulD J F φ h ≫ (hA.sheafifiedPieceIso q).hom := by
  simp only [koszulD, Iso.hom_inv_id_assoc]

/-- The square of a contraction is zero. -/
theorem koszulD_comp_koszulD (hA : IsExteriorAlgebra A gen)
    (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) {p q r : ℤ} (h : q + 1 = p)
    (h' : r + 1 = q) : hA.koszulD φ h ≫ hA.koszulD φ h' = 0 := by
  exact DCAG.iso_conj_comp_eq_zero _ _ _ (_root_.SheafOfModules.koszulD_comp_koszulD J F φ h h')

/-- Two contractions anticommute. -/
theorem koszulD_comp_koszulD_comm (hA : IsExteriorAlgebra A gen)
    (φ ψ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) {p q r : ℤ} (h : q + 1 = p)
    (h' : r + 1 = q) :
    hA.koszulD ψ h ≫ hA.koszulD φ h' = -(hA.koszulD φ h ≫ hA.koszulD ψ h') := by
  exact DCAG.iso_conj_comp_comm _ _ _
    (_root_.SheafOfModules.koszulD_comp_koszulD_comm J F φ ψ h h')

end Comparison

/-! ### The coordinate contractions of a finite free sheaf of modules, transported -/

section Coordinates

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  {A : GradedAlgebra.{w, w} (toRingCat J Osharp)}
  {gen : SheafOfModules.free (R := toRingCat J Osharp) ι ⟶ A.piece 1}

/-- The contraction by the coordinate `j` of a finite free module. -/
def coordKoszulD (hA : IsExteriorAlgebra A gen) (j : ι) {p q : ℤ} (h : q + 1 = p) :
    A.piece p ⟶ A.piece q :=
  hA.koszulD (DCAG.SheafOfModules.coordExteriorFunctional j) h

/-- The square of the contraction by a coordinate is zero. -/
theorem coordKoszulD_comp_coordKoszulD_self (hA : IsExteriorAlgebra A gen) (j : ι) {p q r : ℤ}
    (h : q + 1 = p) (h' : r + 1 = q) :
    hA.coordKoszulD j h ≫ hA.coordKoszulD j h' = 0 :=
  hA.koszulD_comp_koszulD _ h h'

end Coordinates

end SheafOfModules.GradedAlgebra.IsExteriorAlgebra

namespace SheafOfModules.TensorExteriorSymmetricAlgebras

/-! ### The contractions on the exterior powers of a bundle of algebras -/

section Bundle

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {F : SheafOfModules.{w} (toRingCat J Osharp)} (A : TensorExteriorSymmetricAlgebras J F)

/-- **The Koszul differential of a functional `φ` on the exterior powers of a bundle of tensor,
exterior and symmetric algebras of `F`.** The bundle's exterior algebra has the universal
property by its field `exterior_isExteriorAlgebra`, so this is the transported Koszul differential
at that field. -/
def koszulD (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) {p q : ℤ}
    (h : q + 1 = p) : A.exterior.piece p ⟶ A.exterior.piece q :=
  A.exterior_isExteriorAlgebra.koszulD φ h

/-- **The Koszul differential of a functional on the exterior powers of a bundle squares to
zero.** -/
theorem koszulD_comp_koszulD (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val)
    {p q r : ℤ} (h : q + 1 = p) (h' : r + 1 = q) : A.koszulD φ h ≫ A.koszulD φ h' = 0 :=
  A.exterior_isExteriorAlgebra.koszulD_comp_koszulD φ h h'

/-- **The Koszul differentials of two functionals on the exterior powers of a bundle
anticommute.** -/
theorem koszulD_comp_koszulD_comm
    (φ ψ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) {p q r : ℤ} (h : q + 1 = p)
    (h' : r + 1 = q) : A.koszulD ψ h ≫ A.koszulD φ h' = -(A.koszulD φ h ≫ A.koszulD ψ h') :=
  A.exterior_isExteriorAlgebra.koszulD_comp_koszulD_comm φ ψ h h'

end Bundle

section BundleCoordinates

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  (A : TensorExteriorSymmetricAlgebras J (SheafOfModules.free (R := toRingCat J Osharp) ι))

/-- **Contraction `δⱼ` by the `j`-th coordinate functional, on the exterior powers of a bundle of
algebras of the free sheaf of modules on a finite index type.** -/
def coordKoszulD (j : ι) {p q : ℤ} (h : q + 1 = p) :
    A.exterior.piece p ⟶ A.exterior.piece q :=
  A.exterior_isExteriorAlgebra.coordKoszulD j h

/-- The contraction by a coordinate is that by the linear form. -/
theorem coordKoszulD_eq_koszulD (j : ι) {p q : ℤ} (h : q + 1 = p) :
    A.coordKoszulD j h = A.koszulD (DCAG.SheafOfModules.coordExteriorFunctional j) h :=
  rfl

/-- **The square of a single coordinate contraction is zero** on the exterior powers of a
bundle. -/
theorem coordKoszulD_comp_coordKoszulD_self (j : ι) {p q r : ℤ} (h : q + 1 = p)
    (h' : r + 1 = q) : A.coordKoszulD j h ≫ A.coordKoszulD j h' = 0 :=
  A.exterior_isExteriorAlgebra.coordKoszulD_comp_coordKoszulD_self j h h'

end BundleCoordinates

end SheafOfModules.TensorExteriorSymmetricAlgebras

namespace DCAG.RegularSequence.KoszulChainData

/-! ### The contractions on the terms of the Koszul chain complex -/

section Chain

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {F : SheafOfModules.{w} (toRingCat J Osharp)}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras J F}
  {g : F ⟶ SheafOfModules.unit (toRingCat J Osharp)} (K : KoszulChainData A g)

/-- The term of degree `n` of the Koszul complex is the exterior power of degree `n`. -/
def chainXIso (n : ℤ) : A.exterior.piece n ≅ K.chain.X n :=
  eqToIso (K.chain_X n).symm

/-- **The Koszul differential of a functional `φ` on the terms of the Koszul chain complex.** It
is the differential on the exterior powers, read through the identification of a term of the
complex with an exterior power. -/
def koszulD (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) {p q : ℤ}
    (h : q + 1 = p) : K.chain.X p ⟶ K.chain.X q :=
  (K.chainXIso p).inv ≫ A.koszulD φ h ≫ (K.chainXIso q).hom

/-- **The Koszul differential of a functional on the terms of the Koszul chain complex squares to
zero.** -/
theorem koszulD_comp_koszulD (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val)
    {p q r : ℤ} (h : q + 1 = p) (h' : r + 1 = q) : K.koszulD φ h ≫ K.koszulD φ h' = 0 := by
  exact iso_conj_comp_eq_zero _ _ _ (A.koszulD_comp_koszulD φ h h')

/-- **The Koszul differentials of two functionals on the terms of the Koszul chain complex
anticommute.** -/
theorem koszulD_comp_koszulD_comm
    (φ ψ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) {p q r : ℤ} (h : q + 1 = p)
    (h' : r + 1 = q) : K.koszulD ψ h ≫ K.koszulD φ h' = -(K.koszulD φ h ≫ K.koszulD ψ h') := by
  exact iso_conj_comp_comm _ _ _ (A.koszulD_comp_koszulD_comm φ ψ h h')

end Chain

section ChainCoordinates

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras J
    (SheafOfModules.free (R := toRingCat J Osharp) ι)}
  {g : SheafOfModules.free (R := toRingCat J Osharp) ι ⟶
    SheafOfModules.unit (toRingCat J Osharp)} (K : KoszulChainData A g)

/-- **Contraction `δⱼ` by the `j`-th coordinate functional, on the terms of the Koszul chain
complex of a functional on the free sheaf of modules on a finite index type.** A consumer of this
operator never mentions the comparison with the realized exterior algebra, nor the equality of
objects identifying a term of the complex with an exterior power. -/
def coordKoszulD (j : ι) {p q : ℤ} (h : q + 1 = p) : K.chain.X p ⟶ K.chain.X q :=
  (K.chainXIso p).inv ≫ A.coordKoszulD j h ≫ (K.chainXIso q).hom

/-- The contractions by two coordinates anticommute. -/
theorem coordKoszulD_comp_coordKoszulD_comm (j k : ι) {p q r : ℤ} (h : q + 1 = p)
    (h' : r + 1 = q) :
    K.coordKoszulD k h ≫ K.coordKoszulD j h' = -(K.coordKoszulD j h ≫ K.coordKoszulD k h') :=
  K.koszulD_comp_koszulD_comm _ _ h h'

/-- **The square of a single coordinate contraction is zero** on the terms of the Koszul chain
complex. -/
theorem coordKoszulD_comp_coordKoszulD_self (j : ι) {p q r : ℤ} (h : q + 1 = p)
    (h' : r + 1 = q) : K.coordKoszulD j h ≫ K.coordKoszulD j h' = 0 :=
  K.koszulD_comp_koszulD _ h h'

/-- The contraction by a coordinate anticommutes with that by a linear form. -/
theorem koszulD_comp_coordKoszulD_comm (j : ι)
    (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w}
      (SheafOfModules.free (R := toRingCat J Osharp) ι).val)
    {p q r : ℤ} (h : q + 1 = p) (h' : r + 1 = q) :
    K.coordKoszulD j h ≫ K.koszulD φ h' = -(K.koszulD φ h ≫ K.coordKoszulD j h') :=
  K.koszulD_comp_koszulD_comm _ _ h h'

end ChainCoordinates

end DCAG.RegularSequence.KoszulChainData

end

/-
The triangle-completion half of Neeman's Lemma 7.6 in `D_{V(I)}(A)`, AxiomMath's
`Dualizing.PowerTorsionDerivedCategory A I hI` for a finitely generated ideal `I`.
-/
import FourierMukai.Scheme.AffineSupportedTStructure

@[expose] public section

namespace RelativeFM.NeemanFiniteSupportM4

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe u v

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

open RelativeFM

/-- The cohomological part of Neeman's Lemma 7.6.  If `E` and `F` are bounded
above by zero and `H⁰(E) → H⁰(F)` is epi, then every cone of the map is
bounded above by `-1`. -/
lemma cone_mem_standard_le_neg_one_of_epi {A : Type u} [CommRing A]
    (T : Triangle (AffineD A)) (hT : T ∈ distTriang (AffineD A))
    (hE : (AffineD.standardTStructure A).le 0 T.obj₁)
    (hF : (AffineD.standardTStructure A).le 0 T.obj₂)
    [Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map T.mor₁)] :
    (AffineD.standardTStructure A).le (-1) T.obj₃ := by
  change DerivedCategory.TStructure.t.le (-1) T.obj₃
  let _ : T.obj₁.IsLE 0 :=
    (DerivedCategory.TStructure.t.le_iff_isLE T.obj₁ 0).mp hE
  let _ : T.obj₂.IsLE 0 :=
    (DerivedCategory.TStructure.t.le_iff_isLE T.obj₂ 0).mp hF
  rw [DerivedCategory.TStructure.t.le_iff_isLE]
  let _ : T.obj₃.IsLE (-1) := (DerivedCategory.isLE_iff T.obj₃ (-1)).mpr (by
    intro i hi
    have hi0 : 0 ≤ i := by omega
    have hg : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂ = 0 := by
      by_cases hi' : i = 0
      · subst i
        exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 0).mp
          inferInstance
      · exact (DerivedCategory.isZero_of_isLE T.obj₂ 0 i (by omega)).eq_of_src _ _
    have hd : DerivedCategory.HomologySequence.δ T i (i + 1) (by omega) = 0 :=
      (DerivedCategory.isZero_of_isLE T.obj₁ 0 (i + 1) (by omega)).eq_of_tgt _ _
    let _ : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1)
        (by omega)).mpr hd
    let _ : Epi (0 : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₂ ⟶
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₃) := hg ▸ inferInstance
    exact IsZero.of_epi_zero
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₂)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₃))
  infer_instance

/-- Complete a supported `H⁰`-cover to an approximation triangle.  This is the
triangle-completion half of affine Neeman Lemma 7.6; the remaining geometric
input is construction of the cover by finite Koszul objects. -/
theorem exists_supported_triangle_of_h0_epi {A : Type u} [CommRing A] (I : Ideal A) (hI : I.FG)
    {E F : Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI} (f : E ⟶ F)
    (hE : (Recollement.AssemblyM6.powerTorsionStandardTStructure A I hI).le 0 E)
    (hF : (Recollement.AssemblyM6.powerTorsionStandardTStructure A I hI).le 0 F)
    [Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      ((Dualizing.derivedPowerTorsionProperty A I hI).ι.map f))] :
    ∃ (D : Dualizing.PowerTorsionDerivedCategory A I hI) (g : F ⟶ D)
      (h : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (Dualizing.PowerTorsionDerivedCategory A I hI) ∧
        (Recollement.AssemblyM6.powerTorsionStandardTStructure A I hI).le (-1) D := by
  obtain ⟨D, g, h, hT⟩ := distinguished_cocone_triangle f
  refine ⟨D, g, h, hT, ?_⟩
  change (AffineD.standardTStructure A).le (-1) D.obj
  let _ : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      ((((Dualizing.derivedPowerTorsionProperty A I hI).ι).mapTriangle.obj
        (Triangle.mk f g h)).mor₁)) := by
    change Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      ((Dualizing.derivedPowerTorsionProperty A I hI).ι.map f))
    infer_instance
  exact cone_mem_standard_le_neg_one_of_epi
    ((Dualizing.derivedPowerTorsionProperty A I hI).ι.mapTriangle.obj (Triangle.mk f g h)) hT hE hF

/-- Factor a map through the third term of a distinguished triangle when its
composite with the first map vanishes.  For the Koszul triangle
`A --f^n→ A → B_n`, this is precisely the principal Koszul factorization step. -/
lemma exists_factor_through_triangle_obj₃ {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (T : Triangle C) (hT : T ∈ distTriang C) {W : C} (α : T.obj₂ ⟶ W)
    (hα : T.mor₁ ≫ α = 0) :
    ∃ β : T.obj₃ ⟶ W, T.mor₂ ≫ β = α := by
  obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ T hT α hα
  exact ⟨β, hβ.symm⟩

end
end RelativeFM.NeemanFiniteSupportM4

#print axioms RelativeFM.NeemanFiniteSupportM4.cone_mem_standard_le_neg_one_of_epi
#print axioms RelativeFM.NeemanFiniteSupportM4.exists_supported_triangle_of_h0_epi
#print axioms RelativeFM.NeemanFiniteSupportM4.exists_factor_through_triangle_obj₃

module

public import BCHM.Session4.InductionBound
import BCHM.Session1.SystemsPush

public import BCHM.Session4.StageThresholdBoundary
public import BCHM.Session4.StageThresholdNef
public import BCHM.Session4.StageThresholdSurvive
public import BCHM.Session4.StageThresholdFloor
public import BCHM.Session4.StageRestoreRational
import BCHM.Session4.FaceStein
import BCHM.Session4.ExMarkedModification
import BCHM.Session4.StageDescend

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5 Bounded
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    {K Δ L J : Divisor X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

set_option maxHeartbeats 3500000 in
theorem thresholdModelData (hp : p.Prime)
    (hd : InScope p X) (m : ℚ) (h : RestrictionData π K Δ L J m)
    (T : Thresholds K Δ L J π) (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E)
    (hnew : ¬ T.w.f E.val ∈ T.before (T.level E)) :
    ∃ (Y : Variety k) (g : Modification Y X) (V : Prime Y) (K' B C M : Divisor Y),
      QFactorial Y ∧ Dlt K' B ∧ RationalDiv B ∧ Nef g.f (K'+B) ∧
      HasAmplePart (g.f ≫ π) B ∧ PullsTo g L M ∧ g.f V.val = T.w.f E.val ∧
      0 ≤ C ∧ QCartier C ∧ Nef g.f (-C) ∧
      QRel (g.f ≫ π) (K'+B) ((1+(m : ℝ)*T.level E) • M-C) ∧
      support C = g.f ⁻¹' T.before (T.level E) ∧ FloorLocus B = V.locus ∪ support C ∧
      ConnectedOver g.f (FloorLocus B) ∧
      g.f ⁻¹' (g.f '' FloorLocus B) = FloorLocus B ∧ B V = 1 ∧
      (∀ Q, Q ≠ V → (B Q = 1 ↔ C Q ≠ 0)) ∧
      (∃ b : ℚ, 0 < b ∧ (1+(m : ℝ)*T.level E) = b) := by
  obtain ⟨Ω,P,C,M,hΩ,hΩr,hΩa,hM,hrel,hP,hC,hPpush,hPC,hCimage,hΩE,hex,hPr,hCr,
    hunit,hExc,hPE,hCE,⟨r,hr⟩,H,v,hH,hv₀,hHA,hu,hlim⟩ := thresholdBoundaryWithFloor hp m h T E he hv
  obtain ⟨_,hc,hfac,hK,_,hL,_,_⟩ := h.1
  have hx := hK.1.1
  have hw := hΩ.1.2.1.1
  have hW : QFactorial T.W := fun D hD =>
    ⟨1,one_pos,by simpa using Graphs.Regular.integralCartier T.smooth D hD⟩
  have hin : InScope p T.W := ⟨hd.1,by rw [dimensionOfModification T.w]; exact hd.2⟩
  have hπ : ProjectiveOver (T.w.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp T.w.projective.1 hc.1.1,
      by rw [Category.assoc,hc.1.2,T.w.projective.2]⟩
  obtain ⟨φ,K',B',hY,hB',hnef',htK,htB,hneg⟩ :=
    dltNefOverBirational hp T.w hin hx hfac hW hΩ hex v hv₀ hH
      (nefOfAmple (Face.ampleFactor hw hπ T.w.projective rfl hu))
      (Face.ampleFactor hw hπ T.w.projective rfl hHA) hlim
  let g := factorModification (composeModification φ.a T.w) φ.b φ.ρ φ.projective φ.overBase.symm
  have hg : g.f = φ.ρ := rfl
  have hcomm : φ.a.f ≫ T.w.f = φ.b.f ≫ g.f := φ.overBase
  have hproj : ProjectiveOver (g.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp g.projective.1 hc.1.1,
      by rw [Category.assoc,hc.1.2,g.projective.2]⟩
  let ψ : BirationalContraction (T.w.f ≫ π) :=
    ⟨φ.Y,φ.normal,g.f ≫ π,hproj,φ.W,φ.normalW,φ.a,φ.b,
      by rw [← Category.assoc,hcomm,Category.assoc],φ.noExtraction⟩
  let b := 1+(m:ℝ)*T.level E
  obtain ⟨C',M',hC'0,hC'n,hM',hC',hrel',hNC,hP0⟩ :=
    thresholdNefRemainder T.w hx hw hc.1 φ g hg hY hL b htK htB hnef' hneg
      hΩ.1.2.1.2.2 hM hP hPpush hC hPC (realOfQRel hrel)
      (realCartierOfFactorial hW _) (realCartierOfFactorial hW _)
  have hC'r := Bounded.Marked.transportedRational φ hCr hC'
  have hC'q := qcOfRat hY hC'r
  obtain ⟨himage,V,I,hI,hIV,hV⟩ := thresholdRemainderSurvives φ T.w g hcomm hw hC hC'0 hC'q
    hPC hC' (realCartierOfFactorial hW _) hNC E hPE hCE (by rwa [hCimage])
  let Z₀ := T.before (T.level E)
  have hc' := NV.contractionOfModification g hx
  have hSat : support C' = g.f ⁻¹' Z₀ := by
    unfold Z₀
    rw [← hCimage,← himage]
    exact (supportSaturated φ.normal hc' C' hC'q hC'0 hC'n).symm
  have hZ₀ : IsClosed Z₀ := by
    have : IsProper T.w.f := isProper_of_isProjectiveMorphism _ T.w.projective.1
    unfold Z₀
    rw [← hCimage]
    exact T.w.f.isClosedMap _ (isClosedDivisorSupport C)
  have hcoef (Q : Prime φ.Y) : B' Q = 1 ↔ Q = V ∨ C' Q ≠ 0 := by
    obtain ⟨A,F,hA,hQ⟩ := Bounded.Marked.lifted φ Q
    have hPV (hF : F = E) : Q = V := by
      have hAI : A = I := (φ.a.primeOver hw E).unique (by simpa only [hF] using hA) hI
      apply Subtype.ext
      rw [← hQ,hAI,hIV]
    constructor
    · intro h
      have hF : Ω F = 1 := (htB A F Q hA hQ).symm.trans h
      rcases (hunit F).mp hF with hEx | hFE | hCF
      · by_cases hh : F = E
        · exact .inl (hPV hh)
        rcases hExc F hEx hh with hPF|hCF
        · exact (hPF (hP0 A F Q hA hQ)).elim
        exact .inr ((hC' A F Q hA hQ) ▸ hCF)
      · exact .inl (hPV hFE)
      exact .inr ((hC' A F Q hA hQ) ▸ hCF)
    · rintro (hQV|hCF)
      · rw [hQV]
        exact (htB I E V hI hIV).trans hΩE
      exact (htB A F Q hA hQ).trans ((hunit F).mpr (.inr (.inr
        ((hC' A F Q hA hQ).symm ▸ hCF))))
  have hFloor : FloorLocus B' = V.locus ∪ support C' := by
    ext z
    change (z ∈ ⋃ Q, ⋃ (_ : B' Q = 1), Q.locus) ↔ _
    simp only [Set.mem_iUnion,Set.mem_union,hcoef,support,Finsupp.mem_support_iff]
    constructor
    · rintro ⟨Q,rfl|hQ,hz⟩
      · exact .inl hz
      exact .inr ⟨Q,hQ,hz⟩
    · rintro (hz|⟨Q,hQ,hz⟩)
      · exact ⟨V,.inl rfl,hz⟩
      exact ⟨Q,.inr hQ,hz⟩
  have hExc' (Q : Prime φ.Y) (hQ : Exceptional g Q) : Q = V ∨ g.f Q.val ∈ Z₀ := by
    obtain ⟨A,F,hA,hF⟩ := Bounded.Marked.lifted φ Q
    have hmap : T.w.f F.val = g.f Q.val := by
      rw [← hA,← hF]
      exact congrArg (fun t : φ.W.S ⟶ X.S => t A.val) hcomm
    have hF' : Exceptional T.w F := by
      unfold Exceptional at hQ ⊢
      rwa [hmap]
    rcases (hcoef Q).mp ((htB A F Q hA hF).trans (hex F hF')) with h|h
    · exact .inl h
    right
    have hh : Q.val ∈ support C' := Set.mem_iUnion₂.mpr
      ⟨Q,Finsupp.mem_support_iff.mpr h,subset_closure rfl⟩
    rwa [hSat] at hh
  have hSat' : g.f ⁻¹' (g.f '' FloorLocus B') = FloorLocus B' := by
    rw [hFloor,hSat]
    exact thresholdFloorSaturated g hx φ.normal hfac V Z₀ hZ₀ hExc'
  have hconn : ConnectedOver g.f (FloorLocus B') := by
    rw [← hSat']
    exact ConnectedOver.preimageBase (contractionConnected φ.normal hc')
  have hB'r := Bounded.Marked.transportedRational φ hΩr htB
  obtain ⟨B,hB,hBr,hBf,hBa,hBle⟩ := Face.restoreRationalFraction hp ψ hπ hW hY
    hΩ hB' htK htB hB'r hΩa hneg
  have hBfl : FloorLocus B = FloorLocus B' := by
    have h (D : Divisor φ.Y) : support (Floor D) = FloorLocus D := by
      ext z
      simp [support,Floor,FloorLocus,Finsupp.mem_support_iff]
    rw [← h B,← h B',hBf]
  have hRelB : RelLinEq (g.f ≫ π) (K'+B) (K'+B') :=
    (realOfQRel hBle).congrDiff (by abel)
  have hN : Nef g.f (K'+B) := nefOfEquivalent g.projective φ.normal hnef'
    hB.1.2.1.2.2 (relativeLinFactor g.f hRelB.symm)
  have hMr := ratOfQC (qCartierOfPull g hx φ.normal hL hM')
  have hb : b = ((1+m*r : ℚ) : ℝ) := by simp [b,hr]
  have htarget : RationalDiv (b • M'-C') := by
    intro Q
    obtain ⟨a,ha⟩ := hMr Q
    obtain ⟨d,hd⟩ := hC'r Q
    exact ⟨(1+m*r)*a-d,by
      rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hb,ha,hd,Rat.cast_sub,Rat.cast_mul]⟩
  refine ⟨φ.Y,g,V,K',B,C',M',hY,hB,hBr,hN,hBa,hM',hV,hC'0,hC'q,hC'n,
    qRelOfReal (ratAdd (ratOfCanonical hB.1.2.1.2.1) hBr) htarget (hRelB.trans hrel'),
    hSat,hBfl.trans hFloor,hBfl.symm ▸ hconn,by rwa [hBfl],?_,?_,1+m*r,?_,hb⟩
  · have he : B' V = 1 := (hcoef V).mpr (.inl rfl)
    have hh := congrArg (fun D : Divisor φ.Y => D V) hBf
    change Floor B V = Floor B' V at hh
    by_contra hn
    simp [Floor,he,hn] at hh
  · intro Q hQ
    have hh := congrArg (fun D : Divisor φ.Y => D Q) hBf
    change Floor B Q = Floor B' Q at hh
    have he : B Q = 1 ↔ B' Q = 1 := by
      by_cases h : B Q = 1 <;> by_cases h' : B' Q = 1 <;> simp [Floor,h,h'] at hh ⊢
    exact he.trans ((hcoef Q).trans (or_iff_right hQ))
  · have hrpos : 0 < (r : ℝ) := hr ▸ div_pos (sub_pos.mpr (T.small.2.2 E he).2) hv
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.2.2.2.1 (by exact_mod_cast hrpos.le))

theorem thresholdModelProof (hp : p.Prime)
    (hd : InScope p X) (m : ℚ) (h : RestrictionData π K Δ L J m)
    (T : Thresholds K Δ L J π) (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E)
    (hnew : ¬ T.w.f E.val ∈ T.before (T.level E)) :
    ∃ (Y : Variety k) (g : Modification Y X) (V : Prime Y) (K' B C M : Divisor Y),
      QFactorial Y ∧ Dlt K' B ∧ RationalDiv B ∧ Nef g.f (K'+B) ∧
      HasAmplePart (g.f ≫ π) B ∧ PullsTo g L M ∧ g.f V.val = T.w.f E.val ∧
      0 ≤ C ∧ QCartier C ∧ Nef g.f (-C) ∧
      QRel (g.f ≫ π) (K'+B) ((1+(m : ℝ)*T.level E) • M-C) ∧
      support C = g.f ⁻¹' T.before (T.level E) ∧ FloorLocus B = V.locus ∪ support C ∧
      ConnectedOver g.f (FloorLocus B) := by
  obtain ⟨Y,g,V,K',B,C,M,hY,hB,hBr,hN,hBa,hM',hV,hC'0,hC'q,hC'n,hrel,hSat,hFl,
    hconn,_⟩ := thresholdModelData hp hd m h T E he hv hnew
  exact ⟨Y,g,V,K',B,C,M,hY,hB,hBr,hN,hBa,hM',hV,hC'0,hC'q,hC'n,hrel,hSat,hFl,hconn⟩

-- @supports bpf:restriction
-- @proof bpf:thresholdModel | 9742 | research
/-- At a threshold adding a new centre there is a nef endpoint over the
original variety where precisely the new prime and the inverse image of
the previous union form the floor. -/
theorem thresholdModel [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (m : ℚ) (h : RestrictionData π K Δ L J m)
    (T : Thresholds K Δ L J π) (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E)
    (hnew : ¬ T.w.f E.val ∈ T.before (T.level E)) :
    ∃ (Y : Variety k) (g : Modification Y X) (V : Prime Y) (K' B C M : Divisor Y),
      QFactorial Y ∧ Dlt K' B ∧ RationalDiv B ∧ Nef g.f (K'+B) ∧
      HasAmplePart (g.f ≫ π) B ∧ PullsTo g L M ∧ g.f V.val = T.w.f E.val ∧
      0 ≤ C ∧ QCartier C ∧ Nef g.f (-C) ∧
      QRel (g.f ≫ π) (K'+B) ((1+(m : ℝ)*T.level E) • M-C) ∧
      support C = g.f ⁻¹' T.before (T.level E) ∧ FloorLocus B = V.locus ∪ support C ∧
      ConnectedOver g.f (FloorLocus B) := by
  exact thresholdModelProof hp hd m h T E he hv hnew

end BCHM.BPF
end

import JSProofs.ReactDispatchClick
import JSProofs.ReactNoop

/-!
# A click's two passes from one start (zippy docs/react-proofs.md)

`PagePre`: the page facts `click_bubble` and `click_capture` share (react-dom's module record and functions, the
button's node and fibers, React's shared internals), as one structure (generated from `click_bubble`'s premises),
carried through frames: `PagePre.frameT` through footprints that write no binding and no property of the objects React
reads (Telescope's own steps, the no-op's call). `click_bubble'`/`click_capture'`: the two passes from `PagePre`.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)
open ReactFacts (BindIs)
open ReactDispatchClick

namespace ReactClickBoth

/-- The page facts both passes use, at state `w`. -/
structure PagePre (w : State) (g : EnvId) (bG : HashMap JSStr Binding) (oG : Option EnvId) (bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding) (fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn : ObjId) (dDD dD dE dP dCI dT dBT dC dN dBU : FuncData) (k : JSStr) (RSI RDSI : ObjId) (tv pv : Value) (te tc rpe rpc : Bool) (kP : JSStr) (bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool) : Prop where
  hlt : fo < w.heap.size
  hk : (w.objEntry fo).kind = .func dDD
  hcode : dDD.code = DDEGen.dispatchDiscreteEvent_func
  hcls : dDD.isClassCtor = false
  hmode : dDD.thisMode = .strict
  hDDg : dDD.env = g
  hDo : fD < w.heap.size
  hDk : (w.objEntry fD).kind = .func dD
  hDcode : dD.code = DEVGen.dispatchEvent_func
  hDcls : dD.isClassCtor = false
  hDmode : dD.thisMode = .strict
  hDg : dD.env = g
  hGST : bG[JSStr.ofString "ReactSharedInternals"]? = some bdST
  hGSTv : bdST.value = some (.obj RSI)
  hGSD : bG[JSStr.ofString "ReactDOMSharedInternals"]? = some bdSD
  hGSDv : bdSD.value = some (.obj RDSI)
  hGDE : bG[JSStr.ofString "dispatchEvent"]? = some bdDE
  hGDEv : bdDE.value = some (.obj fD)
  hRSI : RSI < w.heap.size
  hRSIk : (w.objEntry RSI).kind.isPlain = true
  hRSIt : (w.objEntry RSI).props.get? (.str (JSStr.ofString "T")) = some (.data tv true te tc)
  hRDSI : RDSI < w.heap.size
  hRDSIk : (w.objEntry RDSI).kind.isPlain = true
  hRDSIp : (w.objEntry RDSI).props.get? (.str (JSStr.ofString "p")) = some (.data pv true rpe rpc)
  dTD : RSI ≠ RDSI
  dTE : RSI ≠ fD
  dDE : RDSI ≠ fD
  hGKP : bG[JSStr.ofString "internalPropsKey"]? = some bdKP
  hGKPv : bdKP.value = some (.str kP)
  hGKPm : bdKP.mutable = true
  hkT : k ≠ JSStr.ofString "T" ∧ k ≠ JSStr.ofString "p"
  hkPT : kP ≠ JSStr.ofString "T" ∧ kP ≠ JSStr.ofString "p"
  hG : g < w.envs.size
  hGe : Scope.declLike? (w.envEntry g) = some (bG, oG)
  hGN : bG[JSStr.ofString "_enabled"]? = some bdN
  hGNv : bdN.value = some (.bool true)
  hGE : bG[JSStr.ofString "findInstanceBlockingEvent"]? = some bdE
  hGEv : bdE.value = some (.obj fE)
  hGP : bG[JSStr.ofString "dispatchEventForPluginEventSystem"]? = some bdP
  hGPv : bdP.value = some (.obj fP)
  hGCI : bG[JSStr.ofString "clearIfContinuousEvent"]? = some bdCI
  hGCIv : bdCI.value = some (.obj fCI)
  hGT : bG[JSStr.ofString "getEventTarget"]? = some bdT
  hGTv : bdT.value = some (.obj fT)
  hGB : bG[JSStr.ofString "findInstanceBlockingTarget"]? = some bdB
  hGBv : bdB.value = some (.obj fBT)
  hGR : bG[JSStr.ofString "return_targetInst"]? = some bdR
  hGRm : bdR.mutable = true
  hGRv : bdR.value.isSome = true
  hGC : bG[JSStr.ofString "getClosestInstanceFromNode"]? = some bdC
  hGCv : bdC.value = some (.obj fC)
  hGNM : bG[JSStr.ofString "getNearestMountedFiber"]? = some bdNM
  hGNMv : bdNM.value = some (.obj fN)
  hGK : bG[JSStr.ofString "internalInstanceKey"]? = some bdK
  hGKv : bdK.value = some (.str k)
  hGBU : bG[JSStr.ofString "batchedUpdates$1"]? = some bdBU
  hGBUv : bdBU.value = some (.obj fBU)
  hGI : bG[JSStr.ofString "isInsideEventHandler"]? = some bdI
  hGIv : bdI.value = some (.bool false)
  hGIm : bdI.mutable = true
  hGRT : bG[JSStr.ofString "restoreTarget"]? = some bdRT
  hGRTv : bdRT.value = some .null
  hGRQ : bG[JSStr.ofString "restoreQueue"]? = some bdRQ
  hGRQv : bdRQ.value = some .null
  hEo : fE < w.heap.size
  hEk : (w.objEntry fE).kind = .func dE
  hEcode : dE.code = FIBEGen.findInstanceBlockingEvent_func
  hEcls : dE.isClassCtor = false
  hEmode : dE.thisMode = .strict
  hEg : dE.env = g
  hPo : fP < w.heap.size
  hPk : (w.objEntry fP).kind = .func dP
  hPcode : dP.code = DEPGen.dispatchEventForPluginEventSystem_func
  hPcls : dP.isClassCtor = false
  hPmode : dP.thisMode = .strict
  hPg : dP.env = g
  hFP : (w.realms[dP.realm]!.intrinsics["%Function.prototype%"]?).isSome = true
  hCIo : fCI < w.heap.size
  hCIk : (w.objEntry fCI).kind = .func dCI
  hCIcode : dCI.code = CICGen.clearIfContinuousEvent_func
  hCIcls : dCI.isClassCtor = false
  hCImode : dCI.thisMode = .strict
  hTo : fT < w.heap.size
  hTk : (w.objEntry fT).kind = .func dT
  hTcode : dT.code = GETGen.getEventTarget_func
  hTcls : dT.isClassCtor = false
  hTmode : dT.thisMode = .strict
  hBo : fBT < w.heap.size
  hBk : (w.objEntry fBT).kind = .func dBT
  hBcode : dBT.code = FIBTGen.findInstanceBlockingTarget_func
  hBcls : dBT.isClassCtor = false
  hBmode : dBT.thisMode = .strict
  hBg : dBT.env = g
  hCo : fC < w.heap.size
  hCk : (w.objEntry fC).kind = .func dC
  hCcode : dC.code = GCIGen.getClosestInstanceFromNode_func
  hCcls : dC.isClassCtor = false
  hCmode : dC.thisMode = .strict
  hCg : dC.env = g
  hNo : fN < w.heap.size
  hNk : (w.objEntry fN).kind = .func dN
  hNcode : dN.code = GNMGen.getNearestMountedFiber_func
  hNcls : dN.isClassCtor = false
  hNmode : dN.thisMode = .strict
  hBUo : fBU < w.heap.size
  hBUk : (w.objEntry fBU).kind = .func dBU
  hBUcode : dBU.code = BUGen.fn2_func
  hBUcls : dBU.isClassCtor = false
  hBUmode : dBU.thisMode = .strict
  hBUg : dBU.env = g
  hB : B < w.heap.size
  hBpk : (w.objEntry B).kind.isPlain = true
  hBx : (w.objEntry B).props.get? (.str k) = some (.data (.obj X) bw be bc)
  hX : X < w.heap.size
  hXk : (w.objEntry X).kind.isPlain = true
  hXt : (w.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) xw xe xc)
  hXa : (w.objEntry X).props.get? (.str "alternate") = some (.data (.obj XA) aw ae ac)
  hXr : (w.objEntry X).props.get? (.str "return") = some (.data (.obj C) yw ye yc)
  hC : C < w.heap.size
  hCpk : (w.objEntry C).kind.isPlain = true
  hCt : (w.objEntry C).props.get? (.str "tag") = some (.data (.num (F64.fin false 0 (-1074))) cw ce cc)
  hCr : (w.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) dw de dc)
  hRt : Rt < w.heap.size
  hRtk : (w.objEntry Rt).kind.isPlain = true
  hRtr : (w.objEntry Rt).props.get? (.str "return") = some (.data .null rw re rc)
  hRtt : (w.objEntry Rt).props.get? (.str "tag") = some (.data (.num (F64.fin false 6755399441055744 (-51))) qw qe qc)
  hRts : (w.objEntry Rt).props.get? (.str "stateNode") = some (.data (.obj SN) sw se sc)
  hSN : SN < w.heap.size
  hSNk : (w.objEntry SN).kind.isPlain = true
  hSNc : (w.objEntry SN).props.get? (.str "containerInfo") = some (.data (.obj Ctn) pw pe pc)

theorem contains_false {fp : Footprint} {o : ObjId} {os : List ObjId} (ho : o ∈ os)
    (hp : ∀ p ∈ fp.props, p.1 ∉ os) (k : PropKey) : fp.props.contains (o, k) = false := by
  cases hc : fp.props.contains (o, k)
  · rfl
  · exact absurd ho (hp _ (List.contains_iff_mem.mp hc))

set_option maxRecDepth 40000 in
/-- **Through a frame writing no binding and no property of the objects React reads.** -/
theorem PagePre.frameT {w : State} {g : EnvId} {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding} {fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn : ObjId} {dDD dD dE dP dCI dT dBT dC dN dBU : FuncData} {k : JSStr} {RSI RDSI : ObjId} {tv pv : Value} {te tc rpe rpc : Bool} {kP : JSStr} {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool} {w' : State} {fp : Footprint}
    (hP : PagePre w g bG oG bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn dDD dD dE dP dCI dT dBT dC dN dBU k RSI RDSI tv pv te tc rpe rpc kP bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc) (hF : Frame fp w w') (hb : fp.binds = []) (hp : ∀ p ∈ fp.props, p.1 ∉ [B, C, RDSI, RSI, Rt, SN, X]) :
    PagePre w' g bG oG bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn dDD dD dE dP dCI dT dBT dC dN dBU k RSI RDSI tv pv te tc rpe rpc kP bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc where
  hlt := Nat.lt_of_lt_of_le hP.hlt hF.heap_le
  hk := by rw [kind_frame hF hP.hlt]; exact hP.hk
  hcode := hP.hcode
  hcls := hP.hcls
  hmode := hP.hmode
  hDDg := hP.hDDg
  hDo := Nat.lt_of_lt_of_le hP.hDo hF.heap_le
  hDk := by rw [kind_frame hF hP.hDo]; exact hP.hDk
  hDcode := hP.hDcode
  hDcls := hP.hDcls
  hDmode := hP.hDmode
  hDg := hP.hDg
  hGST := hP.hGST
  hGSTv := hP.hGSTv
  hGSD := hP.hGSD
  hGSDv := hP.hGSDv
  hGDE := hP.hGDE
  hGDEv := hP.hGDEv
  hRSI := Nat.lt_of_lt_of_le hP.hRSI hF.heap_le
  hRSIk := by rw [kind_frame hF hP.hRSI]; exact hP.hRSIk
  hRSIt := by rw [props_frame hF hP.hRSI (contains_false (by simp) hp _)]; exact hP.hRSIt
  hRDSI := Nat.lt_of_lt_of_le hP.hRDSI hF.heap_le
  hRDSIk := by rw [kind_frame hF hP.hRDSI]; exact hP.hRDSIk
  hRDSIp := by rw [props_frame hF hP.hRDSI (contains_false (by simp) hp _)]; exact hP.hRDSIp
  dTD := hP.dTD
  dTE := hP.dTE
  dDE := hP.dDE
  hGKP := hP.hGKP
  hGKPv := hP.hGKPv
  hGKPm := hP.hGKPm
  hkT := hP.hkT
  hkPT := hP.hkPT
  hG := Nat.lt_of_lt_of_le hP.hG hF.envs_le
  hGe := by rw [envEntry_frame hF hP.hG (by simp [hb])]; exact hP.hGe
  hGN := hP.hGN
  hGNv := hP.hGNv
  hGE := hP.hGE
  hGEv := hP.hGEv
  hGP := hP.hGP
  hGPv := hP.hGPv
  hGCI := hP.hGCI
  hGCIv := hP.hGCIv
  hGT := hP.hGT
  hGTv := hP.hGTv
  hGB := hP.hGB
  hGBv := hP.hGBv
  hGR := hP.hGR
  hGRm := hP.hGRm
  hGRv := hP.hGRv
  hGC := hP.hGC
  hGCv := hP.hGCv
  hGNM := hP.hGNM
  hGNMv := hP.hGNMv
  hGK := hP.hGK
  hGKv := hP.hGKv
  hGBU := hP.hGBU
  hGBUv := hP.hGBUv
  hGI := hP.hGI
  hGIv := hP.hGIv
  hGIm := hP.hGIm
  hGRT := hP.hGRT
  hGRTv := hP.hGRTv
  hGRQ := hP.hGRQ
  hGRQv := hP.hGRQv
  hEo := Nat.lt_of_lt_of_le hP.hEo hF.heap_le
  hEk := by rw [kind_frame hF hP.hEo]; exact hP.hEk
  hEcode := hP.hEcode
  hEcls := hP.hEcls
  hEmode := hP.hEmode
  hEg := hP.hEg
  hPo := Nat.lt_of_lt_of_le hP.hPo hF.heap_le
  hPk := by rw [kind_frame hF hP.hPo]; exact hP.hPk
  hPcode := hP.hPcode
  hPcls := hP.hPcls
  hPmode := hP.hPmode
  hPg := hP.hPg
  hFP := by rw [hF.realms_eq]; exact hP.hFP
  hCIo := Nat.lt_of_lt_of_le hP.hCIo hF.heap_le
  hCIk := by rw [kind_frame hF hP.hCIo]; exact hP.hCIk
  hCIcode := hP.hCIcode
  hCIcls := hP.hCIcls
  hCImode := hP.hCImode
  hTo := Nat.lt_of_lt_of_le hP.hTo hF.heap_le
  hTk := by rw [kind_frame hF hP.hTo]; exact hP.hTk
  hTcode := hP.hTcode
  hTcls := hP.hTcls
  hTmode := hP.hTmode
  hBo := Nat.lt_of_lt_of_le hP.hBo hF.heap_le
  hBk := by rw [kind_frame hF hP.hBo]; exact hP.hBk
  hBcode := hP.hBcode
  hBcls := hP.hBcls
  hBmode := hP.hBmode
  hBg := hP.hBg
  hCo := Nat.lt_of_lt_of_le hP.hCo hF.heap_le
  hCk := by rw [kind_frame hF hP.hCo]; exact hP.hCk
  hCcode := hP.hCcode
  hCcls := hP.hCcls
  hCmode := hP.hCmode
  hCg := hP.hCg
  hNo := Nat.lt_of_lt_of_le hP.hNo hF.heap_le
  hNk := by rw [kind_frame hF hP.hNo]; exact hP.hNk
  hNcode := hP.hNcode
  hNcls := hP.hNcls
  hNmode := hP.hNmode
  hBUo := Nat.lt_of_lt_of_le hP.hBUo hF.heap_le
  hBUk := by rw [kind_frame hF hP.hBUo]; exact hP.hBUk
  hBUcode := hP.hBUcode
  hBUcls := hP.hBUcls
  hBUmode := hP.hBUmode
  hBUg := hP.hBUg
  hB := Nat.lt_of_lt_of_le hP.hB hF.heap_le
  hBpk := by rw [kind_frame hF hP.hB]; exact hP.hBpk
  hBx := by rw [props_frame hF hP.hB (contains_false (by simp) hp _)]; exact hP.hBx
  hX := Nat.lt_of_lt_of_le hP.hX hF.heap_le
  hXk := by rw [kind_frame hF hP.hX]; exact hP.hXk
  hXt := by rw [props_frame hF hP.hX (contains_false (by simp) hp _)]; exact hP.hXt
  hXa := by rw [props_frame hF hP.hX (contains_false (by simp) hp _)]; exact hP.hXa
  hXr := by rw [props_frame hF hP.hX (contains_false (by simp) hp _)]; exact hP.hXr
  hC := Nat.lt_of_lt_of_le hP.hC hF.heap_le
  hCpk := by rw [kind_frame hF hP.hC]; exact hP.hCpk
  hCt := by rw [props_frame hF hP.hC (contains_false (by simp) hp _)]; exact hP.hCt
  hCr := by rw [props_frame hF hP.hC (contains_false (by simp) hp _)]; exact hP.hCr
  hRt := Nat.lt_of_lt_of_le hP.hRt hF.heap_le
  hRtk := by rw [kind_frame hF hP.hRt]; exact hP.hRtk
  hRtr := by rw [props_frame hF hP.hRt (contains_false (by simp) hp _)]; exact hP.hRtr
  hRtt := by rw [props_frame hF hP.hRt (contains_false (by simp) hp _)]; exact hP.hRtt
  hRts := by rw [props_frame hF hP.hRt (contains_false (by simp) hp _)]; exact hP.hRts
  hSN := Nat.lt_of_lt_of_le hP.hSN hF.heap_le
  hSNk := by rw [kind_frame hF hP.hSN]; exact hP.hSNk
  hSNc := by rw [props_frame hF hP.hSN (contains_false (by simp) hp _)]; exact hP.hSNc

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **After the capture pass**: through its footprint, with the bindings it writes (`return_targetInst`, the handler
flag) and the properties it restores (`T`, `p`) from its post. -/
theorem PagePre.afterCapture {w : State} {g : EnvId} {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding} {fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn : ObjId} {dDD dD dE dP dCI dT dBT dC dN dBU : FuncData} {k : JSStr} {RSI RDSI : ObjId} {tv pv : Value} {te tc rpe rpc : Bool} {kP : JSStr} {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool} {w' : State}
    (hP : PagePre w g bG oG bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn dDD dD dE dP dCI dT dBT dC dN dBU k RSI RDSI tv pv te tc rpe rpc kP bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc) (hF : Frame ((ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union ((ReactBatched.fpI g).union {}))) w w')
    (hT : ReactFacts.PropIs w' RSI (JSStr.ofString "T") tv) (hp : ReactFacts.PropIs w' RDSI (JSStr.ofString "p") pv)
    (hR : BindIs w' g (JSStr.ofString "return_targetInst") (.obj X))
    (hI : BindIs w' g (JSStr.ofString "isInsideEventHandler") (.bool false)) :
    ∃ (bG' : HashMap JSStr Binding) (bdR' bdI' : Binding) (te' tc' rpe' rpc' : Bool), PagePre w' g bG' oG bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR' bdC bdNM bdK bdBU bdI' bdRT bdRQ fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn dDD dD dE dP dCI dT dBT dC dN dBU k RSI RDSI tv pv te' tc' rpe' rpc' kP bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc := by
  obtain ⟨bG', hd', hag⟩ := declLike_frame hF hP.hG hP.hGe
  obtain ⟨bmR, oR, bdR', hdR, hbR, hvR, hmR⟩ := hR
  obtain ⟨bmI, oI, bdI', hdI, hbI, hvI, hmI⟩ := hI
  rw [hd'] at hdR hdI
  simp only [Option.some.injEq, Prod.mk.injEq] at hdR hdI
  obtain ⟨rfl, -⟩ := hdR
  obtain ⟨rfl, -⟩ := hdI
  obtain ⟨te', tc', hTp⟩ := hT
  obtain ⟨rpe', rpc', hpp⟩ := hp
  have ag : ∀ x, x ≠ JSStr.ofString "return_targetInst" → x ≠ JSStr.ofString "isInsideEventHandler" →
      bG'[x]? = bG[x]? := fun x h1 h2 => hag x (by
        simp [ReactDispatchDiscrete.FPD, ReactDispatchEvent.fpB, ReactBatched.fpI, Footprint.union]
        exact ⟨h1, h2⟩)
  have pr : ∀ o (k : JSStr), o < w.heap.size → k ≠ JSStr.ofString "T" → k ≠ JSStr.ofString "p" →
      (w'.objEntry o).props.get? (.str k) = (w.objEntry o).props.get? (.str k) := fun o k ho h1 h2 =>
    props_frame hF ho (by
      cases hc : (((ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union ((ReactBatched.fpI g).union {})))).props.contains (o, .str k)
      · rfl
      · exfalso
        simp [ReactDispatchDiscrete.FPD, ReactDispatchEvent.fpB, ReactBatched.fpI, Footprint.union] at hc
        rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
        · exact h1 hc
        · exact h2 hc)
  refine ⟨bG', bdR', bdI', te', tc', rpe', rpc', ?_⟩
  exact {
    hlt := Nat.lt_of_lt_of_le hP.hlt hF.heap_le
    hk := by rw [kind_frame hF hP.hlt]; exact hP.hk
    hcode := hP.hcode
    hcls := hP.hcls
    hmode := hP.hmode
    hDDg := hP.hDDg
    hDo := Nat.lt_of_lt_of_le hP.hDo hF.heap_le
    hDk := by rw [kind_frame hF hP.hDo]; exact hP.hDk
    hDcode := hP.hDcode
    hDcls := hP.hDcls
    hDmode := hP.hDmode
    hDg := hP.hDg
    hGST := by rw [ag _ (by decide) (by decide)]; exact hP.hGST
    hGSTv := hP.hGSTv
    hGSD := by rw [ag _ (by decide) (by decide)]; exact hP.hGSD
    hGSDv := hP.hGSDv
    hGDE := by rw [ag _ (by decide) (by decide)]; exact hP.hGDE
    hGDEv := hP.hGDEv
    hRSI := Nat.lt_of_lt_of_le hP.hRSI hF.heap_le
    hRSIk := by rw [kind_frame hF hP.hRSI]; exact hP.hRSIk
    hRSIt := hTp
    hRDSI := Nat.lt_of_lt_of_le hP.hRDSI hF.heap_le
    hRDSIk := by rw [kind_frame hF hP.hRDSI]; exact hP.hRDSIk
    hRDSIp := hpp
    dTD := hP.dTD
    dTE := hP.dTE
    dDE := hP.dDE
    hGKP := by rw [ag _ (by decide) (by decide)]; exact hP.hGKP
    hGKPv := hP.hGKPv
    hGKPm := hP.hGKPm
    hkT := hP.hkT
    hkPT := hP.hkPT
    hG := Nat.lt_of_lt_of_le hP.hG hF.envs_le
    hGe := hd'
    hGN := by rw [ag _ (by decide) (by decide)]; exact hP.hGN
    hGNv := hP.hGNv
    hGE := by rw [ag _ (by decide) (by decide)]; exact hP.hGE
    hGEv := hP.hGEv
    hGP := by rw [ag _ (by decide) (by decide)]; exact hP.hGP
    hGPv := hP.hGPv
    hGCI := by rw [ag _ (by decide) (by decide)]; exact hP.hGCI
    hGCIv := hP.hGCIv
    hGT := by rw [ag _ (by decide) (by decide)]; exact hP.hGT
    hGTv := hP.hGTv
    hGB := by rw [ag _ (by decide) (by decide)]; exact hP.hGB
    hGBv := hP.hGBv
    hGR := hbR
    hGRm := hmR
    hGRv := by rw [hvR]; rfl
    hGC := by rw [ag _ (by decide) (by decide)]; exact hP.hGC
    hGCv := hP.hGCv
    hGNM := by rw [ag _ (by decide) (by decide)]; exact hP.hGNM
    hGNMv := hP.hGNMv
    hGK := by rw [ag _ (by decide) (by decide)]; exact hP.hGK
    hGKv := hP.hGKv
    hGBU := by rw [ag _ (by decide) (by decide)]; exact hP.hGBU
    hGBUv := hP.hGBUv
    hGI := hbI
    hGIv := hvI
    hGIm := hmI
    hGRT := by rw [ag _ (by decide) (by decide)]; exact hP.hGRT
    hGRTv := hP.hGRTv
    hGRQ := by rw [ag _ (by decide) (by decide)]; exact hP.hGRQ
    hGRQv := hP.hGRQv
    hEo := Nat.lt_of_lt_of_le hP.hEo hF.heap_le
    hEk := by rw [kind_frame hF hP.hEo]; exact hP.hEk
    hEcode := hP.hEcode
    hEcls := hP.hEcls
    hEmode := hP.hEmode
    hEg := hP.hEg
    hPo := Nat.lt_of_lt_of_le hP.hPo hF.heap_le
    hPk := by rw [kind_frame hF hP.hPo]; exact hP.hPk
    hPcode := hP.hPcode
    hPcls := hP.hPcls
    hPmode := hP.hPmode
    hPg := hP.hPg
    hFP := by rw [hF.realms_eq]; exact hP.hFP
    hCIo := Nat.lt_of_lt_of_le hP.hCIo hF.heap_le
    hCIk := by rw [kind_frame hF hP.hCIo]; exact hP.hCIk
    hCIcode := hP.hCIcode
    hCIcls := hP.hCIcls
    hCImode := hP.hCImode
    hTo := Nat.lt_of_lt_of_le hP.hTo hF.heap_le
    hTk := by rw [kind_frame hF hP.hTo]; exact hP.hTk
    hTcode := hP.hTcode
    hTcls := hP.hTcls
    hTmode := hP.hTmode
    hBo := Nat.lt_of_lt_of_le hP.hBo hF.heap_le
    hBk := by rw [kind_frame hF hP.hBo]; exact hP.hBk
    hBcode := hP.hBcode
    hBcls := hP.hBcls
    hBmode := hP.hBmode
    hBg := hP.hBg
    hCo := Nat.lt_of_lt_of_le hP.hCo hF.heap_le
    hCk := by rw [kind_frame hF hP.hCo]; exact hP.hCk
    hCcode := hP.hCcode
    hCcls := hP.hCcls
    hCmode := hP.hCmode
    hCg := hP.hCg
    hNo := Nat.lt_of_lt_of_le hP.hNo hF.heap_le
    hNk := by rw [kind_frame hF hP.hNo]; exact hP.hNk
    hNcode := hP.hNcode
    hNcls := hP.hNcls
    hNmode := hP.hNmode
    hBUo := Nat.lt_of_lt_of_le hP.hBUo hF.heap_le
    hBUk := by rw [kind_frame hF hP.hBUo]; exact hP.hBUk
    hBUcode := hP.hBUcode
    hBUcls := hP.hBUcls
    hBUmode := hP.hBUmode
    hBUg := hP.hBUg
    hB := Nat.lt_of_lt_of_le hP.hB hF.heap_le
    hBpk := by rw [kind_frame hF hP.hB]; exact hP.hBpk
    hBx := by rw [pr _ _ hP.hB hP.hkT.1 hP.hkT.2]; exact hP.hBx
    hX := Nat.lt_of_lt_of_le hP.hX hF.heap_le
    hXk := by rw [kind_frame hF hP.hX]; exact hP.hXk
    hXt := by rw [pr _ _ hP.hX (by decide) (by decide)]; exact hP.hXt
    hXa := by rw [pr _ _ hP.hX (by decide) (by decide)]; exact hP.hXa
    hXr := by rw [pr _ _ hP.hX (by decide) (by decide)]; exact hP.hXr
    hC := Nat.lt_of_lt_of_le hP.hC hF.heap_le
    hCpk := by rw [kind_frame hF hP.hC]; exact hP.hCpk
    hCt := by rw [pr _ _ hP.hC (by decide) (by decide)]; exact hP.hCt
    hCr := by rw [pr _ _ hP.hC (by decide) (by decide)]; exact hP.hCr
    hRt := Nat.lt_of_lt_of_le hP.hRt hF.heap_le
    hRtk := by rw [kind_frame hF hP.hRt]; exact hP.hRtk
    hRtr := by rw [pr _ _ hP.hRt (by decide) (by decide)]; exact hP.hRtr
    hRtt := by rw [pr _ _ hP.hRt (by decide) (by decide)]; exact hP.hRtt
    hRts := by rw [pr _ _ hP.hRt (by decide) (by decide)]; exact hP.hRts
    hSN := Nat.lt_of_lt_of_le hP.hSN hF.heap_le
    hSNk := by rw [kind_frame hF hP.hSN]; exact hP.hSNk
    hSNc := by rw [pr _ _ hP.hSN (by decide) (by decide)]; exact hP.hSNc
  }

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- `click_bubble` from `PagePre`. -/
theorem click_bubble' {m : Nat} {h : σ} {HI : σ → Prop} {w : State} {g : EnvId} {CC : Nat} {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding} {fo fD fE fP fCI fT fBT fC fN fBU E B X XA C Rt SN Ctn H Bn Pr : ObjId} {dDD dD dE dP dCI dT dBT dC dN dBU : FuncData} {k : JSStr} {t : Value} {K : Nat} {fpH : Footprint} {P : Value → State → σ → Prop} {RSI RDSI : ObjId} {tv pv : Value} {te tc rpe rpc : Bool} {kP : JSStr} {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool}
    (hP : PagePre w g bG oG bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn dDD dD dE dP dCI dT dBT dC dN dBU k RSI RDSI tv pv te tc rpe rpc kP bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc)
    (hBub : ReactClickContract.Bubble eng answer CC)
    (hf : 3 * (K + CC + 2000) + 400 ≤ w.fuel)
    (hTg : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) E "target" (.obj B))
    (hCU : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) B "correspondingUseElement" .undefined)
    (hNT : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) B "nodeType"
      (.num (F64.fin false 4503599627370496 (-52))))
    (hHI : HI h)
    (hOn : ReactClickContract.OnClickOf w g X H Bn Pr)
    (hfpH : ∀ p ∈ fpH.binds, p.1 < w.envs.size ∧ (p.1 = g → p.2 ∉ [JSStr.ofString "isInsideEventHandler",
      JSStr.ofString "restoreTarget", JSStr.ofString "restoreQueue", JSStr.ofString "clearIfContinuousEvent",
      JSStr.ofString "ReactSharedInternals", JSStr.ofString "ReactDOMSharedInternals", JSStr.ofString "return_targetInst"]))
    (hfpHp : ∀ p ∈ fpH.props, p.1 ≠ fCI ∧ p ≠ (RSI, .str (JSStr.ofString "T")) ∧ p ≠ (RDSI, .str (JSStr.ofString "p")))
    (hH : ∀ w3 h3 (E' : Value),
      Frame ((ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union (fpPlug g))) w w3 →
      ReactFacts.PropIs w3 RSI (JSStr.ofString "T") .null →
      ReactFacts.PropIs w3 RDSI (JSStr.ofString "p") (.num (F64.fin false 4503599627370496 (-51))) →
      BindIs w3 g (JSStr.ofString "isInsideEventHandler") (.bool true) → K ≤ w3.fuel →
      WP eng answer m h3 (callImpl eng (.obj H) .undefined #[E']) w3 fun v w' h' => Frame fpH w3 w' ∧ P v w' h') :
    WP eng answer (m + 6) h (callImpl eng (.obj fo) t
      #[.str (JSStr.ofString "click"), .num (F64.fin false 0 (-1074)), .obj Ctn, .obj E]) w fun v w' h' =>
      v = .undefined ∧ w.fuel ≤ w'.fuel + 3 * (K + CC + 2000) + 400 ∧
      Frame ((ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union
        ((ReactBatched.fpI g).union ((ReactClickContract.fpMouse g).union fpH)))) w w' ∧
      ReactFacts.PropIs w' RSI (JSStr.ofString "T") tv ∧ ReactFacts.PropIs w' RDSI (JSStr.ofString "p") pv ∧
      BindIs w' g (JSStr.ofString "return_targetInst") (.obj X) ∧
      ∃ w0, (∃ w1, (∃ w4, (BindIs w4 g (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', (∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse g) w3 w2) ∧
          Frame (ReactBatched.fpJ g e') w2 w4) ∧ Frame {} w4 w1) ∧ Frame {} w1 w0) ∧
        Frame (ReactDispatchDiscrete.FPD RSI RDSI) w0 w' := by
  exact click_bubble hBub hP.hlt hP.hk hf hP.hcode hP.hcls hP.hmode hP.hDDg hP.hDo hP.hDk hP.hDcode hP.hDcls hP.hDmode hP.hDg hP.hGST hP.hGSTv hP.hGSD hP.hGSDv hP.hGDE hP.hGDEv hP.hRSI hP.hRSIk hP.hRSIt hP.hRDSI hP.hRDSIk hP.hRDSIp hP.dTD hP.dTE hP.dDE hP.hGKP hP.hGKPv hP.hGKPm hP.hkT hP.hkPT hP.hG hP.hGe hP.hGN hP.hGNv hP.hGE hP.hGEv hP.hGP hP.hGPv hP.hGCI hP.hGCIv hP.hGT hP.hGTv hP.hGB hP.hGBv hP.hGR hP.hGRm hP.hGRv hP.hGC hP.hGCv hP.hGNM hP.hGNMv hP.hGK hP.hGKv hP.hGBU hP.hGBUv hP.hGI hP.hGIv hP.hGIm hP.hGRT hP.hGRTv hP.hGRQ hP.hGRQv hP.hEo hP.hEk hP.hEcode hP.hEcls hP.hEmode hP.hEg hP.hPo hP.hPk hP.hPcode hP.hPcls hP.hPmode hP.hPg hP.hFP hP.hCIo hP.hCIk hP.hCIcode hP.hCIcls hP.hCImode hP.hTo hP.hTk hP.hTcode hP.hTcls hP.hTmode hP.hBo hP.hBk hP.hBcode hP.hBcls hP.hBmode hP.hBg hP.hCo hP.hCk hP.hCcode hP.hCcls hP.hCmode hP.hCg hP.hNo hP.hNk hP.hNcode hP.hNcls hP.hNmode hP.hBUo hP.hBUk hP.hBUcode hP.hBUcls hP.hBUmode hP.hBUg hP.hB hP.hBpk hP.hBx hP.hX hP.hXk hP.hXt hP.hXa hP.hXr hP.hC hP.hCpk hP.hCt hP.hCr hP.hRt hP.hRtk hP.hRtr hP.hRtt hP.hRts hP.hSN hP.hSNk hP.hSNc hTg hCU hNT hHI hOn hfpH hfpHp hH

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- `click_capture` from `PagePre`. -/
theorem click_capture' {m : Nat} {h : σ} {HI : σ → Prop} {w : State} {g : EnvId} {CC : Nat} {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding} {fo fD fE fP fCI fT fBT fC fN fBU E B X XA C Rt SN Ctn : ObjId} {dDD dD dE dP dCI dT dBT dC dN dBU : FuncData} {k : JSStr} {t : Value} {K : Nat} {RSI RDSI : ObjId} {tv pv : Value} {te tc rpe rpc : Bool} {kP : JSStr} {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool}
    (hP : PagePre w g bG oG bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn dDD dD dE dP dCI dT dBT dC dN dBU k RSI RDSI tv pv te tc rpe rpc kP bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc)
    (hCap : ReactClickContract.Capture eng answer CC)
    (hf : 3 * (K + CC + 2000) + 400 ≤ w.fuel)
    (hTg : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) E "target" (.obj B))
    (hCU : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) B "correspondingUseElement" .undefined)
    (hNT : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) B "nodeType"
      (.num (F64.fin false 4503599627370496 (-52))))
    (hHI : HI h) :
    WP eng answer (m + 6) h (callImpl eng (.obj fo) t
      #[.str (JSStr.ofString "click"), .num (F64.fin false 4503599627370496 (-50)), .obj Ctn, .obj E]) w fun v w' h' =>
      v = .undefined ∧ w.fuel ≤ w'.fuel + 3 * (K + CC + 2000) + 400 ∧
      Frame ((ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union
        ((ReactBatched.fpI g).union {}))) w w' ∧
      ReactFacts.PropIs w' RSI (JSStr.ofString "T") tv ∧ ReactFacts.PropIs w' RDSI (JSStr.ofString "p") pv ∧
      BindIs w' g (JSStr.ofString "return_targetInst") (.obj X) ∧
      ∃ w0, (∃ w1, (∃ w4, (BindIs w4 g (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', HI h' ∧ Frame (ReactBatched.fpJ g e') w2 w4) ∧ Frame {} w4 w1) ∧ Frame {} w1 w0) ∧
        Frame (ReactDispatchDiscrete.FPD RSI RDSI) w0 w' := by
  exact click_capture hCap hP.hlt hP.hk hf hP.hcode hP.hcls hP.hmode hP.hDDg hP.hDo hP.hDk hP.hDcode hP.hDcls hP.hDmode hP.hDg hP.hGST hP.hGSTv hP.hGSD hP.hGSDv hP.hGDE hP.hGDEv hP.hRSI hP.hRSIk hP.hRSIt hP.hRDSI hP.hRDSIk hP.hRDSIp hP.dTD hP.dTE hP.dDE hP.hGKP hP.hGKPv hP.hGKPm hP.hkT hP.hkPT hP.hG hP.hGe hP.hGN hP.hGNv hP.hGE hP.hGEv hP.hGP hP.hGPv hP.hGCI hP.hGCIv hP.hGT hP.hGTv hP.hGB hP.hGBv hP.hGR hP.hGRm hP.hGRv hP.hGC hP.hGCv hP.hGNM hP.hGNMv hP.hGK hP.hGKv hP.hGBU hP.hGBUv hP.hGI hP.hGIv hP.hGIm hP.hGRT hP.hGRTv hP.hGRQ hP.hGRQv hP.hEo hP.hEk hP.hEcode hP.hEcls hP.hEmode hP.hEg hP.hPo hP.hPk hP.hPcode hP.hPcls hP.hPmode hP.hPg hP.hFP hP.hCIo hP.hCIk hP.hCIcode hP.hCIcls hP.hCImode hP.hTo hP.hTk hP.hTcode hP.hTcls hP.hTmode hP.hBo hP.hBk hP.hBcode hP.hBcls hP.hBmode hP.hBg hP.hCo hP.hCk hP.hCcode hP.hCcls hP.hCmode hP.hCg hP.hNo hP.hNk hP.hNcode hP.hNcls hP.hNmode hP.hBUo hP.hBUk hP.hBUcode hP.hBUcls hP.hBUmode hP.hBUg hP.hB hP.hBpk hP.hBx hP.hX hP.hXk hP.hXt hP.hXa hP.hXr hP.hC hP.hCpk hP.hCt hP.hCr hP.hRt hP.hRtk hP.hRtr hP.hRtt hP.hRts hP.hSN hP.hSNk hP.hSNc hTg hCU hNT hHI

end

end ReactClickBoth

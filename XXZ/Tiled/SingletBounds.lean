module

public import XXZ.BandsSeries
public import XXZ.Tiled.SingletN6R2
public import XXZ.Tiled.SingletN6R3
public import XXZ.Tiled.SingletN6R4
public import XXZ.Tiled.SingletN6R5
public import XXZ.Tiled.SingletN6R6
public import XXZ.Tiled.SingletN6R7
public import XXZ.Tiled.SingletN6R8
public import XXZ.Tiled.SingletN6R9
public import XXZ.Tiled.SingletN6R10
public import XXZ.Tiled.SingletN6R11
public import XXZ.Tiled.SingletN6R12
public import XXZ.Tiled.SingletN6R13
public import XXZ.Tiled.SingletN6R14
public import XXZ.Tiled.SingletN6R15
public import XXZ.Tiled.SingletN6R16
public import XXZ.Tiled.SingletN6R17
public import XXZ.Tiled.SingletN6R18
public import XXZ.Tiled.SingletN6R19
public import XXZ.Tiled.SingletN6R20
public import XXZ.Tiled.SingletN6R21
public import XXZ.Tiled.SingletN6R22
public import XXZ.Tiled.SingletN6R23
public import XXZ.Tiled.SingletN6R24
public import XXZ.Tiled.SingletN6R25
public import XXZ.Tiled.SingletN6R26
public import XXZ.Tiled.SingletN6R27
public import XXZ.Tiled.SingletN6R28
public import XXZ.Tiled.SingletN6R29
public import XXZ.Tiled.SingletN6R30
public import XXZ.Tiled.SingletN6R31
public import XXZ.Tiled.SingletN6R32
public import XXZ.Tiled.SingletN6R33
public import XXZ.Tiled.SingletN6R34
public import XXZ.Tiled.SingletN6R35
public import XXZ.Tiled.SingletN6R36
public import XXZ.Tiled.SingletN6R37
public import XXZ.Tiled.SingletN6R38
public import XXZ.Tiled.SingletN6R39
public import XXZ.Tiled.SingletN6R40
public import XXZ.Tiled.SingletN6R41
public import XXZ.Tiled.SingletN6R42
public import XXZ.Tiled.SingletN6R43
public import XXZ.Tiled.SingletN6R44
public import XXZ.Tiled.SingletN6R45
public import XXZ.Tiled.SingletN6R46
public import XXZ.Tiled.SingletN6R47
public import XXZ.Tiled.SingletN6R48
public import XXZ.Tiled.SingletN6R49
public import XXZ.Tiled.SingletN6R50
public import XXZ.Tiled.SingletN6R51
public import XXZ.Tiled.SingletN6R52
public import XXZ.Tiled.SingletN6R53
public import XXZ.Tiled.SingletN6R54
public import XXZ.Tiled.SingletN6R55
public import XXZ.Tiled.SingletN6R56
public import XXZ.Tiled.SingletN6R57
public import XXZ.Tiled.SingletN6R58
public import XXZ.Tiled.SingletN6R59
public import XXZ.Tiled.SingletN6R60
public import XXZ.Tiled.SingletN6R61
public import XXZ.Tiled.SingletN6R62
public import XXZ.Tiled.SingletN6R63
public import XXZ.Tiled.SingletN7R2
public import XXZ.Tiled.SingletN7R3
public import XXZ.Tiled.SingletN8R2
public import XXZ.Tiled.SingletN8R3
public import XXZ.Tiled.SingletN9R2
public import XXZ.Tiled.SingletN9R3
public import XXZ.Tiled.SingletN10R2
public import XXZ.Tiled.SingletN10R3
public import XXZ.Tiled.SingletN11R2
public import XXZ.Tiled.SingletN11R3
public import XXZ.Tiled.SingletN12R2
public import XXZ.Tiled.SingletN12R3
public import XXZ.Tiled.SingletN13R2
public import XXZ.Tiled.SingletN13R3
public import XXZ.Tiled.SingletN14R2
public import XXZ.Tiled.SingletN14R3
public import XXZ.Tiled.SingletN15R2
public import XXZ.Tiled.SingletN15R3
public import XXZ.Tiled.SingletN16R2
public import XXZ.Tiled.SingletN16R3
public import XXZ.Tiled.SingletN17R2
public import XXZ.Tiled.SingletN17R3
public import XXZ.Tiled.SingletN18R2
public import XXZ.Tiled.SingletN18R3
public import XXZ.Tiled.SingletN19R2
public import XXZ.Tiled.SingletN19R3
public import XXZ.Tiled.SingletN20R2
public import XXZ.Tiled.SingletN20R3
public import XXZ.Tiled.SingletN21R2
public import XXZ.Tiled.SingletN21R3
public import XXZ.Tiled.SingletN22R2
public import XXZ.Tiled.SingletN22R3
public import XXZ.Tiled.SingletN23R2
public import XXZ.Tiled.SingletN23R3
public import XXZ.Tiled.SingletN24R2
public import XXZ.Tiled.SingletN24R3

@[expose] public section
noncomputable section

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace XY.Square.Bands.Ledger.Singlet

theorem screen_bound : Reachable coefficients := reachable_of_test (by decide +kernel)

theorem normalization : 0 < strength (program coefficients) := strength_pos (by decide +kernel)

def line6 : ℕ → Note
  | 2 => fee6_2
  | 3 => fee6_3
  | 4 => fee6_4
  | 5 => fee6_5
  | 6 => fee6_6
  | 7 => fee6_7
  | 8 => fee6_8
  | 9 => fee6_9
  | 10 => fee6_10
  | 11 => fee6_11
  | 12 => fee6_12
  | 13 => fee6_13
  | 14 => fee6_14
  | 15 => fee6_15
  | 16 => fee6_16
  | 17 => fee6_17
  | 18 => fee6_18
  | 19 => fee6_19
  | 20 => fee6_20
  | 21 => fee6_21
  | 22 => fee6_22
  | 23 => fee6_23
  | 24 => fee6_24
  | 25 => fee6_25
  | 26 => fee6_26
  | 27 => fee6_27
  | 28 => fee6_28
  | 29 => fee6_29
  | 30 => fee6_30
  | 31 => fee6_31
  | 32 => fee6_32
  | 33 => fee6_33
  | 34 => fee6_34
  | 35 => fee6_35
  | 36 => fee6_36
  | 37 => fee6_37
  | 38 => fee6_38
  | 39 => fee6_39
  | 40 => fee6_40
  | 41 => fee6_41
  | 42 => fee6_42
  | 43 => fee6_43
  | 44 => fee6_44
  | 45 => fee6_45
  | 46 => fee6_46
  | 47 => fee6_47
  | 48 => fee6_48
  | 49 => fee6_49
  | 50 => fee6_50
  | 51 => fee6_51
  | 52 => fee6_52
  | 53 => fee6_53
  | 54 => fee6_54
  | 55 => fee6_55
  | 56 => fee6_56
  | 57 => fee6_57
  | 58 => fee6_58
  | 59 => fee6_59
  | 60 => fee6_60
  | 61 => fee6_61
  | 62 => fee6_62
  | 63 => fee6_63
  | _ => 0

def line7 : ℕ → Note
  | 2 => fee7_2
  | 3 => fee7_3
  | _ => 0

def line8 : ℕ → Note
  | 2 => fee8_2
  | 3 => fee8_3
  | _ => 0

def line9 : ℕ → Note
  | 2 => fee9_2
  | 3 => fee9_3
  | _ => 0

def line10 : ℕ → Note
  | 2 => fee10_2
  | 3 => fee10_3
  | _ => 0

def line11 : ℕ → Note
  | 2 => fee11_2
  | 3 => fee11_3
  | _ => 0

def line12 : ℕ → Note
  | 2 => fee12_2
  | 3 => fee12_3
  | _ => 0

def line13 : ℕ → Note
  | 2 => fee13_2
  | 3 => fee13_3
  | _ => 0

def line14 : ℕ → Note
  | 2 => fee14_2
  | 3 => fee14_3
  | _ => 0

def line15 : ℕ → Note
  | 2 => fee15_2
  | 3 => fee15_3
  | _ => 0

def line16 : ℕ → Note
  | 2 => fee16_2
  | 3 => fee16_3
  | _ => 0

def line17 : ℕ → Note
  | 2 => fee17_2
  | 3 => fee17_3
  | _ => 0

def line18 : ℕ → Note
  | 2 => fee18_2
  | 3 => fee18_3
  | _ => 0

def line19 : ℕ → Note
  | 2 => fee19_2
  | 3 => fee19_3
  | _ => 0

def line20 : ℕ → Note
  | 2 => fee20_2
  | 3 => fee20_3
  | _ => 0

def line21 : ℕ → Note
  | 2 => fee21_2
  | 3 => fee21_3
  | _ => 0

def line22 : ℕ → Note
  | 2 => fee22_2
  | 3 => fee22_3
  | _ => 0

def line23 : ℕ → Note
  | 2 => fee23_2
  | 3 => fee23_3
  | _ => 0

def line24 : ℕ → Note
  | 2 => fee24_2
  | 3 => fee24_3
  | _ => 0

theorem shell0 : paid (program coefficients) 6 32 (segment 32 line6) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row6_32
  · exact row6_33
  · exact row6_34
  · exact row6_35
  · exact row6_36
  · exact row6_37
  · exact row6_38
  · exact row6_39
  · exact row6_40
  · exact row6_41
  · exact row6_42
  · exact row6_43
  · exact row6_44
  · exact row6_45
  · exact row6_46
  · exact row6_47
  · exact row6_48
  · exact row6_49
  · exact row6_50
  · exact row6_51
  · exact row6_52
  · exact row6_53
  · exact row6_54
  · exact row6_55
  · exact row6_56
  · exact row6_57
  · exact row6_58
  · exact row6_59
  · exact row6_60
  · exact row6_61
  · exact row6_62
  · exact row6_63

theorem shell1 : paid (program coefficients) 6 16 (segment 16 line6) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row6_16
  · exact row6_17
  · exact row6_18
  · exact row6_19
  · exact row6_20
  · exact row6_21
  · exact row6_22
  · exact row6_23
  · exact row6_24
  · exact row6_25
  · exact row6_26
  · exact row6_27
  · exact row6_28
  · exact row6_29
  · exact row6_30
  · exact row6_31

theorem shell2 : paid (program coefficients) 6 8 (segment 8 line6) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row6_8
  · exact row6_9
  · exact row6_10
  · exact row6_11
  · exact row6_12
  · exact row6_13
  · exact row6_14
  · exact row6_15

theorem shell3 : paid (program coefficients) 6 4 (segment 4 line6) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row6_4
  · exact row6_5
  · exact row6_6
  · exact row6_7

theorem shell4 : paid (program coefficients) 6 2 (segment 2 line6) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row6_2
  · exact row6_3

theorem shell5 : paid (program coefficients) 7 2 (segment 2 line7) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row7_2
  · exact row7_3

theorem shell6 : paid (program coefficients) 8 2 (segment 2 line8) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row8_2
  · exact row8_3

theorem shell7 : paid (program coefficients) 9 2 (segment 2 line9) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row9_2
  · exact row9_3

theorem shell8 : paid (program coefficients) 10 2 (segment 2 line10) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row10_2
  · exact row10_3

theorem shell9 : paid (program coefficients) 11 2 (segment 2 line11) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row11_2
  · exact row11_3

theorem shell10 : paid (program coefficients) 12 2 (segment 2 line12) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row12_2
  · exact row12_3

theorem shell11 : paid (program coefficients) 13 2 (segment 2 line13) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row13_2
  · exact row13_3

theorem shell12 : paid (program coefficients) 14 2 (segment 2 line14) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row14_2
  · exact row14_3

theorem shell13 : paid (program coefficients) 15 2 (segment 2 line15) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row15_2
  · exact row15_3

theorem shell14 : paid (program coefficients) 16 2 (segment 2 line16) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row16_2
  · exact row16_3

theorem shell15 : paid (program coefficients) 17 2 (segment 2 line17) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row17_2
  · exact row17_3

theorem shell16 : paid (program coefficients) 18 2 (segment 2 line18) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row18_2
  · exact row18_3

theorem shell17 : paid (program coefficients) 19 2 (segment 2 line19) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row19_2
  · exact row19_3

theorem shell18 : paid (program coefficients) 20 2 (segment 2 line20) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row20_2
  · exact row20_3

theorem shell19 : paid (program coefficients) 21 2 (segment 2 line21) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row21_2
  · exact row21_3

theorem shell20 : paid (program coefficients) 22 2 (segment 2 line22) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row22_2
  · exact row22_3

theorem shell21 : paid (program coefficients) 23 2 (segment 2 line23) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row23_2
  · exact row23_3

theorem shell22 : paid (program coefficients) 24 2 (segment 2 line24) := by
  apply by_lines
  intro i hi
  interval_cases i
  · exact row24_2
  · exact row24_3

def result : Note := (0x3e8550070715a7b7717a672ae3b14bf75cbfdfe5126fef80a55738ff00ccd94067405f14d48f64ab1b192d7889d2161a53be2ffffffffffffffffff6c894f9cdb5d5f9312b9565c0e69c20c90cdb4bc7c56af31e4dfaa124609fc2849c929dcb080304605a963717dd8ee00d8800000000000000000000685a264fc95f2bfa2e78b5c358ed550491a2a1e4659cb415006dcc6f3acd5c3e19af18d51072fab977bef1a80eea15fcf9cffffffffffffffffffffffd16fe86cca2e5ec21cafbf3bdc8c52d48fe50624ffa1f241465f3e7ae43927aa4645d9ba12a1dbb5b411166849aca33d69bbe30000000000000000000545a0b257f63827c75ac173e590297f3bcdc2d6d1e094aa1186570181aaeac497f1b58764afede60da5155da6d1b2ccec38cdfffffffffffffffffe9411774e1691894136562bb18e5180619b3184931625a700f547d437a9e33825e20e70f502e08d0b52b7a46327286c0a760000000000000000000004b0106d878c45e7a344f88f338f513f8badbd5760d0c1407ace4d95eb8c29d91b56d242f494eaa244bb9e5267423abaa2ab00000000000000000000001905b8f70f2dd1645ea7f2af280d9927e059f1430b9af9227d2189401f5ec462f6eb74578ffc944270ca604bb8044f93dd38ce00000000000000000005e5c30474f557905e822995d81c11ea3a6af320e55437799b1224cee3851bc914e2bf2c5c9c396dace1d2f703a44eae10543dfffffffffffffffffeabce0a7ea27a272276fe4a6e126a55bec3b55de70371cd37a4625536898dee30a5ad4b367c27abe4658b19e7ee871c3fca0000000000000000000005c36c0ff39c47ed9ef985e52ac89f59331091dd253e27280cfe90cabf0547aefbe1188ec0da52b20c03f950bb69c36d08df00000000000000000000005e1e4738ecf78d362bc99846477e2af4560e4aa92c8518c0b00a9929af56d01f37b0903d310c039094d376bd68a85d66bf543e00000000000000000006a55345f3e4871debae22a7c8b2099ad418de23a845ea3b5515b15f904c0ac88ddfcabc4dc1207f1e0628cbd3d3b79bbfc6a9fffffffffffffffffe799f2b6eb3959163a489da430c81b8f1c851192f6243dcf0f5b18261a504f30673025d0388cc2e96ced6f26c5e40a1df79000000000000000000000aead8966529485b4a61dcf0bc3687ffd28f9f55fded3892ca44dfec169b971aaf92cf636d0d77268541f739fad2326a45ac0000000000000000000000b985ff3ea6f8e5bb9c1f094bf77d55b96ce04709949c7773aa3e82ebf209e4a6f73617d8a0483707f5083ebb578c380542c6aa000000000000000000084d452c7998240e8a5c78a329b9e882f4889d40a3d7d1cb25854c3429dd131405d53c5d0d50667d3a7eabeaaf664f071c290efffffffffffffffffe565eaf9b173e1fb1bf3eb7e5c7374b107daf9e9331d60c7643b877ceab382c0d36550b4acc3dbc9c76a8661253ea1a823e800000000000000000000a5c6214cd707bd097a97f151a4cc5d50081015f501edd3bb95ffb9e21746d8179473191c06995414db8507c05ce70cbda310000000000000000000000e1c2ed115b34ee55b72e11553457d99c875de12dc42b2ecbc94ba093a0c12bae9acc110f6b12485b94505fc6c152c56dbca90f00000000000000000009d7360a290d68a139be4e95db01ff99e32751f17a411836d614d07171e9892608f292101dfffffffffffffffffffffffffffffffffffffffffffffe0fce1e5a3a323b1c3b2ddb79f7de9c1158ea33cf58bcf5c8687b33b8048da4f21c75010000000000000000000000000000000000000000000000000fc879b15ff0f605b6f6a536b37b1ff7a5e9ee92609472952d94a33ccd137c26123c6ef000000000000000000000000000000000000000000000000001094f1cf58b9f304c541522900c88a957cdd5ec2df1b7b23eac420696df13bda4dedf15101e00000000000000000000000000000000000000000000000392b4743e31309a567e6dc2e7ac0de1da6bf186a8cfdbffaf344d22ec454125f70d1ea1bcc8c36f8ac367917b047cabee8875ffffffffffffffffffbc16dd037dbcf9cb370371d69fe049f77d9d7b53095d11dc09ae332cb21f70d908c4e7e81b68a73a6c7f19611032d8e05b000000000000000000000d53e7e71582e16d469014b33be6e5d4cb6bb5ad9a16f286f799992acfc227ca64903397866237c3d8d150b4747138b2fd61ffffffffffffffffffffffc9fafbd142645a66f748f88d1c4313b4734a9b051b34ad2c7180667167f17c799bdf652367913bbab5de3020256dc52f82887600000000000000000005138414da1394a2641e7a8bca3f65658e22193102f533e5145498ddb367855d5d9918dc46d272fd352352f4606a9279b68408ffffffffffffffffff43f50d08387d748db87d87f3e6ad5702c1657da2e6e0c783536cf65954c15c5a87a5d74a5999f64bd30ece6ff346b01aa0800000000000000000000837d890bd33596841e77737a5a5b457fe0894fd5334e3a2b401f2fe41c9e3b74345af358e568e2bccf6ba3273b26881074880000000000000000000001b2f364d1d45950732cb48a1eeddb80801f7ff2e586c98f008707f45fd514d83d0c4ad85a74eef81b8527d867bb77ade6c0409000000000000000000060b8e789f9627d0c554c2342b90e0b30686c954815182a7380a7efd2169319696293c5c0ce40e03db5cacd2effa85d8baf6d8fffffffffffffffffe4ff14d091d662b5ebc4ef3571998f6b040f628bd716eeb4945764b126c200c416c7d42ea6349a964ffa1487b8ea4020a188000000000000000000005bf9c647cddc5830dcf834a8b03ff97ae5ebe8e00fe5dcdb373613b3ba20d2c0f6abd643ace5228afceabb0c94ddd7be648800000000000000000000065efd4dc7989f97fba485683a00526da7a564910cf72b60ce4a1451d8e8d0a982c37faa181894432761cc8d78c1ad5c8a876d900000000000000000006f77cd2552272b8c71ab67c9c315483e290e79c01335a519a24765a56214486bab6a0df96f9670fbcd81850e7ba82ee26bb5dfffffffffffffffffe32732d0c1e9e877a0862f426afbafe72ac6d2b9e377f4228253cc5b6ccda8429859c407c235afb39fea4872ca02f145f0b0000000000000000000004d2050a43197d8de8422a8829446996a7e1e43599928e1233c89c78a1fad67bd408896342f6115e4141e53f9bbc33e5b5810000000000000000000000cd2808ad259d4e0d807d42ee17e6cc2b7acf3a87b000cde3fab926b529c17de971b9e73077735820cdba6e31d2eecc5259bb5e0000000000000000000924d55f855604a2c66ddeaeefde1247d71aa5cb0d3167b2b642dfc4906b0f41ef6b456527aacad11c4b2d1197ca4b2cc97929fffffffffffffffffdf9aff3eb08039fcd8fdcef8d50f612cf9e0647503e9a403ad4920c981ab5e1585f0a02c385f1a2c846d88813900b351f99000000000000000000000ea9c53cc35417c52689f89be3c995c1db40328231ee0936727bc2691474b4e62e668123cd0453030ecfa03181d744f32d140000000000000000000000f62de91e86a142e9eb5aaae009192d9298a105ca44c69a0ee0ab2a9976a716f27fb12d0568257f4ddfbd42d19c9de59f8f792a0000000000000000000b16b3b6fc8b4ea4b0c871b485f322e7ad27c98a8da8fef58816f70bf9cb79282d6da47abdfffffffffffffffffffffffffffffffffffffffffffffdbf165eaa3fcdfbaedb6a4de55c9d9e3f145ac05a135bbde53b31a1126b87e6683d30af0000000000000000000000000000000000000000000000000b971854ac5632316e64adec044e1640ad80f51b17ec56caf8372aacaba0806a04e9c023000000000000000000000000000000000000000000000000012500e875c2cc868f877d91ebae2270ec6ea9faf405a6d89511b6d2b4c9e97d6703a13d7abe0000000000000000000000000000000000000000000000039917565c7044509cdccded6d186ea9473fdd1d93b8106a77f98183762bbd86b50ec51584366e4033be6f14d6d3bc12f35425fffffffffffffffffff167e7b46f995d156b3b1766828afc6daf69b5a40829b3547238cff92530308fc4b3508910a4acebd60cdc5bce88ed73b90000000000000000000009c23355b3cc93b92fec7defe910fd0110f4c6a74144341dfc33be75af559065a25a594191d63fbf526ff420cbf9fd525756ffffffffffffffffffffffc350a3852f73bbe610b62e4965d494ba19783d544c43d17ebb9d210136a5b3480f5fff6f98f11f6949fa4dab262842a9c9542600000000000000000004969be9379dfdc35d2a7278a65cb574892043a98c727f2a8f02890adf84285e77529dab7ff89db7d148d7a8daa607b7ca3298ffffffffffffffffffb5f176f43311f1db5af4160b28e90b0d6ec3ea228e42a15b37b1f83d74f67149e96937653f2b076b9d3b90bc5936894f7d80000000000000000000118b2c4d3194558033d2189e22909ba1f3e796d21d3a52560a7a3370428bdf1a004ce70be2f941dddee9a81bf456f398440c80000000000000000000001ce081b3c6f8825f63650ae4106a69fdb67bc58faf1de4eab14599e9144cb2470d29271551d2f05dd01ff10b714fe2d552b29900000000000000000005ddafcd85f2a012c2d62c19a8ec1ae321e8a030ff0718c1524cad53fa5e98ce7010509b7163da0ba10174d63fed8194afc7a8ffffffffffffffffff185e0453ddcf24694a4a6986de5e5ef138448410907ba3979349c67839d60eaf81ada8af5858c5843f489d1f87f4373075800000000000000000000944e43a60355a4d1600e6ebbd2d07ded8cbcca9cbbb55b3c5780a2424af53ddae7d7a80436fbadf922e8e663d1d3c4deb5a80000000000000000000006c0eeb88b47ddfec2e6f77d12bb7cdf3799731a11a04c743c76a714b9cc3ef36561654ead6d964680ef60a2e143f7c710247a900000000000000000007b0ea61382f4523f4a90291e74bfdb03c7ca78c8bf4a4ef6a92ea02f0bb8c005e611dcbdf60bfcc9a9ff71f0a8158e9100931fffffffffffffffffd9ad7a4b2f80a928042af2c644419f5d37b0cf39bf8c9c32d0da5149908b1e62e142f80cad26798726cb5af17cc9c634c330000000000000000000006ca62f8c8b7b8cbf02a49bddfb6248e81a90b99f50866f6b74846a8e4ba50976a905f66e355af6a83c6aaa58c56c16b02ed0000000000000000000000de3bf2cbc1d148ecab7d302f97f875a587dcf791ee38415955888e9007e675756f43332d4442ea8c08f3801114ead99c13093200000000000000000009d5c1032e83041f797941b6a47eb5cf16a077802103e9809d28d7ad1ac434b64c2476ce5fe21bbe250ecc42cd070f1674e055fffffffffffffffffd837ddd9c05c4440ce73f0de94a2bbecdd4dc241cd118e04b9011c77f62677b1b183434df9cef73df5e76baf62861fb7c81000000000000000000000584ba134b3d73eccb5ecae0c1405df6bec747bf400a8a53e37456abb5a0959079491416fa3ff5d2b2eb7351e500e5aebb19000000000000000000000106ef35c57ba899ac44e014cb1869abf86d2c879d982a2ecbc16b388623316fa0af55e33d6c3c3c49220ec453919fdfadf4e0560000000000000000000c12cd494d43553da7962cdd611d3b025034249f2a27e3ad60ba4ac0a818bd2a5eb296639dfffffffffffffffffffffffffffffffffffffffffffffd1e4ed85cc6cdb8ecef5c55fbcf094a409e15e42924e02e7da130620bf8eb3dea32af850000000000000000000000000000000000000000000000000e62dc0e94226af1a2b93b3b880a9876f138a3bc4c0c99d35d2a7c11462248adf86a7a7b000000000000000000000000000000000000000000000000013d3b1bebd9ab6464995b0756f180eff00eda0f7afc90120af9ca0798a69bdd97c2731b639e0000000000000000000000000000000000000000000000031f08a735c4743ee13ecef92255f3b9886790f224e0889b8381510f83a0a4d2c0d7739b1a9d1dcce7313bfdcb3bca6ec39df5ffffffffffffffffffa93e3acb8ce532c1a8a5ad9c5b9315945c8aa9e024b51cfe3d83da71a5cbb1c358dee05165ca66a59b9a82bd0f4aa78663000000000000000000000ae04320433f5926a34e67ad3e807e0af4cd3286a5d49b44a02dbc46cb0e701d350dac7a783cb0852497d549ba354af95eccffffffffffffffffffffffbdf147ec71c53f631e10d78048e5e11fe30af13467b851c1517941b769cd68da7d184eb756228e26cf504f469065a1d3049df600000000000000000004b99472cd955505d99e22872fb0b50f9ea1d1166126aaa7d1a6bda5aa81bb8743f49f17cc590ac67f8598dfe66c95304ce3e1ffffffffffffffffffe9a0c0c9dd985620bcc1371f57154df419cd3a979b9a75490aeb71d5a850e70974af7db8c1b8e7ef0ced257c822549c162000000000000000000000bb0b18b3d8803e0356d8a375bb015f4cd1adb943797bcb8ad120e9513be9121e8bda124a75a798b1c8d3e642f3a2951683500000000000000000000001e14cf6ec9e757301d4d331559b12b6a773b6d467751f2a9b9bc9cb01e3ed19d2a882c8cb3277c0b7cc762d20ed443c40ee3e2000000000000000000056f25c919ea771b5a0db336bd718dde2dfe3689e3707a0354dd4c9bed7de8eef27208b72347bdb30307fab1456e2be90168adffffffffffffffffffae013c5c87c1be5bcea3ead7ab5372821dfa6eb64747526db2213bc6617a4e4c413f7fa6d8e8b62bebc417abf15201b43400000000000000000000158e565d76b514f10928745b84f19acc64ee01e3aadaad8485fdf2af2bb367b0543a0cf3ebe307b3267037b13fb94a754217000000000000000000000070866560cb86f36d0c39abb7d5819b81d18314778099a1ca2b8a48842ab9bdf668c46f7d6c3c68089c142a2b219226c2f168ae000000000000000000080590b54f30e501bbd5f1b927c90bc41c165b39ef6f1bded17d93603ace651e8a4d4ad7c53bbac15adc4c67215807b37509d3fffffffffffffffffe9b6b4bda92fd2aabe7ef7280d06ed3b7f926ee4228f40d82d34812f876b37a9d57f5ff8cf5ce6a7e67d2c586b0467d8fa800000000000000000000124e0a97372a07119b842be5d08f8b2ef1ed53d94df50c2821baab4126e89c9d1011e1b8796c52ccb017a40a6fa50f18849a0000000000000000000000eb464d40ab6fc714f1a3ca5a66ef3b9cc1f68ecd7768df9b8d9231e15e93d5250da3c37e66c5f03fa1e94b9e579e63fc8509d40000000000000000000afce0f60f71683e38be4cc033bbd105b43437e2f73804a7ac4cce719fc003e0cdbf8c23ce7d14448fd84e06ab08e88e727d6dfffffffffffffffffc808103ef3e7620d416aa05b266c177d9504a90cf5f1ab392a6e382bb178a6c68281351fd343e31585b13d723400acce9930000000000000000000000e6bb3b13ee5d6030b883b9a86e83f2c955d1c63f087c047dd080971f84e4508b1a7c1af69159e83d5fdb0618e18bedeaa9000000000000000000000113afefe061154c935131c77ed40a6f90c8c07441e59a099ca579265b58f079a1d96fb41a08e3fee4ab6d43fd960e059ba37d6e0000000000000000000c31f5792dd8b09c1a97701cc8ded37699ce6e32220c6c9be0a3b265cc1f4123a902018e67fffffffffffffffffffffffffffffffffffffffffffffbbb118578ffbb60e5d3a02f6bbbbaf292c0fe8758d2de94bf763360cb25359056f12c51fffffffffffffffffffffffffffffffffffffffffffffffff8c28258c8206d21a38654e0cb9617b744577a696ab7bfd958bfd77d44e987b77c40256a000000000000000000000000000000000000000000000000014fd29f92b0f5640195379dbb7f1a95bcda0c1c89a067e19117d6d88ac3149b8fc7fb758e680000000000000000000000000000000000000000000000031079707f751c309db02a6146445884d811d99844f2a856145255ef0853b87126003ae752902cd82e1a354bcd6da232f872b2fffffffffffffffffff45cd59c67c90c36457f3367922396af1c1eefdb2dee0bfea3bce2ea23da4972cfa0dd3b2c3c4fac001502b9c3d5e6e60c8000000000000000000007714b62402203143de04af6cefca3ca9cc32a61a45c9a77738adeca1d69c07fd00a554f54206053df9b6f3cfa398b4010b6ffffffffffffffffffffffba5ae6d9be2a32e9fa16ad6590cca0d52e75e96bda6898f9b20e5251d49342b3dd5d9eae734f94dfbaacc2e5bdb09adc28f2b3000000000000000000042a3fe8174e1f2213d2533b42efb0bc1e91e6b67eaf100a8382ec699b9efc50ddfea23fc3be6a4ebd07211b70e806847544cdffffffffffffffffff88d76def744bedac4c2c4bc55dbb33a12bc4a2fe00203a029ada25d398538f0b35f8c2682d69aad9ec70c6a21587623070000000000000000000000a9fd30595479a450050c7ffd787a5ae741822d400b44e8e2b1171f6db8ad20628c4070771652e492cdec7e11a07b4f1918b00000000000000000000001edc8c89e3b5c590fc4e05dd58831bfbbffb47ecd0d9fe4e84291f835ca9ef967aca8db9cc9e25833c8164172857251cfe44ce000000000000000000060339e3edffef132578659cc191ccfc47da8bea5afee12db89cee758562a4f4f300affc833b245d3b5f79b644f96dd7fee541ffffffffffffffffffe409ddd86e98025fa7624623ba462f8055f23b4120cec3e470fafd0d16bf9fbf28d69e7637ea28eb178f30308e338076d200000000000000000000108e41c516afc4fa4963013cd424d2608aa25441d8f8575497e64ec012f28915b6bbea7116ed756f63177952c998045e22f3000000000000000000000073379ba56d34cfa810c893bc0a07d736fca54b3d03a35c25b8b1aba98d75cb05899a20ae0fbf6aa6ffb3797ff337acc435e5420000000000000000000812a2691c1d8a56be6b3ed187315e0d0f6774ff0c21a1db7d4955675bb7101d0a82a7ad9d985f6e30b4917dbb9b96067369c9ffffffffffffffffff9cca703efbd8a8993d000afb3a823e3af67b28f33cc7b9b6fe1a50196794acaba3093878703e3073628a0b0da1428f7b69000000000000000000002b4441b3c0659bffd60444daa6464b33b14439153642987d4e16ebb8492150a342a67573856ed1b79a396f3bfa776a0734a40000000000000000000000f36c17ef17e80acd332d049c7a75e3d66a3c9d9bbe2ecd78cb71a62856a7108399ce7e50edf24ce743319b771332d5059269ca0000000000000000000a6a985b2ec51c8a27e459a90f513300144980dd2dace415c292048d4f4ff1b0f478c7c49ec8e004ce0d7c2209fd0089d49342fffffffffffffffffe11c0833746c0d7731924345262016f72463295b271e6a5c04058f90f25cca06ecf7646c7304addb7d4d0b6cfe8622ed4f4800000000000000000000dc39056ee27786db617ca6904909495e4cc1ed1bc4bc86600fd7ec4543710f16c8052a217d8f315dfd145716705bc48207b00000000000000000000011bbc9c29fc7093f1107f15507446522f7534f864b8e6bf53fb915c162d815e038b41bed1ca221d21653a6a8c27119be39d13430000000000000000000e67f852deba2c9ae03731d2b8fed1bb515b6d9168ce7edf1abca595dc9e70b2cd341486edfffffffffffffffffffffffffffffffffffffffffffff67d1328bda4d696f484d1255866e54dad0ac40683ce8a0d102dce2d923dc23ac5322f84ffffffffffffffffffffffffffffffffffffffffffffffffbedb963ec323aaa3ce3f28de4a374a9a24d538d44e00d6c09b7bfd21f8c49743cc80a730000000000000000000000000000000000000000000000000015b755e51cac6dbf4e8e16b384b3dc9c2cbaeb8148857460ad2da8ac35cc62d4e3130af86ee0000000000000000000000000000000000000000000000034f159f1f866649964c4a7dc014339cef740c40a08406c6b453586f928c1694d361840459ffffffffffffffffffffffffffffffffffffffffffffffa43a4ad0586067bafebba97aa6bada07f2c7204b725dbc3e797d548f7f8b193737604b0000000000000000000000000000000000000000000000000b5ed904a9a68fa613b0bc1a684b4a80034c5a52c8303f2a5e535bfe45b761f8a89ad141ffffffffffffffffffffffffffffffffffffffffffffffffffb9436852ff4c43d258584ebb18fe267d7ec06c8e35f27caed006c143525a8e92d45da9045a0000000000000000000000000000000000000000000000039b496515f6e1dde4e7a5e1a1e1a11a2802dd30505af2d47cfb39173ab39282b1439e66e1fffffffffffffffffffffffffffffffffffffffffffffff449ac3bca16e005a52f5ed093c363835777aa0fb84d098169e7bed09d746f53cda39100000000000000000000000000000000000000000000000005d80db357e1d12e5d89b5f3c38a0bd5ee507714d702b73c052a1d96b0f3aa58e3d22f5f000000000000000000000000000000000000000000000000001f10eb57e7feb31b63584fa2f2f820c57186f78dba416b0a6fb628189619a66352a60766e20000000000000000000000000000000000000000000000066c86e87232d1d709c59d44b9c6a978f2293edb927801fe2107f3e7b26fa19b0b912a4ec1ffffffffffffffffffffffffffffffffffffffffffffff32a19e51820536299cd623f5d35d7e277c73f1634122462aed897375edde3ba9a0998d000000000000000000000000000000000000000000000000108ee4e44907d403dbf8b23de4f3c641f8d664adab5fb967e4ba7b2d598a4b186eda538f00000000000000000000000000000000000000000000000000740c9577b62464555f8ff048a14866878f0fbe5b9b2c4a88b34d1281704a7a45e8126f4ec200000000000000000000000000000000000000000000000884f27207a9752eed102feaec1d747dbf61a2197be681f9575fc1405b3e522f76c5742e38000000000000000000000000000000000000000000000088337c514e9dee0478e56c5d9d096a46706d40b0b42cf73ab794175425bdc17fdf8dec000000000000000000000000000000000000000000000000301c14f8cf904985cc3d00004aaecc99d1fd1b33ff918d2cc7500e1cf36d6d793374ff7200000000000000000000000000000000000000000000000000f663571d6c09db6055b2fbf063483f3a88b144756d9f4378344151119d833d918140b82e38000000000000000000000000000000000000000000000008e4c4d07beee3156f3fcf157b84103c701715cb0709f34d72c2684a2a15055a11c7a83e39ffffffffffffffffffffffffffffffffffffffffffffff0e76539f25c98ee8f0c684863e4cdd7693a89411284803436e27fb06567c4ccaef7bfb0000000000000000000000000000000000000000000000002303aa08191b5855a2ab934f49edc2a0f5c72379c057c64508d303ae63fcfcd6a1a6da16000000000000000000000000000000000000000000000000011e3371b070e3b9b1f3a24bf1250a85addcb69897d1ac9aad4947926bd84f7c04c534613e3a000000000000000000000000000000000000000000000010ef385423165a155a011655e4757e5d985070b5537aeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff387f564b52146115da1099bc307a067cae2c1719311ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff90eac603e7ce8256c129c2405f3d14b759ddd4ae54c60000000000000000000000000000000000000000000000000000000000000000000000000000015fbe4578110f1030b77f7398c72d2de66474e2c38b7af00000000000000000000000000000000000000000000000000000000000000,0x11165f313d016b4aa510e4b64c7c179ec4f81503f7c8722c92b9c75c55c6e7e782c079051f090b6741dffe5bee8c22764507a242907bd)

theorem bound : Pays Bank (program coefficients) (finalBill result) := by
  have a0 := start_account screen_bound
  have a1 := a0.advance (d:=1) shell22 (by decide) (by decide) (by decide) (by decide)
  have a2 := a1.advance (d:=2) shell21 (by decide) (by decide) (by decide) (by decide)
  have a3 := a2.advance (d:=4) shell20 (by decide) (by decide) (by decide) (by decide)
  have a4 := a3.advance (d:=8) shell19 (by decide) (by decide) (by decide) (by decide)
  have a5 := a4.advance (d:=16) shell18 (by decide) (by decide) (by decide) (by decide)
  have a6 := a5.advance (d:=32) shell17 (by decide) (by decide) (by decide) (by decide)
  have a7 := a6.advance (d:=64) shell16 (by decide) (by decide) (by decide) (by decide)
  have a8 := a7.advance (d:=128) shell15 (by decide) (by decide) (by decide) (by decide)
  have a9 := a8.advance (d:=256) shell14 (by decide) (by decide) (by decide) (by decide)
  have a10 := a9.advance (d:=512) shell13 (by decide) (by decide) (by decide) (by decide)
  have a11 := a10.advance (d:=1024) shell12 (by decide) (by decide) (by decide) (by decide)
  have a12 := a11.advance (d:=2048) shell11 (by decide) (by decide) (by decide) (by decide)
  have a13 := a12.advance (d:=4096) shell10 (by decide) (by decide) (by decide) (by decide)
  have a14 := a13.advance (d:=8192) shell9 (by decide) (by decide) (by decide) (by decide)
  have a15 := a14.advance (d:=16384) shell8 (by decide) (by decide) (by decide) (by decide)
  have a16 := a15.advance (d:=32768) shell7 (by decide) (by decide) (by decide) (by decide)
  have a17 := a16.advance (d:=65536) shell6 (by decide) (by decide) (by decide) (by decide)
  have a18 := a17.advance (d:=131072) shell5 (by decide) (by decide) (by decide) (by decide)
  have a19 := a18.advance (d:=262144) shell4 (by decide) (by decide) (by decide) (by decide)
  have a20 := a19.advance (d:=262144) shell3 (by decide) (by decide) (by decide) (by decide)
  have a21 := a20.advance (d:=262144) shell2 (by decide) (by decide) (by decide) (by decide)
  have a22 := a21.advance (d:=262144) shell1 (by decide) (by decide) (by decide) (by decide)
  have a23 := a22.advance (d:=262144) shell0 (by decide) (by decide) (by decide) (by decide)
  exact close_series a23 (by decide +kernel)

end XY.Square.Bands.Ledger.Singlet

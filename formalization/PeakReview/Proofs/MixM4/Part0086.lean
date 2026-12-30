module

public import PeakReview.Proofs.MixM4.Part0085

/-! Mixed root 4, leaves 1689507 through 1709458 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrlrllrllrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cad4d58ecd1d85d3896e8b648d566c763b0d8ae65a90d9b1b2b4d56a1b3636566ac0b66c6b29b36365a5a16cd8d9366c6cd82365b26ccd9b059d4ecc31d92b46cd8d3666c8e89b3366c3666d83b31d60b3b31db05d3a24d9b1b1b6361b34d9b0d9b1b6075a1b36363596cd82d81ce8ad35635a99a4e715a6cac6cd98d6d0d8d8d6b15a071d2d2d35654d59b1ad288
  decide +kernel

theorem part_lrrrlllllrlrllrllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlllllrlrllrllrrl part_lrrrlllllrlrllrllrrr

theorem part_lrrrlllllrlrllrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlllllrlrllrllrl part_lrrrlllllrlrllrllrr

theorem part_lrrrlllllrlrllrll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrlllllrlrllrlll part_lrrrlllllrlrllrllr

theorem part_lrrrlllllrlrllrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d3a2b64d95aa366c6cd86cd8d9b05b3366c35b3609b2d9b0d6cd82ecd876610e656c9b2b51b38d9b0d99b60b5b361ad9b04d6cd86b6c17663c883566c6cd86b66c35b360ba713b31d985a1ab368ecd876685a9d3a2c0d5a6c6e2b744d86acd8d95b26ab506ccd98d966c3669b2cd80
  decide +kernel

theorem part_lrrrlllllrlrllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_lrrrlllllrlrllrll part_lrrrlllllrlrllrlr

theorem part_lrrrlllllrlrllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b935b30ae9d91356a366c6c96cb6493b31d98574e89b2b5a46cd8d59b0d9b1ab360b666cd86ccd9b04d65b3616b64835a9b34d9b06da1b2d92e926ad4d9b1b360d9ad3b03666cd86ccd9b05d4eb09ad92d03566c6b49b2d64356a6ad46c6b62e92d645b36363569b09b2ad951aaad8ad594a6cd8d8d66c2d59ad13655a35956aa44
  decide +kernel

theorem part_lrrrlllllrlrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlllllrlrllrl part_lrrrlllllrlrllrr

theorem part_lrrrlllllrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrlllllrlrlll part_lrrrlllllrlrllr

theorem part_lrrrlllllrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrlrlrrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d658d66ccad64366c66cd86cd8d6365a0d96c6b64371b19ab36171b362d636d16c8e86ab435365b31b3366c6cd81ad935b34d81d31ad32d3a656a366c6c6b4b60d95a86d8cd0
  decide +kernel

theorem part_lrrrlllllrlrlrrllrll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b536a39b51b0d9b1b360
  decide +kernel

theorem part_lrrrlllllrlrlrrllrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3366c3666d83b34766c0b68db361b66c174e89c366c6c6d8d86cd8d9b0d9b1b60767306cd8d8d9b1b0d99b361b3366c0b674c0d99b61b3361d9a3b3605c6d9c36e0ba744c6d8d8d9b0d9b1b61b36360eb60d9b1b1b6361b3366c3666d816cd80ecd1d9b056cc74e8ad86cd8d9b0d9b1b60db361ad9b03a743666cd86ccd9b05a7668ecd0e07663b30ad98e9d15a366c6d86cd8d86d9b0d6cd81ce1b3366c3666d82ecd1d9a13680e9d15b29b2b546cb4d99b0db26b66c0b5b0e9691d3a2d92d95aa3666c6ccd86d9b0db3605b46d36c3a742c1b2b35636c9ad9c1673a8c6ad436566ac6d9b0db360ae9d18e9d15b280
  decide +kernel

theorem part_lrrrlllllrlrlrrllrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6acdb0e9d15b31b2b0d59b1d3a2b64d958366c6cc6cacdb06cd8d98d959b0369b1ab361b4d8d59b072d9b1b34396d8d980
  decide +kernel

theorem part_lrrrlllllrlrlrrllrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrrlllllrlrlrrllrlrll part_lrrrlllllrlrlrrllrlrlr

theorem part_lrrrlllllrlrlrrllrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad8d9ce0ea76615b31b2b0d6c6d874e8ad98d9583a746c6cd1ad366c6366d3b01d3a363663696c6cec60366c66c9b36363566c1b2d9365b398d80d96c9b34d9b05b1d93b34386d92b986cd8d3669b23b09b3366c3666cd82d3b34766c18d6cc6b66c16753a8c366c731b36361b36366c366c6cd81e674e81b6363636666cd82d81d93b342d3670e563669b271ad9384ecd1d9b059b31d4ea2b61b36366c366c6cd83b0d6cd86b66c1d836666cd859d98e01d2b536356593566c6ad20
  decide +kernel

theorem part_lrrrlllllrlrlrrllrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlllllrlrlrrllrlrl part_lrrrlllllrlrlrrllrlrr

theorem part_lrrrlllllrlrlrrllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrlllllrlrlrrllrll part_lrrrlllllrlrlrrllrlr

theorem part_lrrrlllllrlrlrrllrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad398d9b0
  decide +kernel

theorem part_lrrrlllllrlrlrrllrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b362b65a93a6d1ce859ce39c2c366c5b2d474ce742e71ce11d836569ab46d8db0e9d0b3a745b246cad53568db1b61d3a1674e8b648356a6c738d8ad9691acb639c6c56cca1b363656a9ab4366c6cb4b5680db19b636c1ce8e741ab6357606cdb1b60da6d86d36c0d6cc6ae81a6e39c39ce0763b0e70e718db1b1b361b3636c366c6d81ce3639c6c35b361ad9b00db1b9874ec1d3a361ccd9b1b1b36360e71b1b8d873366c3666d803746e1bb0db606ce374ec01ce39c3670d9ad366c1b6839c7386e361aba366b635b00d8e66ce1ae70356b9399b83c9d983986ccce66c73361b66c35b360764ec3a7406ccdad8636768e00
  decide +kernel

theorem part_lrrrlllllrlrlrrllrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cae714d95b28e9b46d3685c6e39c2e0d96c96cad9474da3a6d0b39c7385c0d95a6ab1ae70d7382ce9e618e7915b8a1b2b4d5a37386b705d3c89c74e8ae7140d5a9b1ad29ab53639c5b25ad21b363569366c6cad94d6039d1ce86c6e26d8db0db1b60e71ce0d5d86e06b474ce4dc7381b8d8ce669ad913a746c6cc6ce363671b0d99b361b3366c0d99b86b66036c9b61b1b89d3b0da6d0db986d806ce36364cd68d5ab26d8e40
  decide +kernel

theorem part_lrrrlllllrlrlrrllrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlllllrlrlrrllrrrl part_lrrrlllllrlrlrrllrrrr

theorem part_lrrrlllllrlrlrrllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrlllllrlrlrrllrrl part_lrrrlllllrlrlrrllrrr

theorem part_lrrrlllllrlrlrrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlllllrlrlrrllrl part_lrrrlllllrlrlrrllrr

theorem part_lrrrlllllrlrlrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlllllrlrlrrlll part_lrrrlllllrlrlrrllr

theorem part_lrrrlllllrlrlrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d936c2d92d96a4d99a6cd86b64d6cc15b2d2369b616c96cb526cd8d9b0d6cd86b66c0ad69ad85ce890d95b29ab51ad35b30ae9d984d5a86cad53568d6cc6b6615d98ec26cad940
  decide +kernel

theorem part_lrrrlllllrlrlrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d636c6b0b666cd86ccd9b04b666d86cd85b6636cc24d65a738d8ad9a51acd8e66c5b3231b36365a5ac8d9b1b2d2d6416b36568d66cad4366c72c6cd8d608db1ac6cd61b3366c3666cd815b36366c2db31b66126b36399b16cc8cd96c6cd8b6646366c6cb4b591ad8d995b20b5b2d16b65a26cd8d6366c6b043666cd86ccd9b057663b309e4f22b9946cd8d9696b2366c6ad2d90d9b1ab361b36359b02d9b1ac6cd8d616ccd9b0d99b36086b66c35b360aecc76613a7456ca366c6b2d1b6365686cd8d9b0d9b1b3605b36358db1b0b5b361adb040
  decide +kernel

theorem part_lrrrlllllrlrlrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlllllrlrlrrlrl part_lrrrlllllrlrlrrlrr

theorem part_lrrrlllllrlrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrlllllrlrlrrll part_lrrrlllllrlrlrrlr

theorem part_lrrrlllllrlrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36364d9b1b360ad96c9b36366c1365b256b4a35966ca9b3635945366c6cd86cd8d616ccd9b0d99b36096ccd9c3666d82db26b66126cb4b64dc6e15b28d5a5b2738d8ad9b14359b1b2d92d86b36365b25ab482e59b2b1b6363584365b26ccd9b056b64d6cd826ad46cd8d652d9b1b249b3366c3666cd82b6cd86d9b04db26d98574e8a366c6cb64b46cd8d96a5ac85b36355a9b0d9b1ab53609b636358b665b361035a56a6b1aad29ab53635690d725ae926ad46d368b3651aba5356a356397315d931ab506cad946cad8d95b8a26ccd1ad36363b256c6ac369b61d3a1b1ab360d95a36556c56ad8a4da6c6c84
  decide +kernel

theorem part_lrrrlllllrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlllllrlrlrrl part_lrrrlllllrlrlrrr

theorem part_lrrrlllllrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllrlrlrl part_lrrrlllllrlrlrr

theorem part_lrrrlllllrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllllrlrll part_lrrrlllllrlrlr

theorem part_lrrrlllllrlrrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrlrrllrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d96c9b34d9a16ad4d99b308d69b1acd86cd8d585acd8d9b0d9b1ad35a09b33663669ac2d96c9b336610d66c6b361ce3336661b36366c36666ccc1b3366366c6c3666cc6cd8d9b01a9ab36365359ac6cccd99836669b26ccd98d9b034366c6cd86cd8d9b06cd3668db3606cd5a8dab416cd8d9b0d9b1ad360b66c6cd1b36359b04d69b336616cd99b221b36366c3596b235b361ab50d96c9b34d986ad4db3034d9b1b361b32d991b36366c355aa1b2d93669b34365a9b3366060
  decide +kernel

theorem part_lrrrlllllrlrrllrllrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3635b0d6c6b60
  decide +kernel

theorem part_lrrrlllllrlrrllrllrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7568dacd90d8eb1d618db361b1b361b366c6cd0d9b6606cd8d98d8d9b1b346c36b4d686d99ac0359ac6b3586ccd69b036cd986b6b06c7568eb3431b359b1b360db346c6cd86b5a6c35b01ad35b03969b1cb4d86d8db0d8d636d1b61b1ac1b3335a6c3b1d869a763b0d340d99b26cd8d9b06ccd98db3607663ac1b361b33366c6cd8336669b36366c18ecd866d5a306cd8d9b0d8db361b0d99b36366c1ad36cc0dac366c6cd86c6cd8d9b0d86ccd9b1b360d66ccd981b581b33536cd0d66a6c3b1d8366c359b3636686ccdb341d3a1b360db361b1b361acdad0d9b06c6cd8d9b0d8db361b0d6b4d686cdb303a072d363969b0dad1b686c6b1b5a336b4635a0d69b1ad361d8ec34d3b1d869a80
  decide +kernel

theorem part_lrrrlllllrlrrllrllrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d2e93635d26c35b336619b3666cc31cb91b666cc335b336618e5c839726c6b4d86b59a35b43636636b3466d689ad0366c6cd86cd8d9b06cd8d9b0d9b1b36036a6c6cd876668ceccd84e5c8eb15d29ad41b536366c3ab17589ad1d2ba535a81b363b1d1b0d9b1b360d9b1b346cd8d9b00
  decide +kernel

theorem part_lrrrlllllrlrrllrllrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlllllrlrrllrllrlrl part_lrrrlllllrlrrllrllrlrr

theorem part_lrrrlllllrlrrllrllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlllllrlrrllrllrll part_lrrrlllllrlrrllrllrlr

theorem part_lrrrlllllrlrrllrllrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1cce70e6730e67387339c0
  decide +kernel

theorem part_lrrrlllllrlrrllrllrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b334d93666cc6cd83b0ea765a1b0d999b271d4c366c69acd91cc4d99b26cd86ccd98d9b071d5a3ad0d86cccd9b0d99a6cd83a3ac75a1b06cd8e6366c6c365a6cd86cb4d9b036cd0d9b1a6cd8d86ad9359b36076380e6749b1ac6b53349cb93639726c35b346d9a19b31b4dad0cd980
  decide +kernel

theorem part_lrrrlllllrlrrllrllrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d98d9b1b360d9b1b31b66c0dad35a1b666cc0d99b0d99b31b361c6cd8d98d9b1b360e1ad9a3359b34d9860d9b1b1b1b66c361ad364d9b0d99b31b66c06ccd61b3634d9b1b0d66c9ad366c0d6c6b03666cc6d9b06cd366361d69b0dacd41b361b3366366c6cd83666cc6d9b03acd87568366c1b66c36366c35a6d1b66c1b3364d83670d9b1b361b86d9b0d86b4d8d9b1b360d99a9b66c06b35a03ac67626b474cec4d86b366c35a6d9839c366c35a9b366866cc1d2e4d8e9726c366d986cd86c6cc6cd99b30d9b583636680
  decide +kernel

theorem part_lrrrlllllrlrrllrllrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrllrllrrrll part_lrrrlllllrlrrllrllrrrlr

theorem part_lrrrlllllrlrrllrllrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74ceb18d8e6749b0d6cd8d9866b366c6cc31d8ceb186b666cc335b3636618e99d6303a67589b1cba4d86b666cc3359b336618e99d88db336619ad99b30c74ce903674e1b36366c39c1b4d8d9b06ce70d9cc366c6cd80d6a6cd8c6cd9b1b36076668ceccd986399d30e9d456d06d4d8d9b0eccd919d99b30c733a47598aecc535a81acd8d9b0e63a761b0d9b36366c1b35a6d80d9b1ad86c763b0d86cd8d9b36300
  decide +kernel

theorem part_lrrrlllllrlrrllrllrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrllrllrrrl part_lrrrlllllrlrrllrllrrrr

theorem part_lrrrlllllrlrrllrllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlllllrlrrllrllrrl part_lrrrlllllrlrrllrllrrr

theorem part_lrrrlllllrlrrllrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlllllrlrrllrllrl part_lrrrlllllrlrrllrllrr

theorem part_lrrrlllllrlrrllrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlllllrlrrllrlll part_lrrrlllllrlrrllrllr

theorem part_lrrrlllllrlrrllrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3366366c6cd83666cc6cd8d9b03ac760d99b31b36366c1b3366366c6cd07638366c6cd86b2d9986cd8d9b0d96cc86ccd98d9b1b34365b26cd36606cd8d9b0d999ad360d9b1b361b32d64365b26cd36686cb53666cc03669b361ab660d99b31b3636686b353669b341ce1acd4d9a6cd0d69b33660e61ad9b0d6a8d9ad4356a6d986b4d8366c6cd86ad46d9b0d5a86ad3666cc35a6ccd9806ad98da0
  decide +kernel

theorem part_lrrrlllllrlrrllrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8da6c3596ccc366c6cd86cb6660d9b1b361b36366c1b363668d9b1b36035a6c6b4d872e4d68ed19da31ad06b4d8d69b0e7199e2f135a06cd3668d9b1b360d9a6cc6cd8d9b00d69b3399a1b366c361b34d99b3436b4706d68db1c36d87306ccd98db1b61b1cd8e6c39c0d9b1b3586d0d99b8c6cd8e6c7361ce06cd8d9b0d835a6c6b4d87334cf1e19a1acd8d66c3666738cd00d9b1b361ad366c0
  decide +kernel

theorem part_lrrrlllllrlrrllrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d9a359b1ab358366b1b3366c0
  decide +kernel

theorem part_lrrrlllllrlrrllrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36369b0d69b1cb935a0d9b1b4d86b4d8e5a6d036731b361b36366c1b36366c366c6cd80d9a6c6cd8d87633b4636723ad19d66a31b341ad363669b0f19e26b475a33ad18d681b3635b0d8db1b61b0d9b1b360d9b1b636c346cd8d9b00d69ce36371b86c1b36366c366cd81acd98d9b1b8dc360d9b361b5a06cd8d69b0d9973330d9b1ad361acb66606d9ac366cd60e70d9b0d66cd8d9b066b4d9a6cd831d9b4336b36460d9b1b1cd8d86da36c1b361b3366363666cd1b0db35a1b66cc0d9b036d86d87386b46cd99b30da6b3660e74366c1b36366c3c70d9b0d9b31b1b358d86d6c36d81b36039726c6b9361d8b71397236b36466d9ac31cb906b4d8d69b0e71b1b1da336d135a00
  decide +kernel

theorem part_lrrrlllllrlrrllrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrllrlrrrl part_lrrrlllllrlrrllrlrrrr

theorem part_lrrrlllllrlrrllrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrllrlrrl part_lrrrlllllrlrrllrlrrr

theorem part_lrrrlllllrlrrllrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlllllrlrrllrlrl part_lrrrlllllrlrrllrlrr

theorem part_lrrrlllllrlrrllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrlllllrlrrllrll part_lrrrlllllrlrrllrlr

theorem part_lrrrlllllrlrrllrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1acd99b30b66ccd984e5c8eccd85d6689d2e43666cc6cd8d66c16ccd98d9b1b3609b356a2dad11b34d9a366c6cd82d99b31b36366c1366cb645b56a20d6ad175a26b1d62e9361b3358d9a6cd0b56a6ccd984ec5d88d99b1b36366c16b34d9a6cd09b5a2ec40
  decide +kernel

theorem part_lrrrlllllrlrrllrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9a366c6cd82d9b1b31b36366c13669ac6cd8d9b05b336366c6cd82359b1b36366c16b38d9b1b3609b3366c6cd0b5b363584356a6b51ab361ad9a6cc2d6ccd613b17623acc576629d2e9416ad4d8d9b0db33616d99b09cb91d98ae94d6a09b36366c35a6c6ad4da0b66c6cd86b36356a6c11b36366c3a574a6ad46ad4d582d9b1b361d2b5356a356a6c1366c6cd86ad4d8d9b05b36366c359b1b36083669ac6cd8d9b05b336366c6cd826ccd9b1b342d99b36366846ccd9b1b342d99b36366135b3361759b086cd8d9b0eb17589ad1cad4d6a0d9b1b361d3a34b5a64366c6cd86cd8d9b06cd8d9a366c6cd80b66c6cd86ad4d8d9b05b36366c3596c89b363668d9b1b360b66c6cc6cd8d9b040
  decide +kernel

theorem part_lrrrlllllrlrrllrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lrrrlllllrlrrllrrll part_lrrrlllllrlrrllrrlr

theorem part_lrrrlllllrlrrllrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd99b30b66ccd613968d69b336616cd99b309cb43666cc6cd8d9b05b3366366c6cd826d5a2dad11b3366366c6cd82d99b31b36366c136ad45b5a20dad16d689b1ad68b6b44d86ad4d99b30b5a6ccd984ec5c8d66a6cd36685ad3666cc2762e40
  decide +kernel

theorem part_lrrrlllllrlrrllrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c359b1acd82d9b1b361b36366c13666cc6cd8d9b05b3366366c6cd08d9b1b361b36366c16cd8d9a366c6cd826ccd6366c6cd82d99b1b36366c10d69b1ad361b34b9c6986cd8d66c3665ce3306cd8d9a366c6cd83669b346cd8d9b01c6b4d8d69b0db1d869a762ec4d6835a6c6cd874e3339c660d9b1b346cd8d9b06cd3668d9b1b36030
  decide +kernel

theorem part_lrrrlllllrlrrllrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e5c9b1cb9360b66c6cd86b4d8d69b04d9a6cd1b36366c16cd366366c6cd82366c6cd86b4d8d5a9b05b36366c35a6c6cd826cd8d9b0d9b1b360b669b346cd8d9b0439726b1d8ba4d86d8dc3638d9b35866cd9ac272e41cb93639726c3671b19b68db436341b36366c366c6cd8366c6cd86cd8d9b01b4762ec4d68e9749b4359b336619b3666cc274b91acd99b30cd9b336613a5c839726c6b4d86cd66b0d9b43634d9acd616b59a272d0366c6cd86cd8d9b06cd8d9b0d9b1b360360
  decide +kernel

theorem part_lrrrlllllrlrrllrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrllrrrrl part_lrrrlllllrlrrllrrrrr

theorem part_lrrrlllllrlrrllrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrllrrrl part_lrrrlllllrlrrllrrrr

theorem part_lrrrlllllrlrrllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrlllllrlrrllrrl part_lrrrlllllrlrrllrrr

theorem part_lrrrlllllrlrrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlllllrlrrllrl part_lrrrlllllrlrrllrr

theorem part_lrrrlllllrlrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlllllrlrrlll part_lrrrlllllrlrrllr

theorem part_lrrrlllllrlrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrlrrlrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ccd364d9b31b360e3a9d9a18d99b2674c366c69acd91b1366cc6cd86cd8d9b0675a3ad0c6ccd366c3669b360ceb1d6861b3636c366c6c35a6cd86b4d9b0398d9b1b1b61ad34d9b073037199ac6b4b49ce2ce71636b1b5a19b26b58cd036c365b3615d4c6ad1b2b54d89cacd58d5a44d9b1b1b1ad34d9b06cd1b2b54e61ab653709b33668cd8d5a36566c46e1359b1ac9b363566b066cb4d9365b26cd826b36364b59b246b36365366c6c8c8
  decide +kernel

theorem part_lrrrlllllrlrrlrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d8d8d64d66cd8732cd960d36669b26ccd98d9b04d59b1ac96ccd3648e7169ac6cca6cd8d91a4d9b361b2cd961b36355ab06cb64d9b30d5a9b36069b36366c3659b2c366cd86acd583365b26cd361b2d4d9b3046cb3658e71b19b3b0d30d996cb1b34bc78698366c6cd1b361b366366c0d4d966b1d3326cb3658e9d8699b4cc1b36364d9b1b3606a0
  decide +kernel

theorem part_lrrrlllllrlrrlrrlrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd366c35a71acd60d9ac73366c0
  decide +kernel

theorem part_lrrrlllllrlrrlrrlrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x738ce718e6c7361ce1b34dc6c39b0366b586cd839c6738c6ce70db1b1b361b8dc06cd8d839c5a7636c336686ce363366d86e1b06cb4f1c66cc39c6c66d8db0e6360366c6c9b3636c1b4db3606c6cd8d9335b261b634d9a3626cd8db0d9b1b0db361b9b036366c6cd86cd8db06d9a36cd81b436c6c6cd86d36c369b06c6cd8d8d9b1b1b60d81d36cd0d8d98e998d9a71b13b476866c758eb43361b4db0d9b0e783635a69b61d1b00
  decide +kernel

theorem part_lrrrlllllrlrrlrrlrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x72e4da3b19d8c6cd0dc6e19b31b66c35b360d8e71b039c5a72f135a1b38d8e36d86db069ce340d9b1b366c6b606b4d8e5c9b06cd8d9b0d966b93603ad19d68c6cd1d633b2d18d9a1b366c35a6cd83639d86c356c9ad366c1b46e8c1d633ad18d68eb19d968c6d0d9b361acd9b06c738d86b366cd8365a6cd9b03639d1b01b36c6d8366c6cd86d8db035c9b1b330d9b636c1b36c7606b4d8d69b00
  decide +kernel

theorem part_lrrrlllllrlrrlrrlrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrlrrlrrlrl part_lrrrlllllrlrrlrrlrrlrr

theorem part_lrrrlllllrlrrlrrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlllllrlrrlrrlrrll part_lrrrlllllrlrrlrrlrrlr

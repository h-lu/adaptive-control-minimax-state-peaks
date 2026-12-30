module

public import PeakReview.Proofs.MixM4.Part0049

/-! Mixed root 4, leaves 981987 through 1001943 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrllrrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cf0e6c3b29d0f31c6c365a9ad0da6d0d69b1b46cd8663c72cc6d56a98d9b1c6cc68766c6c6d83cd3683b36366c36cd81b5a6b46d68076c760f383b4e8790ecd8766c1dc6e0ecd806ad4d966e2c356b1b2ce9d1606d8ec1ad36c9b168d6669b38d98ce710e66c6cd3599a0d8e4371cf30786e8c6cba6c4d8b5a69698d965b306cd8d9cc3a6ce60d6a6d0766723b360e761ce1b9c1ce70f076cd86d9b00dcce46b66c6c76380e79c1d8e3c63b3606e7339036b46c5a6ada4d6a2d16b4d9b0db0b64da71b4d86ad9b05b889b362d366c5a2db1b16c9b66c36339c44366d3651d9b0ced93686c1b368e6766c3072d693696b480
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrlrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b19b4c399b1b366c60d69b3836c66e1b661b3635b0d8da66d81b36366c396cd80dad87866db431b3636730d9b1b3606b7498d9a6c6ce6399c0399cc6ce61d9b0e7076b46c1cd9b0d8d9b1b46c39c6c7366c360e66c6d8ed01cb4ed1b361d68e0dad8da19b59ad0c6cd8d9cc366c6cd8039c59d3a2c5b4d6a35a6b50ad4d96b49b4b5a615a873c2cdc9b6458b5a6b46b4d6856a6b4b5a635a5b4e0ad40d9b1ce29ad4cd9b446dc366359b1ad9a1b486d365359b86cd8a3b636d06c6b66c3636606b5a8d6ad40
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d99c8ecd8366c6c770d876b46d680dd61ad9b1b1d380e71d99c8ecd81bcb40d9674e8b1734d68ad4d96c9b2d9856a1b2ce9b458b5a56a6cb6365a2b50366d35479c33d3a1a1b36399d9b0c1b5a36b40
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrlrrrll part_llrlrrrlrrlrrllrrrrlrrrlr

theorem part_llrlrrrlrrlrrllrrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cd36ad26cb4c8ecd867666cd86d9b0368399e4d1e33b361835a6ad46b4d5ac1359d38b16b4d695a86cb2d5691a3969ad2d5a8d95aa1b3636366c70c9b6335b4e1c365ad31b4b5a60d9a6c6cd8d987381cd68d9b436b51d68359b6368366b1b3636361ace5a36cd86b06b2d4d9a5c81b56a4d97264f169b2b5a9b0d95ad321b36636c366c70d88ecd8d9b0db3606d91cda4e66d0db4c738d835a6b5a35a806b5359b2c356a9b2cdc5831e3a2b4d69ad4568d69a6b15a9acd66c33650da6d166b64db22d16ad2b53666c6ce196ca0d90
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrlrrrl part_llrlrrrlrrlrrllrrrrlrrrr

theorem part_llrlrrrlrrlrrllrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrlrrl part_llrlrrrlrrlrrllrrrrlrrr

theorem part_llrlrrrlrrlrrllrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrlrl part_llrlrrrlrrlrrllrrrrlrr

theorem part_llrlrrrlrrlrrllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrll part_llrlrrrlrrlrrllrrrrlr

theorem part_llrlrrrlrrlrrllrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad63659ce2c36c6b3996832e714d59ab1b636c2d369b1686b3563c7169ce2d065b8db428da6d169b6636cc2d16cd8d4ad94d9b1b361b363615ce8a1b32db1b135c8b66c6d85ce2616b4b56a3656a26d2d5ac35b3582e4d95ab53686cb5a9ad05b22d66ad1b35686cd5a366c15e36d0a72b6535a39b15ad935b229ad4365738a6b46cad6c9b4535a82cdad1cd6a1435b361b16e26b69b435a2e7116cd8d9b0db360b6b46d684d5aa6b46d6536a1b2da6d066d35a8d6b508da0cd696b3561ad2d5a910
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ad62e59b8b1356b16cb3a71622e6d1359ac5b8b374589b2cd962dc6d166d935a8b445cda2371b68569ad935b48ad46b4d68d69ad0ad4d699ad4e1ad335a9b057286d68dad0b4e5b49ada6168b5a6ce1ad3615b29b4cda6c369c6cd82b6505ad356a396ad426d356a35a6ad42b5365ad26b4b5a615a8d5a9ab35686ad63569ab415b29ad33569ad0d5a9b1cae535a0adc50d6a6ad46b4b56a169ad2d69c3656b5360b916b3563569b2b43566ad1ab4d95a0ae714d5a9ad1b2b714d686ae535a39d15d35c8a6b415cdb428335a6ad46b4b56a10
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrlrl part_llrlrrrlrrlrrllrrrrrlrr

theorem part_llrlrrrlrrlrrllrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrll part_llrlrrrlrrlrrllrrrrrlr

theorem part_llrlrrrlrrlrrllrrrrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1bb1c78c35d38dc3738371b8780e8dcb4dc71b8c18d9b1b361d8d9b06e8db21ad366c36cd826b5a64d6cd8a36c9b943566a66cd835b49cb690d5aa6cd5a1ab66c1869b36366c365a6b43366c6c6cd864d9b1b361b36366c1b335a70d99ae4d819b35a366c366c6cd83621d4d8ea6c35a6b436c6d8639b361d366c1cb64d96cc1b66c36cd830d8d95aa7386cb64c9b3636366c3666b1b360e70d9b1b1ccd86c40
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6da746b4d686cda740db29acd69ad0d9ad35a03966b335a4d8d691d4d5ad0e6d681b339366c6c9ad3635a46b9360d66b4d686cd69b00ed3a366b43a71b3606d671ad3686ccda6d01cda9ab5a1d35ad035ad3635a4b64733698d9d300
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b35a6c6b4c5b36235a746b4d6874e35a6d0366726cd3566a8d9a6c1b359a366ac0d69b361dc6c36ce1b06e59cce41b58d8eb07336398d9b1b38366c6c6ce19ce3670dc738360d69ad1b36371b06cb93635b1b1b361d36036699b36346cd337386e1a1b34d98e71c9b301b5356b43a6b581b36cd86c6366b366c0d9b1b60d9b16cd89b2d93658cda6c46cd8db0cd69b44d9b1b361b66c1c6b4d9b0db36086cd3668d699b636361ad2db1b1036731ad80e73369c399b4c1b566a96c8d74c6b981b36669b33660e672733661b34d9ac0e6b4d683cb46ce3663671b3063746e0d9ad366c1d86d8e1b3363359b13666c6d986c6b3636b08d69ce1ad235a66cd8d86b4b66c46b4d8d6906d3680
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrlllrl part_llrlrrrlrrlrrllrrrrrrlllrr

theorem part_llrlrrrlrrlrrllrrrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrllll part_llrlrrrlrrlrrllrrrrrrlllr

theorem part_llrlrrrlrrlrrllrrrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ecd9c367381e9c1ab9b51cda836699a74e80f5cc6b41ed3681d5ad1b3686b58d9b03b9c03d9b86d83ce0f36b437076c6d807ce36c3670766cc6d81da6b61cdb03ae635cc00dcb93639b1ce1ad35a0d696d8d8c36365a6ad46cb4c6c39726ad1ad31b1b3580
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrlll part_llrlrrrlrrlrrllrrrrrrllr

theorem part_llrlrrrlrrlrrllrrrrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x76c370ec63ce39d036731b61b3cc790dc1d9b50ecd83c766c037638f186b39c6e1ce7660738dc3700f2c766e1cc1e8dc3c70f3a39d806ba9d8e3c603596cd86e19b5a362732d9c4da2d695b366c36c29ab650d6a6d16ccb64d0d8e5ab51ab511cce6399ce0e6731ce37039d0d69b361ad366c1366cd8d9b0c9ada6d146d95936aa8736564daa3ce19cc1b935b21ab56366ad0d9ac6cd821f1c3634d969b4e1b86b4a3ad1ce1d3a1b4da1b636276639c7383b1dc9b035b26b6436cd86c606d636c0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1adc6c6e1d8e0ec6726cdcc6c6366b366c0d9b1b60374b4359e3398db1b1ce070d9b1b3661b361b361b36399732366c361ad35a8da6c6cd8cd9a0da6d1b39836c6d0d69ab51b3633671366c66cd8c1b35a399ce06d8db01cd68b64d968da6c6cd98d9b381cd9b30738d69b360e6d06d36365b23671ad03569aa5b26ad1b36398d9b1ce0d9b1b8673636c30d9a6cd1b339360d666cd8d1accdc6c61ab53568365a9ad01b634e6366c6cd8738d9b06ce0db1a69b38d9b0d9b360e7039b1b1b26d8d1accd9936364d9a035a9ad1b4e8a6b64d68d6a6b41b362f266b44d65b362399b4e1cce987384d9b16cd89b62d9b11aad99355aa06d3a3953a71b4e835ad89ad46b98d6c3272d9b135b2356a9ad500
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrlrll part_llrlrrrlrrlrrllrrrrrrlrlr

theorem part_llrlrrrlrrlrrllrrrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b6c69a6d331cd9b0e70dcc6c3c6ce707386d8e06b46e3639c366c7386cd83b91d8738763706ccd8d6c0ec71c9ce306cd8d3671a36356a72b51cb397203cb1d63b8d81e1cf30c6cb5b1b4635ce239959aa8d996a6c1ad359ac366cd80
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrlrl part_llrlrrrlrrlrrllrrrrrrlrr

theorem part_llrlrrrlrrlrrllrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrll part_llrlrrrlrrlrrllrrrrrrlr

theorem part_llrlrrrlrrlrrllrrrrrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce36669d9b036cd0dc6e1c3b361ce3ad870766c3b360399b631b46cd8e666b41b5731c1b334e66d8c36cd837334d7301d3635b0e71acda30e71ada1d6c38dd00d9b34b45b355a26cd68b66c45b935b489b362d9b135c8b66c5b3626cb9b11366c5b3626b645aad9b1356cd888b5ad272d6a443ac5a738f1c371b3839c7386e06da6336b4d86371ad8c6cd9b0db41da38d9b1c3671b366c01b35a2d9b18d9b16cd8d0b96b49b4b5a44d9a5b3626cb9c45acd8d66b4359b1acd68346b66c4d6ce2336b49b5a4685b4b56a4d696b5220
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b6363b0d74c6cd8369b4d86dac0eb471b8d8ed06b3c369b4d80e9a74e478cd86d9b2d0e71e380d6ad638746b698e35a6b46ad60d6d6306cd5ad18d6c66d6c0e9c9ac6cd6b180e56ca5ccb366c5a26adc52d59b362d116cd89ce2dc4e2d69ad1ad686e139c5b3626c5b362d9b135a22d9b44366c66d366c1cd9b0f078e366c70d99cd9b01ab3563966b0d66ac6e2cda5827336366d30e71ce1ce360e6b46d35a11b5336d4372359ad1b51b472d9b1d0365b386ccd9b02d9b4c733c1b358d9cc1da36b420
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrllll part_llrlrrrlrrlrrllrrrrrrrlllr

theorem part_llrlrrrlrrlrrllrrrrrrrllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad99a733660d9a6ce61b34d9b039ad35a0f2c6ccd98d66b06369b43761b366c1d86d8c6ccd8b64d66d866cdb08d99b235a5b3631b2d9b11b4cda41ce0da67333730da86cd8d9b0d9b1b3605d366cc2f135ac6cd8d8d9b1b3605cd6b086b4e3731b1acd99a0e6731b361b358d9b02da6cd8d8d9b074d99ad36074cd98d9b1b1b360d6b1b36366366c6cd8046ae668d66c39ab5a0dad9870dc6c66ae668d66c1b66c36b9980e5c9b346cd3986b368ce713699b48d99b26d8d030
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrllrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d336c6d0da36ce1cc74cd36717303699cccd9c6c36836c6d86db0733a70769b0d6ce86b06b4d8d9b1b1b61cccd9c7300d99d361d3686b6366d06ccd66c2d6b186d366b0e6d0dac67381ce8e70d9c366c6cd8366c6cc6cd8d9b067334e71b30c36674c6ad8d9c1ae636673606ccd698e35b31b00dc6e0d69ac6e274ccd9730d9b11acd99a359b0e9acd681b4d6ce1ac6e236c6c66ccd9c68d66c06cb58d95ab582d365a6b2d985b23669b33617389ad98b5b10d5a9ab16c9ad2d64d696ce22dc46cd8d9b0db360b71b684d99b1ad9866d8dac206d3a0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrllrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72cecd836c6731b66c360dcce4375a31d0d9b1b1b361b386cd8d8d9b09b36366c366c6cd835b26d90d9b1b361b36366c186b64d5a8d99b31b2d8d96c0d6c99b3366306d8d398db361b61b4d836c696d9b0db0c366726b6346ccd930399b4c6ba60dc6d9c3631bad0d9b3606e3636c1b362d93566c5ce2366c6d85ad3689b36366c36cd83369ad1b5a10d69ad1ad2d9b18d696cd881b636c0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrllrlrl part_llrlrrrlrrlrrllrrrrrrrllrlrr

theorem part_llrlrrrlrrlrrllrrrrrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrllrll part_llrlrrrlrrlrrllrrrrrrrllrlr

theorem part_llrlrrrlrrlrrllrrrrrrrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4d99b4374366c6cd86cd8d9b02e6b585b53669b3636609cb6d10d9ba361cd5ccd06ce6366c366c6cd8173666cc35cc6cd8d9b039b3661b53666c6cd8d9808d7331b361b5ac1b6a386cd8f0d7331acd836cd86da81ad36366c36c5a72e46cd39813c5a736b0b91ad6c4e5a1d366cc2dc4d6b1b36366366c6cd81735b308f169cdac2e41cd5ac38d9b19b3630bc66b638da704da9ad35a1b6a1b3639c366c73605b5ac38d9b1ce1b3639b020
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7333671b0d9b0da733365cc0e6ad99a1e0db386d8766c1b4cd6c7435a6b06cdc6d839acd99a035b31c6b6626d363691cdb0e4dc6c1b336366c6cc36359b1ad3584d9b4c73a1acd6688d5b31b3586ad98c6d366b0da60369d0d66c6e47333968d1ab998d9b0e6ad681b8d66c72371b1da1ab666359b01b6368b359ad168d5b345a6d2d90d9b169ad9356a2d1acd8db360b64d99ad85b881ce0da66d3730da86cd8d9b0d9b1b36074d6cc3c35ac6b3635a6b41cdac07335ac70e8db31b1acd9968366c6cd86cd8d9b03699cccdb0da86cd8d9b0d9b1b36019ab9968d9b139ab5a0dad61c35cc9ad1b89ab9968d9b11ae6635a6b439ad603966b1ad361b68b36968e5a6b408
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrllrrl part_llrlrrrlrrlrrllrrrrrrrllrrr

theorem part_llrlrrrlrrlrrllrrrrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrllrl part_llrlrrrlrrlrrllrrrrrrrllrr

theorem part_llrlrrrlrrlrrllrrrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrlll part_llrlrrrlrrlrrllrrrrrrrllr

theorem part_llrlrrrlrrlrrllrrrrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ec71e235ce3c70dc371ce1e038dacdc67218d9b1b361b36361c5b5a39a29b5368d9b0d9b1b360d8b69ad46b4d6851b36364d8b5a6c6cd85366c6cd86cd8d9b06b64d6c85ad6366c366c6cd8321b3636c3635a6d1366c6cd87366c1ce86b4d68dad08cd99aaa6cd8d935a6a3366c6c6cd8640
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b66e706b46b4d5a8d6986e634d863719c9ad35a35a35a6b46b430d672e475b0d9b06d686b3ac6386cd8d9b0cd9b1b1b36366c1b0d69ad16b4d98d69b3608d6c6b3586b630d699b636c39c1ad2db1b611b2d935a365b260736a39b41d68e36c6c766c0dd86b66c0e71b86eb40d69ab52b51b362e71366c5cd886b4d68d69ad043ad3568d698b64d86d69b1ad24768b4d9b86b61b1cda3988e70dc6b66c1c6ec31b362d935b16e239731b2e435a6b46b4cd69083a6ad6c6d0d95a72366cd36a6c367381ad35a35a6b41b3669b3431b386cd8e8d9a36726cd0e701f383e43736a39b41b669b346cd240
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrlrl part_llrlrrrlrrlrrllrrrrrrrlrr

theorem part_llrlrrrlrrlrrllrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrll part_llrlrrrlrrlrrllrrrrrrrlr

theorem part_llrlrrrlrrlrrllrrrrrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad2d59ab435a96ad365682dc4d6996cae535a1ad38b715ce29ad067388b9c569b62b46d2b5395a86cad366b4568d95a9ad8ae5065cd6a3a6b50a72b5356a3569ab435ac56d29ab51b4ad93656a0e2d69ab51ad356a1435a96ad365686d32d96467389ad38b9d15d37229ad0d6c9b174e8b726d9136233c6d116ab4d69ad15a8d69b352b50da69696cd5a836369ad46b5a84d69b2d615b356c29ab51b36632da64dc56e286cb6636c2d96b1b6704d722d699b3196ccd69b0c9b2b66d8506e1ad4d5a8d696ad4230
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x738dc3b3471b83b361ce37036cb2d9b4365835ad9ad0d6c874b66c46cd8db0db60da66cd8da0d6b66d0d681b4dc8db3636c36d81b06d69b360e7166cd8b43a6c732d6c60e6ab4d9b1686da6b4b640371aecd81c6e31d9b0e71d9b0e0ecd8738e701ad368db386c7333671cc0db4e0d6b46db386d81b5a0ecd871ad2d86e63638d99b38d1c1ce3743b361c6d98d8ec00
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d66c368d696ce436ce1d31d9b06d335b1b4366c0e71b6c8771b0e36d86db0766c036b35a1b2b9c5873659ce2c1cd59b362d0db359680d6b1c6b35a36b06ba61ccb596c6b69c06d33699a6ba61b581ad9ad0d68d6b1c6b35a36b0366c5b3588da66b63686e46b935a3699a6cd8ba601b53366b1395b2366d26b4d68d0d6c69b335989ad62b66cd11b4d6c4d96d480d69b670d86d3999b38e606da706bb360d69b670e60dad07633c68f1c6b368c39c79c38766c38f1c06da4cda5cccd9c730da8790da6e619b5366c1b4d9b0db41d8d399a6b986359b33471b4d9b400
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrllrl part_llrlrrrlrrlrrllrrrrrrrrllrr

theorem part_llrlrrrlrrlrrllrrrrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrlll part_llrlrrrlrrlrrllrrrrrrrrllr

theorem part_llrlrrrlrrlrrllrrrrrrrrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b68d68d9cc366cb4d686ce623a71d386b61b66d0e98da71a6d3a36980d6b8d686d69366cc46d8e8dd0d9b0ee6361ad9d0d603746e19b3631b368d9b0b66b86cd846d36c3a6d839c39c738738359ac6cd86cd68d9ad05ad36366369d1ad36086b362d66d136c716b63c88e74738726e363986cd9b0d9b360b5c6d3a1b3674180da6ad61cd6b036b45ad3671b1b3609b398b6a6cd359b046b66c358db13699a6b4da3986cd886bb2936b45ae4d9b1b1b3608da6b66c358db106ba4d6d22d396b49cb5a45a35a5acd61ab59ad05b26b4b5a6b435a5ad35a0b710d9b15a9b3639b0ad46ad4d62dc4d696cd89ad8b645ce20763a0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6e36d86c68d6766c1ccd36cd86c0dc6c6eb460db361b19b66c3626b66d0d6335b35a1ac46cd8d8d9b0e6366c6c6cd84d9b46cd86cd8d9b06ce1b35a366c366c6cd8306cd8b66c4d9b16cd88d9b1a69b36349b36366c36c398d9b1b361b6180d666b4d686cd69b40dc6d1b8db61b186e36371b06b4d69b456a366c5ce26cb64d8b66c435a6aad472d35a0763a0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrrrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrrrrrrlrlll part_llrlrrrlrrlrrllrrrrrrrrlrllr

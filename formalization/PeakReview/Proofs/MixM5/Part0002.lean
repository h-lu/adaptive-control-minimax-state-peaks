module

public import PeakReview.Proofs.MixM5.Part0001

/-! Mixed root 5, leaves 43580 through 65414 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrr : start.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c356d8b91cb4d74e177087a747316cd88f4e34dd1b82175a35ad0eac76716a08d9a6cd86ba5a3a3d2e492eb475875ce1788eb410d5b31d58ea392ec761d3a11abab471c90d9b1b361d8ec3b1d82ec761ce86c1b36366c3b1d8763b05d3a3a743606cd8d9b0e9d86e16e3623669b361d8ec3a760ba7473a180
  decide +kernel

theorem part_lllllrrr : start.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrl part_lllllrrrr

theorem part_lllllrr : start.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrl part_lllllrrr

theorem part_lllllr : start.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r (by decide +kernel) part_lllllrl part_lllllrr

theorem part_lllll : start.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l (by decide +kernel) part_llllll part_lllllr

theorem part_llllr : start.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cdc71c8f1e1cc763673360e9b371b03b1b66c1cdb00da9cb371c6e20d72c6add1b8686a36b364731cc9d6a1b363669366c6ce3670e0d66c9b36366c4366c6b49b36399b31b06cd4d9b1b348399cad694cd95ad8b47501aae699e348e1d38b64d69b361acd9b0c6da359c1b334d63560d6cb64d66ad85a9ab46acd80d659b80
  decide +kernel

theorem part_llll : start.l.l.l.l.ok :=
  Work.join start.l.l.l.l (by decide +kernel) part_lllll part_llllr

theorem part_lllrll : start.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d366c69a366c731a6cd8cd0d6a9d0f24d9b1ae61caea1b8d8d6c6d86ce0d9c731ccd9c41b3634d366c74cd1aba81cb655b38a9ab6541e3955b362a6e5508e55b38e49b46c5b36334d9b1a68d9696ccc8d6aa7435c90
  decide +kernel

theorem part_lllrlrl : start.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x74d8d69ab0e760d726c6ccd98d86d8395db18ba45ab649ad0e9b32e51d3656ca1d8e1b3366363666cc6ac36c6d81d3399d386b0d5d3c8e45ab5a688dae63a1ad0d9c69acd668d99b334391b638ec72ce59a1b81b663c8e5b626b90dcd8c738cd9b183395a9ab51b8cd36c668639973761c3cc3d866da31ae41d5a46cbc669ca6ccb943a035748da95ca69b34d8cb6d1c4da5728743d256cd9ce1b60f4a5d48ed247a51ab665a9a3a80
  decide +kernel

theorem part_lllrlrrlll : start.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce673874f1c0f1e983bc473358ece61c79d0db83a6078d69d3a40eb9c35cc1eb447a709e71ba6c38738e5c703777411cd68da36b663a1b4d6c369c1e4dc720d5d38d36c71a35ca03cb98d6c1d6a740366c6b3561ad35a16d8d89acd668dac2da711acd9c5a8d69ccda6d82d6c4359ab1b32cdb4717282d69b346cd684db1c5a9ce2c6b4d68d69b342d9b1366c5872b34dad1b1729b38a16b535a21b638b94e54d69b39586da16e3626ae5668ea2da640
  decide +kernel

theorem part_lllrlrrllrll : start.l.l.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36395a72b50d9a6cd82d9a6cd86b5a136672b4e561d45b58c8da6cd86da16e8e26b4d9b0dad0b6b4711b363672b50db1c2db1ad874ec13566ac6d8cbb1936c65d8c86cd8d85b363959cad0d69b360872b4e568d9725b339885cace568e746c5ca6b4d9b0dad0b71c4366c6ace5609ad366c36c2dad1c4d6cd8716d8c8e569cad1b32e64d99686cd8d869b36395a6b4359b3609ad358e5a6b43669b0b66c6b4d86b66c10d59ac6cb92d7242e5672b1ad366c36b42db1c4d9b34745cc86ae566ac10
  decide +kernel

theorem part_lllrlrrllrlrlll : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b5a6cd86cd9b04d9a6cd86cd366c16b53688d9b1b3635b0d86b358d9b1d8cd05b36366c366c6b3609b36366c369b1ad360b59b31ad10d69b361b5a16d8e26b3668db0b6646b358e719a9ce2d90d9b1cad35a0b66c6b361b366c1359b1ad361b34d6685ad36882
  decide +kernel

theorem part_lllrlrrllrlrllrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllrlrrllrlrllrrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b358e65a738b4366c6b356839366c6cd61ad366c1359b1ce2d4d686cd8d69ac16cd8d66c366cd8239b61b366c1cc6da36c346b4d9b0d9b360cdad1b6861b6366c366c6cd83735a1b436c6b61b36366c1b4e0d9b1b361b36366b0733a46cd8d9b0d9b1b360d06d9b0d8b9c4d9b168d9b1b3587368731b36366c36c391b36c6b436d0cec71e181cd38738b4e716a369b61b4d9b06ce1b68dad0e46b4d9b0db360cdac6c60d5a6b47366c362e713965a83646b3668da336a6c635a3669b361b3619acd98da31ad0d969ad1b538da9c3399b18d683539c5a6b1b362d36686b4d8d5a6cc10
  decide +kernel

theorem part_lllrlrrllrlrllrrr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8da6b61b1b68d86e6360d9ac6e4d8f19e30359ad1b60d9b1b361b36359ad06ce0d9a6c7334d86b358da6d19ce31cb06d386cd8d9b0d9b1acd608d9b1b361b86b6366c361cd9b0dc1b36366c366c6cd8366c6b61cd9b0366c6cd86cd86d9b0db01e369b0e6ce0db4db072c6d9b4343d8dcc1ada8d735a07a6d8366d06d6c6b60d6a6d1da83b4da1ccc06b4d6359b06d35a36366c6c398d6c6d1b1b36361e30dcc6c6da33c61e366c3c6ce0ecd8675a30366c1cd8d8d639ce1cc6cc35a6ad9866cda31b8b46cd99b343366b518e6c6720d69b0d9b1b3361b62d35a366c6726b410
  decide +kernel

theorem part_lllrlrrllrlrllrr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lllrlrrllrlrllrrl part_lllrlrrllrlrllrrr

theorem part_lllrlrrllrlrllr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_lllrlrrllrlrllrl part_lllrlrrllrlrllrr

theorem part_lllrlrrllrlrll : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_lllrlrrllrlrlll part_lllrlrrllrlrllr

theorem part_lllrlrrllrlrlrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1e2e4d9b61ad8d9b05b68d9ad823ba17626f1c37a70ec0d9b1cd8ec3a60cdb1b46b6366c10e746e85b389ad366c36b42db1c47636c3b1b60b9d1b84d9b1b3c5a1b36359ab05b36366c366b6082
  decide +kernel

theorem part_lllrlrrllrlrlrrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllrlrrllrlrlrrrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8d6c366c6cd82db1b61d35b04d9b1b39686cd8d66b069b36366c35a6cd8235b1e336986cd68d9dc34f1066d8db0d9b1b396826e4d8ee87631e343c6b4d730dd07374706db1ad8366c733986cd9b0374db06b366c36b40371d85cc9b5b0ec2e711b636c366c6c37463a6d86cd9b072366c6cd86cd8d8758c6cd8d9b0da6cd83903663672d1b934edb06d68e1dc3906b358dd1da17326d9b0dad0b9c41a0
  decide +kernel

theorem part_lllrlrrllrlrlrrrr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x736c6dc70393ce84d78e1cce6cda1b6c06e38d8db46c7361cc1ba361b635e38366c6cd8390e9e61b71b6c1cd835d368db1b60d9d36806cc6e378c6db1c0d1dd0f0da6d86b6366c1ba36c6cd80f4f307706ec70dd2366c6cd83a66cd8d9b00d6c6b61b1b4db0d86dad1c3c86cd8d9b0e6cd836c6b61b0f1b36366c35a6cd81cd9b361b5a00d69b347368399cd9b60e6da078cd9ad8d6c1db1b406e8d8e6c398da6d86c6e361b6b4760dcc06cd80
  decide +kernel

theorem part_lllrlrrllrlrlrrr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lllrlrrllrlrlrrrl part_lllrlrrllrlrlrrrr

theorem part_lllrlrrllrlrlrr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lllrlrrllrlrlrrl part_lllrlrrllrlrlrrr

theorem part_lllrlrrllrlrlr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lllrlrrllrlrlrl part_lllrlrrllrlrlrr

theorem part_lllrlrrllrlrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lllrlrrllrlrll part_lllrlrrllrlrlr

theorem part_lllrlrrllrlrr : start.l.l.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad39b685b88f1726cda36c6cd83936c6d35b0439969ccb51cdb0db42dc7135a6cd86d685b5a3882d66cb46b4d9b685ce21b363959ccb41369ad86d685b68d89acd9b0dad0b6c711b36366c366c6cd83935b1b361ad366c1366c6cd86cd8d9b05b36366c359b3608732d4e5635a6cd86d685b5a389acd9b0db0b6b1c41732d3958d9ad86d685b389b3668dac2e710d9a732ce5608
  decide +kernel

theorem part_lllrlrrllrlr : start.l.l.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lllrlrrllrlrl part_lllrlrrllrlrr

theorem part_lllrlrrllrl : start.l.l.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l (by decide +kernel) part_lllrlrrllrll part_lllrlrrllrlr

theorem part_lllrlrrllrrlll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x76b6361b9b07a39c6ec361d3b3036ce63740733c8d8d9b1d730d9b386d81b38f1d300eeb981de81cdd9c73636c036f3367006d9b361ae60e6b661b366c36b03b4e1ce8ec7036cd8e6d8738366c6b63606bc6366c738dc0da6c6ccd8d9a1b3366c6d01b666cd86cd9c0d69ccd9b06ccd9a36b4036c74749ad8e8e46ae51b38dc6c3666cd8399b361b98366c736361b3359b06cd663b0366cc6b986d8e1b366c368e600
  decide +kernel

theorem part_lllrlrrllrrllrlll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3636730d69b0d99b361c366c733986b4d86cd9b0c366cd86b661ad98e1b366c35b30ec60e761ce86c9b8e9e60d9b606ad4d5a8d366b2e591b606b636636c6b8364e6c6ce66366741b366c0d71ad869b35b0db00
  decide +kernel

theorem part_lllrlrrllrrllrllr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b66c738dc1b3635a6c0d9b3639c6e06cd8d9b1b360d9b1ad35a036cd8d9b0d99b3606d3666cd8366c6cd86b366c0376c70e6d98d83cc73a703cd8c76d1e073666c68ec6cd98d80da6c6cd3986cd93666cc06ce71d8ec1e3b30366c6c6d8d8e1ce33a7461b39365b0dc7361cb836669b26b61ad4d8d81ccce718e66c36699acc06e6c6e1db31b60f1ad98d83ce1e3a701ad368dc731d8d8c6d39c6039c78f0738e70f876c6c1f0f3806cd98d9b0db1ae61cb1ad8db0c74e8cd9b1835b1ae1ad8d8ce568d9ac00
  decide +kernel

theorem part_lllrlrrllrrllrll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.l.l (by decide +kernel) part_lllrlrrllrrllrlll part_lllrlrrllrrllrllr

theorem part_lllrlrrllrrllrlr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1cde66c0decd9c0366ec8db66c73600
  decide +kernel

theorem part_lllrlrrllrrllrl : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.l (by decide +kernel) part_lllrlrrllrrllrll part_lllrlrrllrrllrlr

theorem part_lllrlrrllrrllrr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f4738de1b83a78e06d9ce1ba07b1c36d86ec1ce369cd81d66b43b31db180eb9c1bc370db61bb03c71ec66d8e0eb9006cd8ee1b3366c360d9c7a35cc740d9a6cd878cf1e0d9b469b36a36c00
  decide +kernel

theorem part_lllrlrrllrrllr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_lllrlrrllrrllrl part_lllrlrrllrrllrr

theorem part_lllrlrrllrrll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_lllrlrrllrrlll part_lllrlrrllrrllr

theorem part_lllrlrrllrrlr : start.l.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ed871b5b1b0db4d81ce399ce91ae03e26f5cc0df407a639d239b0eccd9b0d6cc1b5b30d66cd86d6075b31d0dd1b58e035a69ae63a3a4d6cc747239674a03ce39c399ce073669e939c8da1ab5a680
  decide +kernel

theorem part_lllrlrrllrrl : start.l.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lllrlrrllrrll part_lllrlrrllrrlr

theorem part_lllrlrrllrrr : start.l.l.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1dcf03c787c3d81d3c8e70db361b366c39d06d9b0d9b1b803d1ce3e1e0ec71d8f239c03d3c7079d07b8783e9d83ce80f98fa1f00733ce0db1ad9b06cd8f3870dc7386ce70736c6d839ce01b636730d9b46cd8d738c0399ba61d8ec3a761b878f03a7476363b1b383b1b61ceb00ec761b874ec361d359b361b0ec6d68d81d8e8ec743a71ce0e9b36366366c1d366c6cd86c03c7878e1d3a3b1d873878f01ce8d8d8e6d6361b9839c6e1b361b59ad86c36d8c007c787a78e0fa03d61e873c1b4d9b0d9b1cda0f387a70366c7339c6c1b34d68d6ac6dc4d81ad36730d9b1d36800
  decide +kernel

theorem part_lllrlrrllrr : start.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lllrlrrllrrl part_lllrlrrllrrr

theorem part_lllrlrrllr : start.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lllrlrrllrl part_lllrlrrllrr

theorem part_lllrlrrll : start.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lllrlrrlll part_lllrlrrllr

theorem part_lllrlrrlr : start.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c3ac75a1d8eac1763b0ec7608d9b1b361d68dcb43b32c771b16a0bb1d61d8ec10d9b1b361d8ec3a760ba746c46ccd9b0ec7561d8e1763b0e708366c6cd874e8dc2d9b11b36366c3b1d874ec173a370d06cd8d9b0d9c5a8d9b1b361b8d8b6640
  decide +kernel

theorem part_lllrlrrl : start.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l (by decide +kernel) part_lllrlrrll part_lllrlrrlr

theorem part_lllrlrrr : start.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0ec761ce85ce8d88d9b1b361d8ec3b1d82ec761d3a10d9b1b361b32e51b36366c3a761b85b8e20d9b1b361b38b51b36366c39c6c5b321b36366c36366c6cd872b036cd6c1b98735ce1cce66c0dad8d7301e9d0f523a4f339c367381d9a6cd87581d731ad83d481b34d9b0d5b342d6cd1c4d6b1c5ca366b1ad371686cd8d9b05b36366c359b3609acd8e716a732d0d5b342d5b3474439599acd9b0ea2da993a56077a613e628e565ab5a368b664e951ab5640
  decide +kernel

theorem part_lllrlrr : start.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r (by decide +kernel) part_lllrlrrl part_lllrlrrr

theorem part_lllrlr : start.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r (by decide +kernel) part_lllrlrl part_lllrlrr

theorem part_lllrl : start.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l (by decide +kernel) part_lllrll part_lllrlr

theorem part_lllrrll : start.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d3398e668db1d1b3b0738dc1acd9b0db30d6cd8740d6d8ce6399a0d56ce370e9c46e65a83969ca6cd98da36a70db1c7306e5a6a1ae658da0d9a6cd1cd8cd9b18d6c69b36306d68e86cb366c6e0d966cd8ec0d69ad06b4da3a69b31b4d83a70d966d8e86aba46b4d606ce66369ab0d9b1b360d9b1b326cd8e6435cc71b4e1b3391b3634d9b1a0d69b474e86ce273632da693a716d3a21ccb53566ae500
  decide +kernel

theorem part_lllrrlrl : start.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad35a35a6b435a6b46cd88d66a6b358d9b10d6731acd86b4d68d69ad06b366c6c835a6a71b362d6c475a51ab4d8d69ad1ad35a0eb2d035a6b46ce26cd8e67306b358d71b870d9b1ad8db0da06cd8e71366c6a366c6cd8d86cd8db1d1b01b362d9b1369c5b362366c5a6cd8e3a4366c5b362732e711b362d6c4d71b616b5880
  decide +kernel

theorem part_lllrrlrr : start.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d6c6cd8369ad1b68366c6cd86cd8d9b06b4d9b0d9ad80d9b1a6cd8dc1ad34da6d06cd8d366c68d9b1a6cd8d0369ad86b686d8d86cd9b0dac36b1c1ad8dc36c70e9c738366c6cd86cd8d9b06cd8d6c35a6b600d9b19b636346d36363669b346d3681ce2e64d9b1b1b3636d0d9c0366c6cd86cd8d9b06b4d9b0d6cd06cd8cd663666c1ad366c635a6cd8d0d9b1a1b366c36c369c35b1b46cc366c66cd8d9b06cd34d6cd06cd98d9b01b4e8b9935a6b346b4e872a3959ad368e939c40
  decide +kernel

theorem part_lllrrlr : start.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.l.r (by decide +kernel) part_lllrrlrl part_lllrrlrr

theorem part_lllrrl : start.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.l (by decide +kernel) part_lllrrll part_lllrrlr

theorem part_lllrrr : start.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce3636738d8e71b06cce71b8738dc06d99b30d9b3636701ae71b1b3703cce635b03733987671b38037646dac1ce1b3399cc6cd8366c6cd8d9b03666e36366c1b36371ce1b3603ad361ad9b0766c6c35cd8d80399b1d68dccd839d83ad1d9b06ec06db0dd0e6c366ce36706cd8dc6e1b3606d9b0d9a6ce36701e66c365b36360db361b3671b0036676c70ed383ccd98759b03a67663b01b363b31d987663b306cd81aeb4766c1b8754c3667663b30ecc7660d9b00
  decide +kernel

theorem part_lllrr : start.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r (by decide +kernel) part_lllrrl part_lllrrr

theorem part_lllr : start.l.l.l.r.ok :=
  Work.join start.l.l.l.r (by decide +kernel) part_lllrl part_lllrr

theorem part_lll : start.l.l.l.ok :=
  Work.join start.l.l.l (by decide +kernel) part_llll part_lllr

theorem part_llrlll : start.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8cd366c5a366c749c9b363342ead4d56a13a5a69ad8b4d61748d9b1ad89ba3a1b363351b398d66cc7435cc6cd61d35b10d9b1d274ce81e87a55aa6cd68abb1509b362d35a5a366c5a9ad2d0baad56a10
  decide +kernel

theorem part_llrllrll : start.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d8dc3639b1b361b0d9c6c6b1b36366c35a0d966ccd9c1b2cd96cd80d5b361d2dcc46ccd66836d86c6cd86d68d6366c1b2ec70d6c356b4d8741b36366c3b19a366c6cd86b40d9b1ac6ce358d9721ad354d69b2d906cb35b3435675072d92e66b6361356a5b363669b08e59a6cac1b4d68d6c3ab44eb2668e66d3616b6626cd359b0b5ac46b662d35b317480
  decide +kernel

theorem part_llrllrlrll : start.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b366c2d6b135a6b3616cd688d6ce1749acd9a2e90da6c763366c760d763a06cc6ccda6d0e61d2e935a359d2c6cd82d69ab511b38d7631b43366d361366c6cd39685acd5a20
  decide +kernel

theorem part_llrllrlrlrll : start.l.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ba74368da66b46b5a1ad8da5a35a6cb41ba3a7502da6c758ec3a5a3a6758e813ac74758ea1ad1add1b1a2d6b63684d99b363616b366c6cd823a751aea4174ce9363b4d85d626b5a6c2eb11d2e93ac5d208
  decide +kernel

theorem part_llrllrlrlrlrl : start.l.l.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4d8d9b1b360d99ad68366c6c6d2d91ad36365a8366b4d86b6686b366c6c356b60369b1b3366c6cd835b3635b035b1b46b46d8d83b3635b0769b06ccd8d6c05b33b1d86c763a3b18274ce70da35a6d1b46cd86c6ccd8d9b0d60b5cc6c6cd8d6c66c11b33b1d86cd8c763b0ec60b5d8e8d8d6c13669b363363b19b05b3366c6cd820b66b1b361d2c758ec35b1d06b5d8ec1ba42ed3613666cd8e96c16b5a6c23b4d85d989ad69b42ecd104
  decide +kernel

theorem part_llrllrlrlrlrr : start.l.l.r.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ada6c3ac3666cd8d686b69b03a66b668ec0d66b46cd61af4da1d82d7663a11b3635a3696c86ec62d69ad0ecd8d6c1da6d06d3366c6cd8366c175b1b43b30d9b1d82365a74bb1d82d763b041ad8da37496b35a0da66b4359ad1b3587663a35b1d82e9763b046b6368dd8c5b480ba66d98ec1ae986d3635a366b43b31762366b46b58762e904
  decide +kernel

theorem part_llrllrlrlrlr : start.l.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrllrlrlrlrl part_llrllrlrlrlrr

theorem part_llrllrlrlrl : start.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_llrllrlrlrll part_llrllrlrlrlr

theorem part_llrllrlrlrr : start.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cce99d63a1ad0b666b6361366c758ec3ac760d9a16cd8e9c69ad08d6cc6cb646b4d96c86ad365b2356a6cb640
  decide +kernel

theorem part_llrllrlrlr : start.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrllrlrlrl part_llrllrlrlrr

theorem part_llrllrlrl : start.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrllrlrll part_llrllrlrlr

theorem part_llrllrlrr : start.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad3968d66b0d6d385b988d6d86b1b361ad9b0e5a35a6b40e5a6b46b361af31d0da3719b635b0d68da6c6b41dd0e3699ad1ad680b69c6b99b1ad83763b011acd6366c36674cd6b1d836c16cdd31d08366c6cd8734dd06cd8d9b0d686cd8d9b0e6763cc19b3a74366c0d9b1b361ae9c34f31d00
  decide +kernel

theorem part_llrllrlr : start.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r (by decide +kernel) part_llrllrlrl part_llrllrlrr

theorem part_llrllrl : start.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l (by decide +kernel) part_llrllrll part_llrllrlr

theorem part_llrllrrl : start.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x764ea3a98d8e71b1b38e706b4d366c6b41b34e66c365b363581ad93a8ec983a751a6c6ccd6c6c3666d30d5acd1d43a668359a6ad9b0ecc3c4e9986b3a999a0
  decide +kernel

theorem part_llrllrrr : start.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d99b1b363661b34d6366c6cd80e66c6cd8e61acd366c6b41b3366c356b340d9b1b361ad9b06cd8d9b0d61b36366c35b360d9b1b361ad06cd8d9b0d9b1b360d9b1b361b36366c0d99b1b3636706cd8d9a366c6cd80366c6cd86cd8d9b06cd8d68d86cd358d9b1b343666c6c1acd366c6b0d669ad360d5acd1ab6606d9b0d8d9b0d68d9b1b361b66c1b68d86cd8d636cd8369b00d66cd1acd66c1b875a3a8d1b3358d5b360d9a6cc6b4356ad1ad356a0d9b1b3361b34d99b306d635ad01ab59a35b0d3a663a5d26b629acd35ac35b0ea40
  decide +kernel

theorem part_llrllrr : start.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r (by decide +kernel) part_llrllrrl part_llrllrrr

theorem part_llrllr : start.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r (by decide +kernel) part_llrllrl part_llrllrr

theorem part_llrll : start.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l (by decide +kernel) part_llrlll part_llrllr

theorem part_llrlrl : start.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d99b31366c6cd36708d69aa6b4e90d9b1ccd89b363666cc46b4b5a6b483ad0d9b1acd989b3635a46b634d9b186cd8d9a6cd1366c6cd62366c6b49b36341d68366c6ce16d3636b49b08d9a6b26cd8d99cc46b5a686cd4d9a6cd235b21d686cd8d9c6ce1366c6b3662366c6b49b363a4366c6ce3989b363669b3611b3635a4d9b1ad20db3a981ccd4b6b49b1b5a4e10
  decide +kernel

theorem part_llrlrr : start.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x73398dd686c73ac360d9ad1b636c39c36c761b8f01adb1c73c1d38e9c06d8e71ce1ce39c0d738e70e71ce01ad366c369c6d386cd8d9b039cce6399cc0d69cce61b8e3670dc6c6d8d81ce71ce1ce39c00d69cce61b5cc6b98368dce39c399cc1d69836b4d686c6d69ad0d80e66c73b0d8dd86c1ce66c738d836cce71b036b986db03673361ce39c371b1b8d81d68e71ce1ce39c06d9a366c6cd8e7036c6cd8e71ce006e5a36ccd9b07546e8c6d69ad0d8dad35a1b00
  decide +kernel

theorem part_llrlr : start.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r (by decide +kernel) part_llrlrl part_llrlrr

theorem part_llrl : start.l.l.r.l.ok :=
  Work.join start.l.l.r.l (by decide +kernel) part_llrll part_llrlr

theorem part_llrrll : start.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x74e8e9d0db360dad35a1d9c439c74e1b3635b0759ad0ecd8839d1ce1b66c1cd9b0e72874e8e9d0e71b360e6b4da1d8d9b103ad8ab367156b62a0eab54d9b15762a136731acd68c75b0f486cd8d69391ce39c35a6b61ad0db35874d9b10d9b1b3589b5b0e81e8756a72ad508dc6c6d986ce34d4738e70e5b360d9b1b386ce39c41b3634d5366c6e61b334d606abb3628d56aa1e655b362a6e6542738e70d6c6d86cd8366c6b4da1b36359ad10e67386b4d9a3a1d366b0e9ad8839c6e1b4e366c1b363670e66d388738e70d9b1b361b360e66e1ad3686cd8d66b440eb4ab366c55d2a0ecda2ad6c54d9b156b4da2a10
  decide +kernel

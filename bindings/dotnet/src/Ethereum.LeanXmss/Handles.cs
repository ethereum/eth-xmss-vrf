using Microsoft.Win32.SafeHandles;

namespace Ethereum.PostQuantum.Xmss;

internal sealed class XmssKeyHandle() : SafeHandleZeroOrMinusOneIsInvalid(ownsHandle: true)
{
    protected override bool ReleaseHandle()
    {
        Native.XmssDestroy(handle);
        return true;
    }
}
